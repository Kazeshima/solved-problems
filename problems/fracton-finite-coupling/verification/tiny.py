"""Exact ground energy and multiplicity for widths 2 and lengths 2, 3.

This file also defines the occupation convention used for lengths 4, 5.
The uniform f mode is retained here. The other Y spectators are omitted.
Only Python integers are used.
"""

from collections import Counter, defaultdict
from math import factorial


def require(test, *where):
    if not test:
        raise ArithmeticError(where)


def exact_div(a, b):
    q, r = divmod(a, b)
    require(r == 0, "nonintegral quotient", a, b)
    return q


def interpolate(values, start=0):
    """Coefficients in ascending powers from consecutive integer samples.

    Expand the Newton forward-difference formula. All interpolated
    polynomials in this verifier are known to have integer coefficients.
    """
    poly = [0]*len(values)
    basis = [1]
    for i in range(len(values)):
        a = exact_div(values[0], factorial(i))
        for j, t in enumerate(basis):
            poly[j] += t*a
        basis = [u-(start+i)*v for u, v in zip([0]+basis, basis+[0])]
        values = [x-y for x, y in zip(values[1:], values)]
    return poly


def action(bits, ops, dagger):
    """Apply a monomial of annihilators or its adjoint in exterior order."""
    sign = 1
    for i in ops if dagger else ops[::-1]:
        k = 1 << i
        if bool(k & bits) == dagger:
            return None
        if (bits & (k-1)).bit_count() & 1:
            sign = -sign
        bits ^= k
    return bits, sign


def qterms(y):
    """Terms of q = Q/sqrt(2), with coefficients and powers of g."""
    for i in range(y):
        yield (i,), 1, 1
        yield (i, y+i, 2*y+i), 1, 0
        yield (i, y+i, 2*y+(i+1) % y), -1, 0


def hamiltonian(y, basis, polynomial=qterms):
    """Entries (row, column, degree, value) of {q,q*} - y*g^2 I."""
    terms = list(polynomial(y))
    index = {x: j for j, x in enumerate(basis)}
    require(len(index) == len(basis), "repeated state")
    for j, x in enumerate(basis):
        result = Counter()
        for dagger in (True, False):
            for ops, u, alpha in terms:
                t = action(x, ops, dagger)
                if t is None:
                    continue
                for ops1, v, beta in terms:
                    p = action(t[0], ops1, not dagger)
                    if p is not None:
                        result[p[0], alpha+beta] += u*v*t[1]*p[1]
        result[x, 2] -= y
        for (z, r), v in result.items():
            if v:
                require(r in (0, 1) and z in index, "sector or degree", y, z, r)
                yield index[z], j, r, v


def sectors(y):
    states = defaultdict(list)
    mask = (1 << y)-1
    for x in range(1 << (3*y)):
        na = (x & mask).bit_count()
        nb = ((x >> y) & mask).bit_count()
        nf = (x >> (2*y)).bit_count()
        states[na, nb-nf].append(x)
    for sector, basis in sorted(states.items()):
        n = len(basis)
        A = [[0]*n for _ in basis]
        B = [[0]*n for _ in basis]
        parity = [((x >> y) & mask).bit_count() & 1 for x in basis]
        for i, j, r, v in hamiltonian(y, basis):
            (A, B)[r][i][j] = v
            require(parity[i] ^ parity[j] == r, "wrong b parity")
        for i in range(n):
            for j in range(i):
                require(A[i][j] == A[j][i] and B[i][j] == B[j][i], "symmetry")
        yield sector, A, B, parity


def sector_matrix(y, z, A, B, parity):
    """Integer matrix similar via positive diagonal D to the shifted block.

    alpha = 6-y, z = sqrt(1 + alpha*g^2) - 1, t = alpha*g,
    D_ii = t^(b parity). Replace t on odd rows by t^2, on even rows by 1.
    """
    alpha = 6-y
    square = alpha*z*(z+2)
    return [
        [alpha*(a+(y-1)*z*(i == j)) + (square if parity[i] else 1)*b
         for j, (a, b) in enumerate(zip(r, s))]
        for i, (r, s) in enumerate(zip(A, B))
    ]


def pivots(M):
    """Bareiss elimination, skipping only zero residual rows and columns."""
    n = len(M)
    last = 1
    selected = []
    for i in range(n):
        diag = M[i][i]
        if diag == 0:
            require(not any(M[i][i:]) and not any(r[i] for r in M[i:]),
                    "nonzero row or column at zero pivot", i)
            continue
        require(diag > 0, "negative pivot", i, diag)
        selected.append(i)
        pivot = M[i][i+1:]
        for row in M[i+1:]:
            c = row[i]
            row[i+1:] = [exact_div(d*diag-c*e, last)
                         for d, e in zip(row[i+1:], pivot)]
        last = diag
    return tuple(selected), last


def verify(y):
    require(y in (2, 3), "size")
    total = 0
    nullities = {}
    count = 0
    maximum = 0
    for sector, A, B, parity in sectors(y):
        count += 1
        n = len(A)
        total += n
        maximum = max(maximum, n)
        vals = []
        selection = None
        for z in range(1, n+2):
            sel, det = pivots(sector_matrix(y, z, A, B, parity))
            if selection is None:
                selection = sel
            require(selection == sel, "pivot selection changed", sector, z)
            vals.append(det)
        # The selected minor stays positive for all z>0. All larger
        # principal minors vanish at n+1 points, hence vanish identically.
        coeffs = interpolate(vals, start=1)
        require(min(coeffs) >= 0 and max(coeffs) > 0, "minor sign", sector)
        if len(selection) < n:
            nullities[sector] = n-len(selection)
    require(total == 2**(3*y), "total dimension")
    require(sum(nullities.values()) == 8, "residual degeneracy", y)
    print(f"2 by {y}. Checked {count} blocks, maximum order {maximum}.")
    print(f"Nonzero nullities by (k,m) {nullities}")
    print(f"Full ground multiplicity {2**(y+3)} for every nonzero real g.")


if __name__ == "__main__":
    for length in (2, 3):
        verify(length)
