"""Exact integer check of Eqs. (3.1) and (3.7) on small periodic boxes.

The cube test starts from all sixteen physical fermion modes. The reduction
to nine active modes is checked on each basis vector for Q and its adjoint.
An independent 3×2 test starts from all twelve modes and uses three
unnormalized differences. Both spectral tests use characteristic polynomials.
"""

from collections import Counter
from itertools import product
from math import comb, gcd


def require(test, *where):
    if not test:
        raise ArithmeticError(where)


def apply(terms, vector, dagger=False):
    """Apply monomials in canonical fermions to sparse integer vectors."""
    result = Counter()
    for coefficient, operators in terms:
        # Products of annihilators act from right to left. Taking the
        # adjoint reverses that order and turns annihilation into creation.
        order = operators if dagger else operators[::-1]
        for x, val in vector.items():
            amp = coefficient * val
            for i in order:
                bit = 1 << i
                if bool(x & bit) == dagger:
                    break
                if (x & (bit-1)).bit_count() & 1:
                    amp = -amp
                x ^= bit
            else:
                result[x] += amp
    return {x: v for x, v in result.items() if v}


def lattice(lengths, g=0):
    """Cyclic boundary conditions in each direction, with c modes before d."""
    points = list(product(*(range(n) for n in lengths)))
    labels = {p: i for i, p in enumerate(points)}
    terms = []
    for p, i in labels.items():
        if g:
            terms.append((g, (i,)))
        j = labels[((p[0]+1) % lengths[0], *p[1:])]
        # Eq. (3.1) has a minus sign. Eq. (3.7) has a plus sign.
        sign = -1 if len(lengths) == 2 else 1
        for offset in product((0, 1), repeat=len(lengths)-1):
            b = tuple((x+h) % n for x, h, n in zip(p[1:], offset, lengths[1:]))
            k = len(points) + labels[(p[0], *b)]
            terms.append((sign * (-1)**sum(offset), (i, j, k)))
    return terms


def staggering(i):
    return (-1)**i.bit_count()


def expand(z):
    """Use the unnormalized alternating d mode. Its occupied state has norm² 8."""
    out = Counter()
    for x, a in z.items():
        if x < 256:
            out[x] += a
        else:
            for i in range(8):
                out[(x-256) | (1 << (8+i))] += a * staggering(i)
    return {x: v for x, v in out.items() if v}


def active(g, dagger):
    # With the chosen unnormalized basis, f annihilation has matrix
    # element 8, and f creation has matrix element 1.
    terms = [(g, (i,)) for i in range(8)] if g else []
    for i in range(4):
        terms.append((staggering(i) * (1 if dagger else 8), (i, i+4, 8)))
    return terms


def multiply(columns, v):
    out = Counter()
    for x, a in v.items():
        for i, b in columns[x].items():
            out[i] += a*b
    return {i: x for i, x in out.items() if x}


def reduced_hamiltonian(shape, g, reduced, lift, norm_sq):
    physical = lattice(shape, g)
    operators = []
    for dagger in (False, True):
        small = reduced(g, dagger)
        cols = []
        for i in range(512):
            v = {i: 1}
            w = apply(small, v, dagger)
            require(lift(w) == apply(physical, lift(v), dagger),
                    "intertwining", g, dagger, i)
            cols.append(w)
        operators.append(cols)
    q, qt = operators
    h = []
    for i in range(512):
        require(not multiply(q, q[i]), "Q squared", i)
        y = Counter(multiply(qt, q[i]))
        y.update(multiply(q, qt[i]))
        h.append({j: v for j, v in y.items() if v})
    for i, col in enumerate(h):
        for j, a in col.items():
            require(a*norm_sq(j) == h[j][i]*norm_sq(i),
                    "self-adjointness", i, j)
    return h


def characteristic(columns, basis):
    """Monic coefficients in descending order via exact Newton identities."""
    n = len(basis)
    index = {x: i for i, x in enumerate(basis)}
    # Columns can be read as rows of the transpose for the trace calculation.
    rows = [[(index[j], a) for j, a in columns[x].items()] for x in basis]
    powers = [[int(i == j) for j in range(n)] for i in range(n)]
    traces = []
    poly = [1]
    for k in range(1, n+1):
        next_rows = []
        for row in rows:
            v = [0]*n
            for j, a in row:
                v = [x + a*y for x, y in zip(v, powers[j])]
            next_rows.append(v)
        powers = next_rows
        traces.append(sum(powers[i][i] for i in range(n)))
        t = -sum(a*b for a, b in zip(poly, reversed(traces)))
        require(t % k == 0, "Newton", n, k)
        poly.append(t//k)
    return poly


def deflate(poly, factor):
    """Remove all copies of a monic factor."""
    k = 0
    while len(poly) >= len(factor):
        work = list(poly)
        q = []
        for i in range(len(poly)-len(factor)+1):
            a = work[i]
            q.append(a)
            for j, b in enumerate(factor):
                work[i+j] -= a*b
        if any(work):
            break
        k += 1
        poly = q
    return k, poly


def positive_shift(poly, cut):
    """All coefficients of (-1)^deg p(cut-x) must be strictly positive."""
    n = len(poly)-1
    coeffs = [sum(a * comb(n-j, i) * cut**(n-j-i)
                  for j, a in enumerate(poly[:n-i+1])) * (-1)**(n+i)
              for i in range(n+1)]
    return min(coeffs) > 0


def check_cube(g):
    h = reduced_hamiltonian((2, 2, 2), g, active, expand,
                            lambda i: 8 if i >= 256 else 1)
    sectors = {}
    for i in range(512):
        charge = (i & 255).bit_count() - (i >> 8)
        sectors.setdefault(charge, []).append(i)
    # The second factor has roots 12 ± 4 sqrt(5), straddling 4.
    factor, cut = ([1, 0], 0) if g == 0 else ([1, -24, 64], 4)
    multiplicities = []
    for j in sorted(sectors):
        poly = characteristic(h, sectors[j])
        m, rest = deflate(poly, factor)
        require(positive_shift(rest, cut), "residual root test", g, j)
        multiplicities.append(m)
    result = sum(multiplicities) * 2**7
    require(result == (32256 if g == 0 else 3584), "cube", g, result)
    print(f"Cube g={g}, multiplicities by charge -1,...,8: {multiplicities}")
    print(f"With seven spectators: {result} ground states.")


def walsh():
    """Unnormalized orthogonal change of the c basis used in the paper."""
    rows = []
    for u in range(4):
        rows.append([staggering(i & u) for i in range(8)])
        rows.append([-staggering(i & (7-u)) for i in range(8)])
    require(rows[0] == [1]*8, "uniform c")
    for i, a in enumerate(rows):
        for j, b in enumerate(rows):
            dot = sum(x*y for x, y in zip(a, b))
            pair = sum(staggering(k)*(a[k]*b[k+4]-a[k+4]*b[k]) for k in range(4))
            require(dot == 8*(i == j), "Walsh orthogonality", i, j)
            require(pair == 8*(j == (i ^ 1))*(-1)**i, "Walsh symplectic form", i, j)
    print("Walsh change of the eight c modes verified.")


def lift_strip(z):
    out = Counter()
    for x, a in z.items():
        labels = [i for i in range(3) if x & (1 << (6+i))]
        for bits in product((0, 1), repeat=len(labels)):
            y = x & 63
            for i, b in zip(labels, bits):
                y |= 1 << (6+2*i+b)
            out[y] += (-1)**sum(bits)*a
    return {i: x for i, x in out.items() if x}


def active_strip(g, dagger):
    terms = [(g, (i,)) for i in range(6)] if g else []
    for i in range(6):
        terms.append(((-1)**(1+i)*(1 if dagger else 2), (i, (i+2) % 6, 6+i//2)))
    return terms


def check_strip():
    h = reduced_hamiltonian((3, 2), 1, active_strip, lift_strip,
                            lambda i: 2**(i >> 6).bit_count())
    sectors = {}
    for i in range(512):
        charge = (i & 63).bit_count() - (i >> 6).bit_count()
        sectors.setdefault(charge, []).append(i)
    factor = [1, -26, 172, -216]
    # The factor changes sign from 0 to 2. Its derivative is positive on
    # (-infinity,2], as certified by the coefficients of p'(2-x).
    require(sum(c*2**(3-i) for i, c in enumerate(factor)) > 0 > factor[-1],
            "strip bracket")
    require(positive_shift([3, -52, 172], 2), "strip monotonicity")
    multiplicities = []
    for j in sorted(sectors):
        poly = characteristic(h, sectors[j])
        m, rest = deflate(poly, factor)
        require(positive_shift(rest, 2), "strip residual roots", j)
        multiplicities.append(m)
    result = sum(multiplicities) * 2**3
    require(result == 32, "strip", result)
    print(f"3×2 g=1, multiplicities by charge -3,...,6: {multiplicities}")
    print(f"With three spectators: {result} ground states.")


def cohomology(terms, n):
    """Exact sparse column elimination with gcd normalization."""
    vectors = {}
    for x in range(1 << n):
        v = apply(terms, {x: 1})
        while v:
            i = min(v)
            if i not in vectors:
                vectors[i] = v
                break
            u = vectors[i]
            a, b = u[i], v[i]
            w = {j: a*v.get(j, 0)-b*u.get(j, 0) for j in (v.keys() | u.keys())}
            d = gcd(*w.values()) or 1
            v = {j: x//d for j, x in w.items() if x}
    return 2**n - 2*len(vectors)


def chains():
    # F, R, J, T are the open chain profile from the paper.
    f, r, j, t = 2, 1, 2, 0
    u, v = 2, 2
    for length in range(1, 9):
        closed = 2*(f-t)
        terms = [(1, (j, (j+1) % length, length+j)) for j in range(length)]
        require(cohomology(terms, 2*length) == closed, "periodic", length)
        opened = [(1, (j, j+1, length+j)) for j in range(length-1)]
        require(cohomology(opened, 2*length-1) == f, "open", length)
        require(3*(closed-v) == 2**length-4*(-1)**length, "closed form", length)
        print(f"L={length}  open={f}  periodic={closed}")
        f, r, j, t = 4*f-2*r, 2*f-2*r, 3*f-4*r+j-2*t, f-j
        u, v = v, 2*v+4*u


if __name__ == "__main__":
    chains()
    for box, expected in [((2, 2), 160), ((3, 2), 1504), ((2, 3), 1792)]:
        value = cohomology(lattice(box), 2*box[0]*box[1])
        require(value == expected, "square lattice", box, value)
        print(f"{box} at g=0: {value} ground states.")
    walsh()
    check_strip()
    for coupling in (0, 1):
        check_cube(coupling)
