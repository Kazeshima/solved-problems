"""Periodic extended Nicolai model. Exact finite checks with Python >= 3.10.

Columns are sparse dictionaries indexed by rows. The exterior-algebra
representation takes x_i and h_i as wedge operators. All ranks are over Q.
The integer arithmetic below involves no floating point or external packages.
"""

from __future__ import annotations

from collections import Counter
from fractions import Fraction
from math import comb, gcd, lcm

Column = dict[int, int]
Matrix = list[Column]


def plus(a: Column, b: Column, u: int = 1, v: int = 1) -> Column:
    """Return u*a + v*b."""
    c = {key: u * x for key, x in a.items()} if u else {}
    if v:
        for key, x in b.items():
            y = c.get(key, 0) + v * x
            if y:
                c[key] = y
            else:
                c.pop(key, None)
    return c


def primitive(c: Column) -> Column:
    """Reduce a nonzero vector by a rational unit."""
    d = gcd(*c.values())
    if d <= 1:
        return c
    return {i: x // d for i, x in c.items()}


def rank(a: Matrix) -> int:
    """Sparse rational elimination. The algorithm keeps column multiples integral."""
    pivots: dict[int, Column] = {}
    for c in sorted(a, key=len):
        while c:
            i = min(c)
            if i not in pivots:
                pivots[i] = primitive(c)
                break
            p = pivots[i]
            d = gcd(c[i], p[i])
            c = primitive(plus(c, p, p[i] // d, -c[i] // d))
    return len(pivots)


def add(a: Matrix, b: Matrix) -> Matrix:
    return [plus(x, y) for x, y in zip(a, b, strict=True)]


def transpose(a: Matrix, height: int) -> Matrix:
    result = [{} for _ in range(height)]
    for j, c in enumerate(a):
        for i, x in c.items():
            result[i][j] = x
    return result


def multiply(a: Matrix, b: Matrix) -> Matrix:
    out = []
    for c in b:
        d = {}
        for j, x in c.items():
            for i, y in a[j].items():
                d[i] = d.get(i, 0) + x * y
        out.append({i: x for i, x in d.items() if x})
    return out


def wedge(dim: int, terms: list[tuple[int, tuple[int, ...]]]) -> Matrix:
    """Exterior multiplication by the displayed signed sum of ordered words."""
    out = []
    for mask in range(1 << dim):
        c = {}
        for sign, word in terms:
            x = mask
            for i in reversed(word):
                b = 1 << i
                if b & x:
                    break
                if (x & (b - 1)).bit_count() % 2:
                    sign = -sign
                x |= b
            else:
                c[x] = c.get(x, 0) + sign
        out.append({i: y for i, y in c.items() if y})
    return out


def cubic(n: int, reduce_uniform: bool = False) -> Matrix:
    """The full cubic or its quotient by sum x_i = 0."""
    k = n - int(reduce_uniform)

    def label(i: int) -> list[tuple[int, int]]:
        if i < k:
            return [(1, i)]
        return [(-1, j) for j in range(k)]

    terms = [
        (u * v, (a, b, i + k))
        for i in range(n)
        for u, a in label(i)
        for v, b in label((i + 1) % n)
    ]
    return wedge(k + n, terms)


def signed_profile(n: int, q: Matrix) -> tuple[int, list[int]]:
    # A homogeneous differential has independent ranks in each source bidegree.
    groups = {}
    dim = Counter()
    for col, c in enumerate(q):
        a = (col % (1 << n)).bit_count()
        b = (col >> n).bit_count()
        dim[a, b] += 1
        groups.setdefault((a, b), []).append(c)
    for (a, b), group in groups.items():
        r = rank(group)
        dim[a, b] -= r
        dim[a + 2, b + 1] -= r
    assert min(dim.values()) >= 0
    z = [sum((-1) ** a * dim[a, b] for a in range(n + 1)) for b in range(n + 1)]
    return sum(dim.values()), z


def euler_value(n: int, z: int) -> int:
    f, r, k, i, t = 0, -1, -1, -1, 0
    for _ in range(1, n):
        s = -(1 + z) * f + (z - 1) * r
        f, r, k, i, t = (
            (1 + z) * r,
            s,
            s + z * (t + i),
            -z * f - t - k,
            f + (1 - z) * r - k + z * i,
        )
    return (1 + z) * (f - t)


def eliminate(a: Matrix) -> tuple[Matrix, dict[int, Column]]:
    """Reduce the columns (a[j], e_j), pivoting only on the first half.

    When the first half vanishes the lower half gives one kernel vector.
    Each such vector has a fresh leading input index in the processing order.
    """
    s = len(a)
    pivots = {}
    kernel = []
    for j in sorted(range(s), key=lambda j: len(a[j])):
        c = dict(a[j])
        c[s + j] = 1
        while True:
            i = min(c)
            if i >= s:
                kernel.append({k - s: x for k, x in c.items()})
                break
            if i not in pivots:
                pivots[i] = primitive(c)
                break
            p = pivots[i]
            d = gcd(c[i], p[i])
            c = primitive(plus(c, p, p[i] // d, -c[i] // d))
    return kernel, pivots


def lift(b: Column, pivots: dict[int, Column], s: int) -> tuple[int, Column]:
    """Solve a*w = den*b for a vector in the column span of a."""
    c = dict(b)
    c[2 * s] = 1  # Track the coefficient of b in this elimination.
    while min(c) < s:
        i = min(c)
        p = pivots[i]
        d = gcd(c[i], p[i])
        c = primitive(plus(c, p, p[i] // d, -c[i] // d))
    den = c.pop(2 * s)
    assert den
    return den, {j - s: -x for j, x in c.items()}


def effective(n: int, q: Matrix, d0: int, k: int) -> tuple[Matrix, Matrix, list[int]]:
    """Output G and L for A^{-1} on its range, and even h-parity indices."""
    m = len(q)
    u = wedge(2 * n, [(1, (i,)) for i in range(n)])
    x = add(u, transpose(u, m))
    d = add(q, transpose(q, m))
    h = multiply(d, d)
    assert h == transpose(h, m)
    null, pivots = eliminate(h)
    assert len(null) == d0 and not any(multiply(d, null))

    # Obtain E = {v in ker D | Xv orthogonal to ker D}.
    compressed = multiply(transpose(null, m), multiply(x, null))
    e = multiply(null, eliminate(compressed)[0])
    assert len(e) == k and rank(e) == k
    assert not any(multiply(d, e))
    assert not any(multiply(transpose(null, m), multiply(x, e)))

    # Construct columns B, W with D W = X B. Consequently A X W = -B.
    b = []
    w = []
    for y in e:
        den, sol = lift(multiply(x, [y])[0], pivots, m)
        b.append({j: den * t for j, t in y.items()})
        w.extend(multiply(d, [sol]))
    assert multiply(d, w) == multiply(x, b)
    assert rank(b) == k
    bt = transpose(b, m)
    g = multiply(bt, b)
    ell = [{j: -y for j, y in c.items()} for c in multiply(bt, multiply(x, w))]
    assert ell == transpose(ell, k)
    even = []
    for j, c in enumerate(b):
        parities = {(i >> n).bit_count() % 2 for i in c}
        assert len(parities) == 1
        if parities == {0}:
            even.append(j)
    assert len(even) * 2 == k
    return g, ell, even


def solve(g: Matrix, ell: Matrix) -> tuple[int, Matrix]:
    """Fraction-free Gauss-Jordan on rows of [G | L], both symmetric.

    The output integer matrix T and positive d satisfy G T = d L.
    """
    n = len(g)
    a = [plus(c, {n + i: x for i, x in y.items()}) for c, y in zip(g, ell, strict=True)]
    for i in range(n):
        p = a[i][i]
        assert p > 0
        for j, c in enumerate(a):
            if j != i and i in c:
                a[j] = primitive(plus(c, a[i], p, -c[i]))
    d = lcm(*(c[i] for i, c in enumerate(a)))
    t = [{} for _ in a]
    for i, c in enumerate(a):
        s = d // c[i]
        for j, x in c.items():
            if j >= n:
                t[j - n][i] = s * x
    assert multiply(g, t) == [{j: d * x for j, x in c.items()} for c in ell]
    return d, t


def characteristic(a: Matrix, d: int) -> list[Fraction]:
    """Faddeev-LeVerrier on a/d, highest degree first.

    At step j, M = a*prev. In rational coordinates, the recurrence is
    c_j = -tr((a/d) B_{j-1})/j, B_j = (a/d) B_{j-1} + c_j I.
    prev/den represents B_{j-1}. Remove only a common integer factor.
    """
    s = len(a)
    prev = [{i: 1} for i in range(s)]
    coeff = [Fraction(1)]
    den = 1
    for j in range(1, s + 1):
        m = multiply(a, prev)
        b = -sum(c.get(i, 0) for i, c in enumerate(m))
        den *= j * d
        coeff.append(Fraction(b, den))
        curr = [plus(c, {i: b}, j) for i, c in enumerate(m)]
        v = gcd(den, *(x for c in curr for x in c.values()))
        den //= v
        prev = [{i: x // v for i, x in c.items()} for c in curr]
    assert not any(prev)
    return coeff


def quartic_polynomial(n: int, q: Matrix, d0: int, k: int) -> list[Fraction]:
    g, ell, even = effective(n, q, d0, k)
    d, t = solve(g, ell)
    ix = {i: j for j, i in enumerate(even)}
    # Off-diagonal parity blocks. If T = [[0,U],[V,0]], compute det(yI-UV).
    assert all((i in ix) != (j in ix) for j, c in enumerate(t) for i in c)
    sq = multiply(t, t)
    a = [{ix[i]: x for i, x in sq[j].items()} for j in even]
    return characteristic(a, d * d)


def translated(coeff: list[Fraction], target: Fraction) -> list[Fraction]:
    """Coefficients of f(target-x), returned in ascending order."""
    poly = list(reversed(coeff))
    return [
        sum(
            (-1) ** k * comb(i, k) * a * target ** (i - k)
            for i, a in enumerate(poly)
            if i >= k
        )
        for k in range(len(poly))
    ]


def rational_minimum(coeff: list[Fraction], target: Fraction) -> None:
    """An exactly double root at target, with no smaller root."""
    values = translated(coeff, target)
    assert values[:2] == [0, 0] and len(values) >= 3
    assert all(c * values[-1] > 0 for c in values[2:])


def six_cell_minimum(coeff: list[Fraction]) -> None:
    """The smallest root for the six-cell case has multiplicity two."""
    p = list(map(Fraction, [
        9947790, -1778193634, 111585765241,
        -2917034389199, 28270143130250, -71346646339368,
    ]))
    # p(4-x) has positive constant term and strictly negative later terms.
    v = translated(p, Fraction(4))
    assert v[0] > 0 and all(t < 0 for t in v[1:])
    assert translated(p, Fraction(3826844, 10**6))[0] < 0
    assert translated(p, Fraction(3826845, 10**6))[0] > 0

    # Divide by p twice, checking exactness, then exclude any remaining root <= 4.
    for _ in range(2):
        quot = []
        for i in range(len(coeff) - len(p) + 1):
            t = coeff[i] / p[0]
            quot.append(t)
            for j, x in enumerate(p):
                coeff[i + j] -= t * x
        assert quot and not any(coeff)
        coeff = quot
    assert all(x > 0 for x in translated(coeff, Fraction(4)))


def run() -> None:
    if not __debug__:
        raise RuntimeError("Run without Python optimization so that all assertions are active")
    expected = {
        2: (12, 8, 4),
        3: (36, 24, 8),
        4: (116, 72, 24),
        5: (364, 212, 60),
        6: (1172, 680, 148),
        7: (3756, 2096, 368),
        8: (12116, 6648, 872),
    }
    rational = {2: Fraction(2), 3: Fraction(3, 2), 4: Fraction(2), 5: Fraction(25, 4)}
    print("n   d_n   d'_n   quartic   quadratic   signed lower    total coefficient")
    for n, (want_d, want_e, want_bound) in expected.items():
        q = cubic(n)
        d, profile = signed_profile(n, q)
        reduced = cubic(n, True)
        e = len(reduced) - 2 * rank(reduced)
        k = 2 * e - d
        assert (d, e) == (want_d, want_e)
        # Equality at n+1 points for polynomials of degree at most n.
        for z in range(n + 1):
            assert sum(x * z**i for i, x in enumerate(profile)) == euler_value(n, z)
        bound = sum(map(abs, profile))
        assert want_bound == bound <= k
        result = "not tested"
        if n in rational:
            rational_minimum(quartic_polynomial(n, q, d, k), rational[n])
            result = f"{rational[n]} (mult. 4)"
        elif n == 6:
            six_cell_minimum(quartic_polynomial(n, q, d, k))
            result = "quintic root in (3.826844, 3.826845) (mult. 4)"
        print(f"{n} {d:5} {e:6} {k:9} {d-k:11} {bound:14}   {result}", flush=True)
    print("Exact exterior-algebra checks passed.")


if __name__ == "__main__":
    run()
