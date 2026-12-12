"""Independent exact checks of the limiting coefficients and the example CLI."""

from itertools import combinations
from math import factorial
from pathlib import Path
import runpy

api = runpy.run_path(str(Path(__file__).resolve().parents[1] / "examples.py"))


def det(b):
    """Fraction-free elimination with row interchanges."""
    a = [list(row) for row in b]
    n = len(a)
    denominator = sign = 1
    for i in range(n - 1):
        if not a[i][i]:
            p = next((p for p in range(i + 1, n) if a[p][i]), None)
            if p is None:
                return 0
            a[p], a[i] = a[i], a[p]
            sign = -sign
        for j in range(i + 1, n):
            for k in range(i + 1, n):
                x = a[i][i] * a[j][k] - a[j][i] * a[i][k]
                a[j][k], r = divmod(x, denominator)
                assert r == 0
        denominator = a[i][i]
    return sign * a[-1][-1] if a else 1


def principal(a, k):
    return sum(det([[a[i][j] for j in s] for i in s])
               for s in combinations(range(len(a)), k))


def symmetric(a):
    return all(list(row) == list(col) for row, col in zip(a, zip(*a)))


def positive(a):
    return symmetric(a) and all(det([row[:j] for row in a[:j]]) > 0
                                for j in range(1, len(a) + 1))


def prod(*args):
    a, *rest = args
    n = len(a)
    for b in rest:
        a = [[sum(a[i][l] * b[l][j] for l in range(n))
              for j in range(n)] for i in range(n)]
    return a


def combine(*terms):
    r = range(len(terms[0][1]))
    return [[sum(q * a[i][j] for q, a in terms) for j in r] for i in r]


def matrices(abc):
    s = combine(*((1, a) for a in abc))
    left = combine((2, prod(s, s, s)), *((12, prod(a, a, a)) for a in abc))
    right = combine(*((5, b) for a in abc for b in (prod(s, a, a), prod(a, a, s))))
    return left, right


def checks():
    for k, sign, lo, hi in [(2, -1, -105, -104), (3, 1, 106, 107),
                            (3, -1, -107, -106), (4, -1, -109, -107)]:
        l, r = map(det, matrices(api["block"](k, sign)))
        assert l > 0 and lo*l < 100*r < hi*l
    print("All four rational block intervals verified.")
    cases = 0
    for n in range(2, 11):
        for k in range(2, n + 1):
            for sign in (-1, 1):
                if k == 2 and sign == 1:
                    continue
                abc, l, r = api["witness"](n, k, sign)
                assert all(positive(a) for a in abc)
                left, right = matrices(abc)
                assert symmetric(left) and symmetric(right)
                assert (principal(left, k), principal(right, k)) == (l, r)
                assert 0 < l < sign * r
                assert r**2 * 24**k < l**2 * 25**k
                cases += 1
    print(f"Positive definite integer witnesses verified by principal minors: {cases}")
    _, l, r = api["witness"](3, 3)
    assert l == 240971871237262654249158752299049946978224521400
    assert r == 246163092129881402066049309608969963919027883000
    print(f"Three by three determinant gap: {r-l}")


def coefficients(values):
    """Monomial coefficients by Newton interpolation at successive integers."""
    result = [0] * len(values)
    basis = [1]
    for j in range(len(values)):
        a, rem = divmod(values[0], factorial(j))
        assert not rem
        for i, b in enumerate(basis):
            result[i] += a * b
        basis = [x - j*y for x, y in zip([0] + basis, basis + [0])]
        values = [b - a for a, b in zip(values, values[1:])]
    return result


def line(scale, *vec):
    return [[a * b * scale for a in vec] for b in vec]


def model(n, t, c, z):
    if n == 2:
        return line(1, 1, 0), line(t, 1, 1), line(0, 0, 0)
    if n == 3:
        return line(1, 1, 0, 0), line(t, 1, 1, 0), line(t**2, 1, c, 1)
    a = combine((1, line(1, 1, 0, 0, 0)), (t**3, line(1, 0, c + 1, z, 1)))
    b = combine((t, line(1, 1, 1, 0, 0)), (t**3, line(1, 1, -1, 0, 1)))
    return a, b, line(t**2, 1, c, 1, 0)


def low_terms(n, c, z):
    if n == 2:
        return [[0, 0, 24, 772, 96, 0, 0], [0, 0, -25, 300, -100, 0, 0]]
    p, q = 48 * ((c - 1)**2 + 24), 500 * (c - 1)
    power = 7
    if n == 4:
        p *= 12 * (c**2 + 2)**2 + 2 * (z - 1)**2
        q *= -10 * (c**2 + 2) * (z - 1)
        power = 15
    return [[0] * power + [e] for e in (p, q)]


def interpolate():
    # The input degrees in t, c and z are at most n-1, 2 and 2, respectively.
    # After the cubic and determinant the bounds are 3n(n-1), 6n and 6n.
    for n in (2, 3, 4):
        count = 0
        for c in ([0] if n == 2 else range(-3*n, 3*n + 1)):
            for z in ([0] if n < 4 else range(-3*n, 3*n + 1)):
                table = []
                for t in range(3*n*(n-1) + 1):
                    table.append(tuple(map(det, matrices(model(n, t, c, z)))))
                    count += 1
                for values, expected in zip(zip(*table), low_terms(n, c, z)):
                    assert coefficients(values)[:len(expected)] == expected
        print(f"Dimension {n}: {count} points in the complete interpolation grid")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for the independent checks")
    checks()
    interpolate()
