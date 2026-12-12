"""Exact local checks on reduced spin sums. No root finding is used.

The effective edge tangent s satisfies s^2=2*b*s-1. Writing the two
real coefficients of 1 and s allows sign checks by a single squaring,
including when b*b-1 happens to be a rational square.
"""
from fractions import Fraction as Q
from itertools import product
from math import prod

from spins import EXAMPLES, census, covers, patterns, reduce_triple, region


def sign(x):
    return int(x > 0) - int(x < 0)


def compare(b, x):
    m, n = b.numerator, b.denominator
    a, c = n*x[0] + m*x[1], -x[1]
    if a*c >= 0:
        return sign(a+c)
    return sign(a)*sign(a*a - c*c*(m*m - n*n))


def cross_sign(b, x, y):
    """Sign of x.D/x.Z - y.D/y.Z. Both denominators must be positive."""
    def mult(p, q):
        u, v = p
        w, z = q
        return u*w-v*z, u*z+v*w+2*b*v*z
    assert compare(b, x[0]) > 0 and compare(b, y[0]) > 0
    a, c = mult(x[1], y[0])
    d, f = mult(x[0], y[1])
    return compare(b, (a-d, c-f))


def star(row):
    """Compute cubic coefficient and ratios by a literal signed sum."""
    masses = {}
    responses = {}
    for x in product((-1, 1), repeat=3):
        mass, d = reduce_triple(row, tuple(v == 1 for v in x))
        masses[x] = mass
        responses[x] = Q(d, mass)
    cubic = -sum(prod(x)*y for x, y in responses.items())/8
    assert cubic > 0
    ratios = []
    for i in range(3):
        aligned = prod(m for x, m in masses.items() if x[i] == 1 and prod(x) == 1)
        opposed = prod(m for x, m in masses.items() if x[i] == 1 and prod(x) == -1)
        b = Q(aligned+opposed, aligned-opposed)
        assert b > 1 and sum(x[i]*y for x, y in responses.items()) == 8*cubic*b
        ratios.append(b)
    for x, y in responses.items():
        assert y == cubic*(sum(x[i]*b for i, b in enumerate(ratios))-prod(x))
    return cubic, ratios


def moments(rows, m, ps, t):
    """One integer pass over the terminal assignments. The remaining
    three groups of leaves have field t and the first group has zero.
    Return Z, M_i Z, <X_j X_k> Z, cubic moment times Z, and marked centre.
    """
    B = list(patterns(m, ps))
    table = [{p: reduce_triple(row, p) for p in product((0, 1), repeat=3)}
             for row in rows]
    a, b = t.numerator, t.denominator
    out = [[0]*9 for _ in range(m)]
    for x in product((0, 1), repeat=3*m):
        spins = tuple(2*i-1 for i in x)
        factors = [table[j//m][x[i], x[k], x[l]] for j, (i, k, l) in enumerate(B)]
        r, s = prod(h for h, _ in factors[:m]), 0
        for u, v in [(1, i) for i in spins] + factors[m:]:
            r, s = b*u*r-a*v*s, a*v*r+b*u*s
        for d in range(m):
            z = out[d]
            y = [spins[i] for i in B[d]]
            z[0] += r
            for i in range(3):
                z[i+1] += s*y[i]
                z[i+4] -= r*y[i-1]*y[i-2]
            z[7] += s*prod(y)
            h, h1 = factors[d]
            assert s % h == 0
            z[8] += s//h*h1
    cubic, ratios = star(rows[0])
    for z in out:
        assert z[0] > 0
        assert z[8] == cubic*(sum(u*v for u, v in zip(z[1:4], ratios, strict=True))-z[7])
    return out


def tilt(z, i, v, w, delete):
    j, k = (i+1) % 3, (i+2) % 3
    a, b, c, d = v.numerator, v.denominator, w.numerator, w.denominator

    def od(A, U, V, C):
        return (A*z[0]+U*z[j+1]+V*z[k+1]+C*z[i+4],
                A*z[i+1]+U*z[k+4]+V*z[j+4]-C*z[7])

    Z, D = od(b*d, a*d, b*c, a*c)
    W, E = od(a*c, -b*c, -a*d, b*d) if delete else (0, 0)
    return (Z, W), (D, E)


def check():
    roots = shifts = 0
    for rows in EXAMPLES:
        _, ratios = star(rows[0])
        base = next(covers(1))
        for m in (2, 3):
            for ps in list(covers(m))[::(5 if m == 2 else 23)]:
                g = census(rows, m, ps, True)[1]
                for t in (Q(1, 5), Q(1, 4), Q(1, 3), Q(2, 5)):
                    if not region(g, t) or not region(census(rows, 1, base, True)[1], t):
                        continue
                    F, = moments(rows, 1, base, t)
                    for H in moments(rows, m, ps, t):
                        assert F[8]*H[0] <= H[8]*F[0]
                        roots += 1
                        grid = (Q(0), t/3, t/2, t)
                        for i, b in enumerate(ratios):
                            low = tilt(F, i, t, t, True)
                            for v, w, drop in product(grid, grid, (False, True)):
                                x, y = (tilt(z, i, v, w, drop) for z in (F, H))
                                assert cross_sign(b, y, x) >= 0
                                assert cross_sign(b, x, low) >= 0
                                assert cross_sign(b, x, ((1, 0), (t, 0))) >= 0
                                shifts += 1
                            if 8*t*t < 1:
                                ((u, _), (v, _)) = tilt(F, i, t, t, False)
                                assert t*v < 2*u
    assert roots > 0 and shifts == roots*96
    print(f"Verified {roots} marked roots and {shifts} angle and edge reductions.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled")
    check()
