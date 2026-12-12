"""Independent finite checks for the uniform first-zero bound on K_{3,4}.

All values use integers or fractions. An edge (A,B) gives weight A for
aligned spins and B otherwise, i.e. exp(2J) = A/B. The four degree-three
fibres are summed pointwise without computing the effective triangle.
"""
from functools import lru_cache
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import comb, prod
from random import Random


EXAMPLES = (
    (((2, 1),)*3,)*4,
    (((6, 5), (11, 6), (17, 7)),
     ((12, 7), (9, 8), (7, 3)),
     ((19, 9), (5, 2), (3, 2)),
     ((13, 7), (2, 1), (21, 20))),
    (((11, 2), (7, 4), (19, 2)),
     ((5, 3), (4, 1), (6, 1)),
     ((3, 1), (8, 3), (17, 2)),
     ((4, 3), (2, 1), (31, 5))),
)


def rational_point(c, t):
    """Horner evaluation of a homogeneous polynomial at t = p/q."""
    p, q = t.numerator, t.denominator
    y, power = 0, 1
    for v in reversed(c):
        y = y*p + v*power
        power *= q
    return y


def region(c, t):
    """Sufficient condition for strict positivity on [0,t].

    Clear the denominator in c(t*x/(1+x)). Check every coefficient
    including the two endpoints. Vanishing odd coefficients are retained
    in the input, so the method does not assume spin symmetry.
    """
    p, q, d = t.numerator, t.denominator, len(c)-1
    assert t > 0
    return all(sum(v*p**j*q**(d-j)*comb(d-j, k-j)
                   for j, v in enumerate(c[:k+1])) > 0 for k in range(d+1))


def multiply(c, a, b):
    """Multiply by a + b*x."""
    return [a*y + b*z for y, z in zip(c+[0], [0]+c, strict=True)]


def accumulate(c, p, a=1):
    for i, x in enumerate(p):
        c[i] += x*a


@lru_cache(None)
def terminal_polynomial(n, k):
    out = [1]
    for i in range(n):
        out = multiply(out, 1, 1 if i < k else -1)
    return out


def convert(c, parity):
    """Take the real or imaginary part after setting x=it."""
    return [(-1)**(j//2)*a if j % 2 == parity else 0 for j, a in enumerate(c)]


def reduce_triple(weights, p):
    pairs = [weights[j] if x else weights[j][::-1] for j, x in enumerate(p)]
    a, b = map(prod, zip(*pairs, strict=True))
    return a+b, a-b


def covers(m, seed=71123):
    """All two-sheet voltages in tree gauge, all cyclic triples up to
    inversion, and reproducible samples of full-permutation covers.
    """
    a = tuple(range(m))
    if m == 1:
        yield (a,)*6
    elif m == 2:
        for ps in product((a, a[::-1]), repeat=6):
            if ps != (a,)*6:
                yield ps
    else:
        rng = Random(seed + m)
        if m == 3:
            for x in product(range(m), repeat=6):
                if x < tuple((-i) % m for i in x):
                    yield tuple(a[i:] + a[:i] for i in x)
        pool = tuple(permutations(a))
        used = set()
        goal = 48 if m == 3 else 8
        while len(used) < goal:
            ps = tuple(rng.choice(pool) for _ in range(6))
            if ps in used:
                continue
            if m == 3 and all(all(p[i] == (p[0]+i) % m for i in a) for p in ps):
                continue
            reach = {0}
            while (new := reach | {p[i] for i in reach for p in ps}) != reach:
                reach = new
            if len(reach) == m:
                used.add(ps)
                yield ps


def patterns(m, ps):
    a = tuple(range(m))
    for j in range(4):
        p, q = (a, a) if not j else ps[2*j-2:2*j]
        for i in a:
            yield i, m+p[i], 2*m+q[i]


def census(rows, m, ps, marked=False):
    """Compute full and centre-deleted spin sums in homogeneous form."""
    B = list(patterns(m, ps))
    table = [{p: reduce_triple(row, p) for p in product((0, 1), repeat=3)}
             for row in rows]
    n = 7*m
    full = [0]*(n+1)
    reduced = [0]*(6*m+1)
    root = [[0]*(6*m+1) for _ in range(m)]
    for x in product((0, 1), repeat=3*m):
        factors = [table[j//m][x[a], x[b], x[c]] for j, (a, b, c) in enumerate(B)]
        p = terminal_polynomial(3*m, sum(x))
        for a, b in factors[m:]:
            p = multiply(p, a, b)
        if marked:
            mass = prod(a for a, _ in factors[:m])
            accumulate(reduced, p, mass)
            for i, (a, b) in enumerate(factors[:m]):
                accumulate(root[i], p, (mass//a)*b)
        for a, b in factors[:m]:
            p = multiply(p, a, b)
        accumulate(full, p)
    assert not any(full[1::2])
    if marked:
        assert not any(reduced[1::2])
        assert all(not any(r[::2]) for r in root)
    return convert(full, 0), convert(reduced, 0), [convert(r, 1) for r in root]


def direct(rows, m, ps):
    """Literal 2^(7m) spin sum, used on small covers."""
    B = list(patterns(m, ps))
    out = [0]*(7*m+1)
    for x in product((0, 1), repeat=7*m):
        weight = prod(rows[r//m][j][x[k] ^ x[3*m+r]]
                      for r, group in enumerate(B) for j, k in enumerate(group))
        accumulate(out, terminal_polynomial(7*m, sum(x)), weight)
    return convert(out, 0)


def fundamental(rows):
    """Compute q at the first centre as in Watanabe, §11.6."""
    edges = [(i, j+4, Q(a-b, a+b)) for i, row in enumerate(rows)
             for j, (a, b) in enumerate(row)]
    trees = []
    for T in combinations(range(12), 6):
        w = {0: Q(1)}
        for _ in range(6):
            for e in T:
                i, j, t = edges[e]
                if (i in w) != (j in w):
                    if i in w:
                        w[j] = w[i]*t
                    else:
                        w[i] = w[j]*t
        if len(w) == 7:
            trees.append(min(w[i]*t*w[j] for e, (i, j, t) in enumerate(edges)
                             if e not in T))
    assert len(trees) == 432
    return max(trees)


def inside(base, q, t):
    """Check t (a tangent) lies strictly before the restoration time."""
    f, z, (h,) = base
    if not region(f, t):
        return False
    assert region(z, t)
    M = Q(rational_point(h, t), rational_point(z, t))
    return 1/t > M and (1/t - M)**2 > q*(1+M*M)


def bound(rows):
    base = census(rows, 1, next(covers(1)), True)
    f, z, (h,) = base
    assert f == direct(rows, 1, next(covers(1)))
    assert f == [a-b for a, b in zip(z+[0], [0]+h, strict=True)]
    q = fundamental(rows)
    lo, hi = Q(1, 5), Q(1)
    assert inside(base, q, lo) and not inside(base, q, hi)
    for _ in range(32):
        mid = (lo+hi)/2
        if inside(base, q, mid):
            lo = mid
        else:
            hi = mid
    assert inside(base, q, lo)
    return lo, base


def negative_before(c, t):
    """Return a strictly negative value's argument or fail the test."""
    lo, hi = Q(0), t
    for _ in range(50):
        if rational_point(c, hi) < 0:
            return hi
        mid = (lo+hi)/2
        if region(c, mid):
            lo = mid
        else:
            hi = mid
    raise AssertionError("no negative witness before the proposed bound")


def verify(rows, sizes):
    t, (_, z, (d,)) = bound(rows)
    count = direct_count = rooted = 0
    for m in sizes:
        for i, ps in enumerate(covers(m)):
            f, g, R = census(rows, m, ps, True)
            if m == 2 and i in (0, 18, 62):
                assert f == direct(rows, 2, ps)
                direct_count += 1
            r = negative_before(f, t)
            assert 0 < r <= t
            count += 1
            # At every tested point in the two first regions, compare
            # the responses with the whole centre fibre at angle zero.
            for x in (Q(1, 5), Q(1, 4), Q(1, 3), Q(2, 5)):
                if x <= t and region(g, x):
                    G = rational_point(g, x)
                    Z = rational_point(z, x)
                    assert G > 0 and Z > 0
                    D = rational_point(d, x)
                    for h in R:
                        assert rational_point(h, x)*Z >= D*G
                        rooted += 1
    print(f"{count} nontrivial covers, {direct_count} direct double sums,"
          f" {rooted} rooted comparisons, tangent witness {t}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled")
    # Worked example in Section 13, with all e^(2J) = 2.
    uniform = census(EXAMPLES[0], 1, next(covers(1)), True)
    F, Z, (D,) = uniform
    assert Z == [20898, 0, -157626, 0, 110502, 0, -5886]
    assert D == [0, 59616, 0, -137792, 0, 31968, 0]
    q = fundamental(EXAMPLES[0])
    assert q == Q(1, 81)
    assert region(F, Q(331, 1000)) and rational_point(F, Q(332, 1000)) < 0
    assert inside(uniform, q, Q(3259, 10000))
    u = Q(326, 1000)
    assert region(Z, u)
    m = Q(rational_point(D, u), rational_point(Z, u))
    assert 0 < 1/u - m and (1/u - m)**2 < q*(1 + m*m)
    verify(EXAMPLES[0], (2, 3, 4))
    verify(EXAMPLES[1], (2, 3, 4))
    verify(EXAMPLES[2], (2, 3))
