"""Exact examples for the optimal coefficient and the need to sum a class.

Run python -B tests/sharp.py. All ratios here use the physical spin
polynomials, computed without obstruction sets or a split expansion.
"""

from fractions import Fraction as Q
from math import comb

from spins import moments, splits


def sample(n, data, sheets):
    edges = [(i, j, b.numerator, b.denominator) for i, j, _, b in data]
    lifted = [(i*sheets + x, j*sheets + p[x], b.numerator, b.denominator)
              for i, j, p, b in data for x in range(sheets)]
    base = moments(n, edges, [0], n+1)[0]
    cover = moments(n*sheets, lifted, [0], n+1)[0]
    gap = [(u-v)/4**j for j, (u, v) in enumerate(zip(cover, base, strict=True))]
    return base[1]/4, gap


def lollipop(g, d, beta, t):
    k = 1 + (g == d)
    link = beta/t**k
    assert 0 < beta < 1 and 0 < t < 1 and link < 1
    data = [(i, i+1, (0, 1), t) for i in range(d-1)]
    data.extend([(d-1, d-g, (1, 0), t), (d, 0, (0, 1), link),
                 (d+1, d, (0, 1), 1-t)])
    mean, gap = sample(d+2, data, 2)
    assert mean == (1-beta)/2
    assert not any(gap[:d]) and gap[d] > 0
    ratio = gap[d+1]/gap[d]
    extra = (1-t)*(1/link-link)/4
    pred = k*mean + extra
    for v in range(1, d):
        deg = 2 + (v == d-g)
        pred += Q(2**deg, 8)*(1-t**deg)
    assert ratio == pred
    assert 0 < ratio - k*mean <= (3*d + 1/beta)*(1-t)
    return ratio - k*mean


def parallel():
    r = range(5)
    perms = [tuple(i if z == 0 else 0 if z == i else z for z in r)
             for i in range(1, 5)]
    b = Q(99, 100)
    B = b**4
    tau = 1/b**2-1
    mean, gap = sample(2, [(0, 1, p, b) for p in perms], 5)
    assert mean == (1-B)/2
    second, third = 0, 0
    for k in (2, 3, 4):
        edges = [(0, 1, p) for p in perms[:k]]
        left = splits({0, 1}, edges, 0, 0, 0)
        right = splits({0, 1}, edges, 0, 0, 1)
        assert left == k+2 and right == (4 if k == 2 else 2)
        term = 12 - (2*left+right)*B
        assert (term < 0) == (k == 4)
        second += 2*comb(4, k)*B**2*tau**k
        third += comb(4, k)*B**2*tau**k*term
    assert second == 16*gap[2] and third == 64*gap[3]
    assert gap[3] > 2*mean*gap[2] > 0
    print("Parallel example", "gap2", gap[2], "gap3", gap[3])


def main():
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    parallel()
    count = 0
    for d in range(2, 7):
        for g in range(2, d+1):
            for beta in (Q(1, 4), Q(1, 2), Q(3, 4)):
                old = None
                for m in (8, 24, 128, 512):
                    val = lollipop(g, d, beta, 1-Q(1, m))
                    count += 1
                    if old is not None:
                        assert old > val
                    old = val
    print("Fixed means", 3, "girth/order pairs", 15, "physical double covers", count)
    print("Exact sharpness examples passed")


if __name__ == "__main__":
    main()
