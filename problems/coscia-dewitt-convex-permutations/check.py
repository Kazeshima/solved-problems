"""Exact experiments complementing the Lean proof. Python 3.10+ standard library."""
from collections import Counter
from fractions import Fraction
from itertools import permutations
from math import factorial


def good(p, k):
    return all(a + c <= 2*b + k for a, b, c in zip(p, p[1:], p[2:]))


def peaked(n):
    if n == 0:
        yield ()
        return
    for mask in range(1 << (n - 1)):
        left, right = [], []
        for j in range(n - 1):
            (left if mask >> j & 1 else right).append(j)
        yield left + [n - 1] + right[::-1]


def forward(k, limit):
    """Count by the distribution of endpoint statistics, without any caps."""
    out = [1, 1]
    states = {(1, 0, 0): 1}
    for _ in range(2, limit + 1):
        out.append(2 * sum(states.values()))
        children = Counter()
        for (s, d, e), w in states.items():
            if d <= k:
                children[s + 1, 0, max(0, e - 1)] += w
            if e <= k + 1:
                children[1, s, d] += w
        states = children
    return out


def series(k, limit):
    """Expand N/D directly from the partition products in P_1,P_2,P_3."""
    def plus(*args):
        return [sum(col) for col in zip(*args)]

    def shift(a, n, scale=1):
        return [0] * n + [scale * x for x in a[:limit+1-n]]

    def times_one_minus_q(a):
        return plus(a, shift(a, 1, -1))

    unit = [1] + [0] * limit
    partition = unit.copy()
    p = {i: unit.copy() for i in (1, 2, 3)}
    for n in range(1, limit + 1):
        offset = (k + 2)*n + (k + 1)*n*(n-1)//2
        if offset + n > limit:
            break
        for j in range(n, limit + 1):
            partition[j] += partition[j - n]
        for i in p:
            power = offset + i*n
            if power <= limit:
                p[i] = plus(p[i], shift(partition, power, (-1)**n))

    delta = plus(times_one_minus_q(p[1]), shift(p[2], 4-k, -1), shift(p[3], 4, 1-k))
    den = times_one_minus_q(delta)
    b = plus(shift(p[1], 1), shift(p[2], 2, k-1))
    num = plus(times_one_minus_q(den), shift(unit, 1, 2), shift(times_one_minus_q(b), 1, -2))
    assert den[0] == 1
    out = []
    for n in range(limit + 1):
        out.append(num[n] - sum(den[j]*out[n-j] for j in range(1, n+1)))
    return out


def p_bounds(k, i, a, b):
    """Exact alternating-series enclosures at both endpoints and on [a,b]."""
    # Every unsigned term increases with q. For each q the successive
    # ratios decrease with n. Stop at an even partial sum once the
    # current ratio is < 1 and the latest increment is tiny.
    la = lb = Fraction(1)
    sa = sb = upper = Fraction(1)
    n = 0
    while True:
        n += 1
        exponent = i+k+2+(k+1)*(n-1)
        ratio = b**exponent / (1-b**n)
        la *= a**exponent / (1-a**n)
        lb *= ratio
        if n % 2:
            sa -= la
            sb -= lb
            upper -= la
        else:
            sa += la
            sb += lb
            upper += lb
            if ratio < 1 and lb < Fraction(1, 10**17):
                return (sa-la, sa), (sb-lb, sb), upper


def certify(k, left):
    """The denominator changes sign and its zero cannot cancel."""
    a, b = Fraction(left, 10**8), Fraction(left+1, 10**8)
    x, y, z = [p_bounds(k, i, a, b) for i in [1, 2, 3]]

    def sign(j, q):
        def bound(e):
            return ((1-q)*x[j][e] - q**(4-k)*y[j][1-e]
                    - (k-1)*q**4*z[j][1-e])

        if bound(0) > 0:
            return 1
        assert bound(1) < 0
        return -1

    assert sign(0, a) * sign(1, b) == -1
    # This upper bound certifies positivity of num at any zero of den.
    assert (1-a) * (b*max(0, x[2]) + (k-1)*b*b*max(0, y[2])) < 1
    print(f"  Pole in (0.{left:08d}, 0.{left+1:08d})")


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are active")
    limit, all_n, peak_n = 144, 9, 17
    for k, windows in [
        (1, [65149805, 84090492, 89404358, 92037037]),
        (2, [55979229, 83476386, 89406841, 92184691]),
    ]:
        counts = series(k, limit)
        assert counts == forward(k, limit)
        print(f"k = {k}, n = 0..15: {counts[:16]}")
        print(f"  Product expansion equals forward counts through n = {limit}")
        for n in range(all_n + 1):
            assert counts[n] == sum(good(p, k) for p in permutations(range(n)))
        print(f"  Checked all {sum(map(factorial, range(all_n+1)))} permutations through n = {all_n}")
        for n in range(peak_n + 1):
            assert counts[n] == sum(good(p, k) for p in peaked(n))
        print(f"  Checked all {2**peak_n} single-peaked candidates through n = {peak_n}")
        for left in windows:
            certify(k, left)
    print("All checks passed with integer and rational arithmetic.")


if __name__ == "__main__":
    main()
