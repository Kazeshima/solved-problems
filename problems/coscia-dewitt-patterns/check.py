"""Direct tests of the finite formulas. Requires Python 3.10+ and no packages."""
from collections import Counter
from itertools import permutations
from math import comb, factorial, isqrt
from random import Random


def bend(p):
    return max((a + c - 2 * b for a, b, c in zip(p, p[1:], p[2:])), default=0)


def standardize(p):
    rank = {x: i for i, x in enumerate(sorted(p))}
    assert len(rank) == len(p)
    return tuple(map(rank.get, p))


def shortest(n, k):
    half = (k + 1) // 2
    assert n == half + 2
    return (4 if k >= 3 and k % 2 else 2) * factorial(half)


def descent_code(p, k):
    """Integer version of the middle-slope code and inverse map."""
    n = len(p)
    m = isqrt(n) if n >= 9 else 0
    b = m + 1 if m else n
    c = n - 2 * m - 1
    d = k * m + b
    r = (k + 1) * c + 2 * d
    assert n <= (m + 1) * b
    middle = [d + i * (k + 1) + p[m + i] - p[m + i + 1] for i in range(c)]
    assert all(0 <= x < r for x in middle)
    assert all(a < b for a, b in zip(middle, middle[1:]))
    if m:
        assert r <= (k + 1) * n
    decoded = list(p[:m + 1])
    for i, x in enumerate(middle):
        decoded.append(decoded[-1] + d + i * (k + 1) - x)
    if m:
        decoded.extend(p[-m:])
    assert tuple(decoded) == p


def check_counts():
    total = 0
    seen = 0
    for n in range(10):
        counts = Counter()
        forced = Counter()
        for p in permutations(range(n)):
            total += 1
            threshold = bend(p)
            counts[threshold] += 1
            if n:
                descent_code(p, max(1, threshold))
                seen += 1
            if n >= 3:
                for k in (2 * n - 5, 2 * n - 4):
                    zero = p.index(0)
                    valley = (0 < zero < n - 1 and p[zero - 1] + p[zero + 1] > k)
                    assert (threshold > k) == valley
                    forced[k] += valley
        for k in range(1, 15):
            h = (k + 1) // 2
            f = sum(v for i, v in counts.items() if i <= k)
            if n < h + 2:
                assert f == factorial(n)
            if n == h + 2:
                assert factorial(n) - f == forced[k] == shortest(n, k)
            assert factorial(h) ** (n // (h + 1)) <= f
            for m in range((n - 1) // 2 + 1):
                c = n - 2 * m - 1
                b = (n + m) // (m + 1)
                r = (k + 1) * c + 2 * (b + k * m)
                assert f <= n ** (2 * m + 1) * comb(r, c)
            if n >= 9:
                assert f * k ** (k * n) <= n ** (2 * isqrt(n) + 1) * (k + 1) ** ((k + 1) * n)
    print(f"Exhaustive enumeration through length 9 checked {total} permutations.")
    print(f"Reconstructed {seen} nonempty permutations from middle-slope codes.")
    print("Shortest forbidden counts and both growth inequalities passed for k = 1,...,14.")


def trail(c, d, m):
    a = c + d
    r = a + 2 * (m + 2)
    return tuple(range(a, r, 2)) + tuple(range(r - 1, a, -2)) + tuple(range(a - 1, c - 1, -1))


def check_ends():
    tests = 0
    for k in range(1, 51):
        for m in range(50):
            tail = trail(3, k + 1, m)
            ambient = (0, 2) + tail + (1,)
            assert standardize(ambient) == ambient and bend(ambient) <= k
            assert bend(standardize(ambient[:-1])) == k + 1
            if k < 3:
                p = (1, 2) + tail + (0,)
                assert p[:3] == (1, 2, k + 4) and p[-2:] == (3, 0)
                assert standardize(p[:-1]) == standardize(ambient[:-1])
            else:
                p = (1, 0) + trail(2, k - 2, m)
                assert p[:3] == (1, 0, k)
                assert bend(standardize(p[:-1])) <= k
            assert standardize(p) == p
            assert len(p) > m and bend(p) == k + 1
            assert bend(standardize(p[1:])) <= k
            tests += 1
    print(f"Checked {tests} pairs of obstruction end-deletions and nonclosure witnesses.")


def host(p):
    r = len(p)
    h = 16 * (r + 1)
    w = h * (h + 4)
    n = r * w + h
    assert n == 256 * r**3 + 576 * r**2 + 336 * r + 16

    def arm(t, e):
        bottom = w * t + 3
        residue = 16 * t + 8 + 8 * e
        first = [bottom + i * (i + e) for i in range(h + 1)]
        last = list(range(w * t + h * (h + 1 + e) + residue, r * w + residue + 1, h))
        assert last[-2:] == [r * w + residue - h, r * w + residue]
        return first + last

    petals = []
    for t in p:
        petals.extend(arm(t, 0)[:0:-1])
        petals.extend(arm(t, 1))
    used = set(petals)
    assert len(used) == len(petals) and all(0 <= i < n and i % 4 != 2 for i in used)
    q = [i for i in range(n) if i not in used] + petals
    assert len(q) == n and bend(q) <= 3
    assert tuple(i // w for i in q if i % w == 3 and i < r * w) == p
    return n


def check_hosts():
    total = length = 0
    rng = Random(782136)
    for r in range(6):
        for p in permutations(range(r)):
            length += host(p)
            total += 1
    for r in range(6, 14):
        for _ in range(3):
            length += host(tuple(rng.sample(range(r), r)))
            total += 1
    print(f"Checked {total} classical hosts with {length} entries in all.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are active.")
    check_counts()
    check_ends()
    check_hosts()
