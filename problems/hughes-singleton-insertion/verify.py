"""Direct source-grid check of the formulas for positive common-period masks.

Only Python's standard library is needed. The proofs in Lean are independent
of these finite checks. Run with assertions enabled.
"""

from collections import Counter
from itertools import product
from random import Random


def degree(u, v, w):
    """Minimum number of u-runs, keeping the previous source in the state."""
    m, n = len(u), len(v)
    assert m + n == len(w)
    inf = m + n + 2
    from_u, from_v = [inf] * (m + 1), [inf] * (m + 1)
    from_v[0] = 0
    for t, char in enumerate(w):
        a, b = [inf] * (m + 1), [inf] * (m + 1)
        for i in range(max(t - n, 0), min(t, m) + 1):
            j = t - i
            if i < m and u[i] == char:
                a[i + 1] = min(from_u[i], from_v[i] + 1)
            if j < n and v[j] == char:
                b[i] = min(from_u[i], from_v[i])
        from_u, from_v = a, b
    answer = min(from_u[m], from_v[m])
    assert answer < inf, (u, v, w)
    return max(1, answer)


def primitive(t):
    return all((t + t)[s:s + len(t)] != t for s in range(1, len(t)))


def periods(p):
    # Binary complement lets us fix the first letter.
    for letters in product("01", repeat=p - 1):
        t = "0" + "".join(letters)
        if primitive(t):
            for q in range(1, p):
                if t[:q] == t[-q:]:
                    yield t, q


def check(t, q, h, j, k, ell, left="", right=""):
    """Build the four exchanged words literally, without commutation rules."""
    ab, bc, p, s = t * h, t * j, t * k, t * ell
    a, b, c = ab[:-q], ab[-q:], bc[q:]
    u, v = a + b + c, left + p + s + right
    w = left + a + p + b + s + c + right
    assert a and b and c and p and s and b + c == bc and primitive(t)
    info = t, q, h, j, k, ell, left, right
    d = degree(u, v, w)
    expected = 1 if q >= len(t) else 3 if k > h and k >= j and ell > j and ell >= h else 2
    assert d == expected, (info, u, v, w, d, expected)

    def vector(x, y):
        assert v == left + x + y + right
        assert w == left + a + x + b + y + c + right
        outcomes = (x + a + b + y + c, a + b + x + y + c,
                    a + x + y + b + c, a + x + b + c + y)
        return tuple(degree(u, v, left + word + right) for word in outcomes)

    assert vector(p, s) == (1, 1, 1, 1), info
    if q < len(t):
        result = vector(p[:-q], b + s)
        assert result == (2, 1, 1, 1 if h == k else 2), (info, result)
    return d


def main():
    if not __debug__:
        raise SystemExit("Run Python without -O.")
    count = Counter(check("010", 1, *exponents)
                    for exponents in product(range(1, 8), repeat=4))
    assert count[3] == 371
    print("ABA, exponents 1 to 7, empty contexts", sorted(count.items()))

    count = Counter(check(t, q, *exponents)
                    for p in range(3, 8) for t, q in periods(p)
                    for exponents in product(range(1, 4), repeat=4))
    print("Binary primitive roots, lengths 3 to 7, exponents 1 to 3", sorted(count.items()))

    rng = Random(20261212)
    roots = [(t, q) for p in range(3, 10) for t, q in periods(p)]

    def context():
        return "".join(rng.choice("012") for _ in range(rng.randrange(20)))

    count = Counter()
    for trial in range(1200):
        t, q = rng.choice(roots)
        h, j, k, ell = (rng.randrange(1, 7) for _ in range(4))
        if trial % 4 == 0:
            # b is a whole number of periods, strictly shorter than ab and bc.
            h, j = h + 1, j + 1
            q = len(t) * rng.randrange(1, min(h, j))
        elif trial % 4 == 1:
            # A larger alphabet with a nonconstant border.
            t, q = "01201", 2
        left, right = context(), context()
        count[check(t, q, h, j, k, ell, left, right)] += 1
    print("Random contexts, short and long overlaps", sorted(count.items()))


if __name__ == "__main__":
    main()
