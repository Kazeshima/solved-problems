"""Cross-check both spectra for words 0^p 1 0^q against every source mask.

The per-output minimum is computed separately in each orientation.
No proof code or external library is used.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product


def other(v):
    return len(v) - v.count("0")


def window(v, p, q):
    for i in range(len(v) + 1):
        if i and v[i - 1] == "1":
            continue
        a, b = v[:i], v[i:].lstrip("1")
        if other(a) >= p and other(b) >= q:
            return True
    return False


def exterior(v, p, q):
    h = v.rstrip("0")
    if len(h) == len(v) or not h:
        return False
    a, z = h[:-1], h[-1]
    d = p - other(a)
    return d >= 0 and (z != "1" or len(v) - len(h) > q + 1
                       or not a.endswith("0" * d))


@lru_cache(maxsize=None)
def masks(m, n):
    """Output positions index the concatenation of the two sources."""
    ans = []
    for pos in combinations(range(m + n), m):
        used = set(pos)
        a, b = iter(range(m)), iter(range(m, m + n))
        order = tuple(next(a) if i in used else next(b) for i in range(m + n))
        left = sum(i - 1 not in used for i in used)
        right = left + int(0 not in used) - int(m + n - 1 in used)
        ans.append((order, max(1, left), max(1, right)))
    return ans


def spectra(u, v):
    uv = u + v
    costs = {}
    for order, left, right in masks(len(u), len(v)):
        w = "".join(uv[i] for i in order)
        if w in costs:
            a, b = costs[w]
            left, right = min(a, left), min(b, right)
        costs[w] = left, right
    return tuple(Counter(values) for values in zip(*costs.values()))

def check(p, q, v, counts):
    u = "0" * p + "1" + "0" * q
    a, b = spectra(u, v)
    s = other(v)
    for values in (a, b):
        assert set(values) == set(range(1, max(values) + 1)), (u, v, a, b)
    assert max(a) <= min(p + q + 1, s + 1)
    assert max(b) <= min(p + q + 2, max(2, s + 1))
    assert (p + q + 1 in a) == window(v, p, q), (u, v, a)
    if p and q:
        assert max(a) >= min(p + q - 1, s), (u, v, a)
        assert (p + q + 2 in b) == window(v, p + 1, q + 1), (u, v, b)
        counts["interior marker"] += 1
    if s >= 2:
        near_end = exterior(v, p, q) or exterior(v[::-1], q, p)
        assert (s + 1 in b) == near_end, (u, v, b)
        counts["exterior criterion"] += 1
    counts["pairs"] += 1
    counts["masks"] += len(masks(len(u), len(v)))
    counts["distinct outputs"] += sum(a.values())


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are active")
    for alphabet, limit in [("01", 8), ("012", 5)]:
        counts = Counter()
        for p, q in product(range(5), repeat=2):
            for n in range(min(limit, 14 - p - q) + 1):
                for letters in product(alphabet, repeat=n):
                    check(p, q, "".join(letters), counts)
        print(f"Alphabet {alphabet}, both orientations")
        for key in sorted(counts):
            print(f"  {key}: {counts[key]}")
    examples = {
        ("00100", "011110"): ([7, 44, 29], [6, 40, 31, 3]),
        ("00100", "101101"): ([7, 47, 41, 3], [6, 49, 42, 1]),
        ("00100", "110011"): ([7, 44, 52, 14, 1], [6, 47, 50, 15]),
    }
    for (u, v), (left, right) in examples.items():
        a, b = spectra(u, v)
        assert dict(a) == dict(enumerate(left, 1))
        assert dict(b) == dict(enumerate(right, 1))
        print(f"u={u}, v={v}")
        print("  degree counts for (u,v)", sorted(a.items()))
        print("  degree counts for (v,u)", sorted(b.items()))
    u, v = "110", "00010"
    for w, expected in [("10100010", 2), ("10100100", 3)]:
        cost = min(c for order, c, _ in masks(len(u), len(v))
                   if "".join((u + v)[i] for i in order) == w)
        assert cost == expected
        print(f"u={u}, v={v}, w={w}, degree={cost}")
    print("All checks passed.")


if __name__ == "__main__":
    main()
