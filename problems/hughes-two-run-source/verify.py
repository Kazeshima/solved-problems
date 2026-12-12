"""Independent enumeration of source masks and two-run witnesses.

Each mask supplies costs for both choices of the inserted source.
All masks of a word are retained through aggregate statistics, including
the intersection of their possible positions at the transition.
"""

from collections import Counter
from functools import lru_cache
from itertools import combinations, product


def other(v, x):
    return len(v) - v.count(x)


@lru_cache(maxsize=None)
def masks(m, n):
    for_word = []
    for pos in combinations(range(m + n), m):
        tag = set(pos)
        a, b = iter(range(m)), iter(range(m, m + n))
        order = tuple(next(a) if i in tag else next(b) for i in range(m + n))
        left = sum(i - 1 not in tag for i in tag)
        right = left + int(0 not in tag) - int(m + n - 1 in tag)
        for_word.append((order, left, max(1, right), pos))
    return for_word


def enumerate_masks(p, q, v):
    m = p + q
    pool = "0" * p + "1" * q + v
    records = {}
    for order, d, e, pos in masks(m, len(v)):
        w = "".join(pool[i] for i in order)
        # When exactly p letters of M have been read, the number
        # of letters read from v ranges from lo through hi.
        lo, hi = pos[p - 1] + 1 - p, pos[p] - p
        if w in records:
            a, b, low, high, first = records[w]
            records[w] = (min(a, d), min(b, e), max(low, lo), min(high, hi),
                          first if first == pos[p] else -1)
        else:
            records[w] = d, e, lo, hi, pos[p]
    return records


def capacities(v, p, q, side):
    # Linear scan of the unrestricted word.
    s, t = 0, other(v, "1")
    left = min(q + side - 1, t - side)
    inside = 0
    for z in v:
        s += int(z != "0")
        t -= int(z != "1")
        if s and t:
            inside = max(inside, min(s, p + side) + min(t, q + side) - side)
    right = min(p + side - 1, s - side)
    return inside, left, right


def expand(v, x, p, d, reserve=False):
    """Enlarge d gaps, reserving the first when requested."""
    if not d:
        return p * x + v
    assert 0 < d <= p and d + reserve <= other(v, x)
    ans = ""
    spent = 0
    for z in v:
        if z != x and spent < d:
            if reserve:
                reserve = False
            else:
                ans += x * (p - d + 1 if spent == 0 else 1)
                spent += 1
        ans += z
    assert spent == d
    return ans


def interior(v, p, q, side, records, stats):
    for i in range(1, len(v)):
        a, b = v[:i], v[i:][::-1]
        l, r = other(a, "0"), other(b, "1")
        for d in range(1 - side, min(p, l - side) + 1):
            for e in range(1 - side, min(q, r - side) + 1):
                s = expand(a, "0", p, d, bool(side))
                t = expand(b, "1", q, e, bool(side))
                w = s + t[::-1]
                row = records[w]
                assert row[side] == d + e + side, (v, p, q, side, w, row)
                assert row[2] <= i <= row[3], (v, p, q, i, w, row)
                stats["pinned"] += 1


def exterior(v, p, q, side, k, records, stats):
    a0 = len(v) - len(v.lstrip("0"))
    b = len(v) - a0 - len(v[a0:].lstrip("1"))
    tail = v[a0 + b:]
    if not tail:
        stats["aligned"] += 1
        return
    a = a0 - side
    assert a >= 0
    if not b or p < a:
        assert v[side] != "1"
        s = expand(v[side:], "1", q, k - side)
        stats["simple"] += 1
    else:
        t = other(tail, "1")
        u = k - t
        g = q - (k - side)
        assert 1 <= b <= u <= a and g >= 1
        lead = "".join("1" * (1 + g * int(i == b)) + "0" for i in range(1, u + 1))
        s = lead + "0" * (a - u) + "1" * b + expand(tail, "1", t - side, t - side)
        stats["double"] += 1
    w = "0" * (p + side) + s
    row = records[w]
    assert row[side] == k and row[4] == p + side, (v, p, q, side, k, w, row)


def check(alphabet, limit):
    stats = Counter()
    for p, q in product(range(1, 6), repeat=2):
        for n in range(min(limit, 14 - p - q) + 1):
            for letters in product(alphabet, repeat=n):
                v = "".join(letters)
                records = enumerate_masks(p, q, v)
                stats["pairs"] += 1
                stats["masks"] += len(masks(p + q, n))
                stats["outputs"] += len(records)
                for side in (0, 1):
                    inside, left, right = capacities(v, p, q, side)
                    score = max(1, inside, left, right)
                    spectrum = {r[side] for r in records.values()}
                    top = max(spectrum)
                    assert spectrum == set(range(1, top + 1))
                    assert top in (score, score + 1), (v, p, q, side, top, score)
                    stats["H" if score == top else "H+1"] += 1
                    interior(v, p, q, side, records, stats)
                    for k in range(max(2, inside + 1), left + 1):
                        exterior(v, p, q, side, k, records, stats)
    print("Alphabet", alphabet, dict(stats), flush=True)


def examples():
    for p, q, v, side, w, k, top in [
        (3, 5, "000110", 0, "00010110101110", 4, 5),
        (2, 3, "000110", 1, "00010110110", 3, 3),
    ]:
        records = enumerate_masks(p, q, v)
        assert max(1, *capacities(v, p, q, side)) == k
        assert records[w][side] == k
        assert max(r[side] for r in records.values()) == top
        print("Example", p, q, v, side, w, k, top, flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are active")
    examples()
    check("01", 8)
    check("012", 5)
    print("All checks passed.")
