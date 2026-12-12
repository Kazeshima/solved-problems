"""Cross-check the statements by enumerating every source mask in small boxes.

No output word is counted until all its possible masks have been considered.
Only Python's standard library is needed. The proofs are in Lean.
"""
from functools import lru_cache
from itertools import combinations, groupby, product


def blocks(word):
    return [(x, sum(1 for _ in group)) for x, group in groupby(word)]


def transitions(word):
    return {(x, y) for x, y in zip(word, word[1:]) if x != y}


def classified(u, v):
    if len(u) <= 1 or not v:
        return True
    if len(set(v)) == 1:
        return sum(x != v[0] for x in u) <= 1
    a, b = blocks(u), blocks(v)
    if len(a) != 2 or len(b) != 2:
        return False
    (x, p), (y, q) = a
    (s, c), (t, d) = b
    if x != s or y != t:
        return False
    return (p == q == 1 or (q == d == 1 and p <= c + 1)
            or (p == c == 1 and q <= d + 1))


def marker(word):
    return bool(word) and (len(set(word[:-1])) <= 1 or len(set(word[1:])) <= 1)


@lru_cache(maxsize=None)
def masks(m, n):
    """Output positions index the concatenation uv. Track consumed u positions."""
    ans = []
    for pos in combinations(range(m + n), m):
        used = set(pos)
        a, b = iter(range(m)), iter(range(m, m + n))
        order = tuple(next(a) if i in used else next(b) for i in range(m + n))
        starts = sum(i - 1 not in used for i in used)
        before = tuple(sum(j < i for j in used) for i in range(m + n))
        movable = tuple(i for i in range(1, m + n) if i - 1 in used and i not in used)
        ans.append((order, max(1, starts), before, movable))
    return ans


def check(u, v, counts):
    uv = u + v
    apart = not transitions(u).intersection(transitions(v))
    degrees, cuts, edges = {}, {}, []
    rigid = True
    for order, cost, before, movable in masks(len(u), len(v)):
        w = "".join(uv[i] for i in order)
        degrees[w] = min(degrees.get(w, cost), cost)
        signature = tuple(before[i] for i in range(1, len(w)) if w[i - 1] != w[i])
        if cuts.setdefault(w, signature) != signature:
            rigid = False
        if apart:
            for i in movable:
                edges.append((w, w[:i-1] + w[i] + w[i-1] + w[i+1:]))
    assert rigid == apart, (u, v)
    values = set(degrees.values())
    top = max(values)
    assert 1 in values and classified(u, v) == (2 not in values) == (top == 1), (u, v)
    low = len(blocks(u)) <= 2 and len(blocks(v)) <= 2
    marked = marker(u) or marker(v)
    if apart or low or marked:
        assert values == set(range(1, top + 1)), (u, v, values)
    for w, z in edges:
        assert abs(degrees[w] - degrees[z]) <= 1, (u, v, w, z)
    counts[0] += 1
    counts[1] += len(masks(len(u), len(v)))
    counts[2] += len(degrees)
    counts[3] += apart
    counts[4] += len(edges)
    counts[5] += low
    counts[6] += marked
    return degrees


def check_aligned(limit):
    counts = [0] * 7
    for p, q, c, d in product(range(limit + 1), repeat=4):
        u, v = "0"*p + "1"*q, "0"*c + "1"*d
        degrees = check(u, v, counts)
        bound = max(min(p, d), min(q, c))
        assert max(1, bound) <= max(degrees.values()) <= bound + 1
        for w, k in degrees.items():
            drops = w.count("10")
            assert drops <= k <= drops + 1 and drops <= bound
    print(f"Aligned exponents 0..{limit}   {counts[0]} pairs   {counts[2]} outputs")


def degree(u, v, w):
    """Independent grid recurrence for the larger jump examples."""
    states = {(0, False): 0}
    assert len(u) + len(v) == len(w)
    for t, letter in enumerate(w):
        nxt = {}
        for (i, prev), cost in states.items():
            j = t - i
            if i < len(u) and u[i] == letter:
                key = (i + 1, True)
                nxt[key] = min(nxt.get(key, len(w) + 1), cost + int(not prev))
            if j < len(v) and v[j] == letter:
                key = (i, False)
                nxt[key] = min(nxt.get(key, len(w) + 1), cost)
        states = nxt
    return max(1, min(states.values()))


def check_jumps(limit):
    for n in range(limit + 1):
        a = "".join("0"*i + "1" for i in range(n - 1, -1, -1))
        b = "".join("0"*i + "1" for i in range(n, 0, -1))
        u, v = "0"*n + "1", a + "0"
        assert u + v == b + "10"
        assert degree(u, v, b + "10") == 1
        assert degree(u, v, b + "01") == n + 1
    print(f"Adjacent jumps n = 0..{limit}   all degree pairs (1, n+1) verified")


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so the checks are active.")
    for alphabet, limit in [("01", 10), ("012", 8)]:
        counts = [0] * 7
        for length in range(limit + 1):
            for letters in product(alphabet, repeat=length):
                uv = "".join(letters)
                for i in range(length + 1):
                    check(uv[:i], uv[i:], counts)
        pairs, masks_seen, outputs, apart, edges, low, marked = counts
        print(f"Alphabet {alphabet}, total length 0..{limit}, both empty sources allowed")
        print(f"  {pairs} ordered pairs   {masks_seen} masks   {outputs} outputs across pairs")
        print(f"  {apart} transition-disjoint pairs   {edges} adjacent exchanges")
        print(f"  {low} pairs with at most two runs each   {marked} pairs with an endpoint marker")
    check_aligned(4)
    check_jumps(30)


if __name__ == "__main__":
    main()
