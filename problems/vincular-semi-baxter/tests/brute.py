"""Direct tests of the four vincular predicates and the refined result.

No automaton or generating function is used to find the avoiders or
their children. Delete the designated extremum of every next-level
avoider to recover the actual insertion sites of each parent.
"""
from collections import Counter, defaultdict
from itertools import combinations, permutations

from walks import histograms


PATTERNS = ("2-14-3", "2-41-3", "14-2-3", "3-2-14")


def hits(w, indices):
    """The four membership flags and both two-block occurrence counts."""
    u = v = x = y = False
    s = t = 0
    for i, j, k, l in indices:
        a, b, c, d = w[i], w[j], w[k], w[l]
        if k == j + 1:
            u |= b < a < d < c
            v |= c < a < d < b
        if j == i + 1:
            x |= a < c < d < b
            if l == k + 1:
                s += a < c < b < d
                t += c < a < d < b
        if l == k + 1:
            y |= c < b < a < d
    return (u, v, x, y), (s, t)


def label(w, pattern):
    """A second, local description of each label, using triples only."""
    if pattern == 3:
        w = w[::-1]
    if pattern < 2:
        h = k = 0
        for i, u in enumerate(w):
            if all(a < u for a in w[:i]):
                assert k == 0
                h += 1
            elif not any(u < a < b for a in w[:i] for b in w[i+1:]):
                k += 1
        return h, k
    stack = []
    size = 0
    for i, u in enumerate(w):
        smaller = [b for b in w[i+1:] if b < u]
        if not smaller:
            stack.append(size + 1)
            size = 0
        elif smaller == sorted(smaller, reverse=True):
            size += 1
    assert size == 0
    return tuple(stack)


def predicted(s, pattern):
    """List children from left to right in the working orientation."""
    if pattern < 2:
        h, k = s
        return ([(j+1, k+h-j) for j in range(h)]
                + [(h+1, i) for i in range(k, -1, -1)])
    out = []
    taken = 1
    for j, a in enumerate(s):
        for remaining in range(a, 0, -1):
            out.append((taken, remaining) + s[j+1:])
        taken += a
    return out + [(taken,)]


def records(w, j):
    """Use actual record values on the original (unreversed) permutation."""
    if j < 2:
        chosen = {v for i, v in enumerate(w) if min(w[:i+1]) == v}
        return tuple(v in chosen for v in range(len(w), 0, -1))
    if j == 2:
        chosen = {v for i, v in enumerate(w) if max(w[i:]) == v}
    else:
        chosen = {v for i, v in enumerate(w) if max(w[:i+1]) == v}
    return tuple(v in chosen for v in range(1, len(w)+1))


def check(limit=9):
    prev = None
    tested = edges = 0
    hist = histograms(limit)
    for n in range(limit+1):
        idx = list(combinations(range(n), 4))
        nodes = [dict() for _ in PATTERNS]
        links = [defaultdict(list) for _ in PATTERNS]
        pair = Counter()
        for w in permutations(range(1, n+1)):
            tested += 1
            flags, counts = hits(w, idx)
            pair[counts] += 1
            for j, bad in enumerate(flags):
                if bad:
                    continue
                q = label(w, j)
                nodes[j][w] = q
                if n:
                    i = w.index(n if j < 2 else 1)
                    parent = w[:i] + w[i+1:]
                    if j >= 2:
                        parent = tuple(b-1 for b in parent)
                    gap = i if j != 3 else n-1-i
                    links[j][parent].append((gap, q))
                    edges += 1
        assert all(pair[a,b] == pair[b,a] for a,b in pair)
        assert all(len(pool) == hist[n].total() for pool in nodes)
        joint = []
        if n:
            for j, prior in enumerate(prev):
                assert set(links[j]) == set(prior)
                counts = Counter(len(l) for l in links[j].values())
                assert counts == hist[n-1]
                joint.append(Counter((records(w, j), len(links[j][w])) for w in prior))
                for w, state in prior.items():
                    lifted = sorted(links[j][w])
                    assert len({i for i, _ in lifted}) == len(lifted)
                    assert [q for _, q in lifted] == predicted(state, j), (w, j)
            assert joint[0] == joint[1] == joint[2] == joint[3]
        print(f"n={n}: {len(nodes[0])} avoiders per class, "
              f"{len(pair)} distinct two-block count pairs")
        prev = nodes
    print(f"Tested {tested} permutations, {edges} edges across four trees.")
    print(f"All joint record/gap distributions and ordered transitions through parent size {limit-1} agree.")


if __name__ == "__main__":
    check()
