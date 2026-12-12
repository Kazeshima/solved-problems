#!/usr/bin/env python3
"""Independent finite checks for the cycle exchange note. Python 3.10+."""

from collections import Counter, defaultdict
from functools import lru_cache
from itertools import product

TAGS = (0, 1)  # V, U
ENDS = tuple(product(TAGS, repeat=2))


def emit(sources, h):
    used = [0, 0]
    out = []
    for side in h:
        out.append(sources[side][used[side]])
        used[side] += 1
    assert used == list(map(len, sources))
    return tuple(out)


@lru_cache(maxsize=None)
def turns(h, left, right):
    w = (left,) + h + (right,)
    return tuple(i for i, (x, y) in enumerate(zip(w, w[1:])) if x != y)


def triples(cuts):
    return tuple(zip(cuts, cuts[1:], cuts[2:]))


def exchange(h, cuts):
    x, y, z = cuts
    return h[:x] + h[y:z] + h[x:y] + h[z:]


def ties(h, period, offset):
    # Read the streams beyond the finite projections if needed.
    phases = [0, offset]
    equal = set()
    for i, side in enumerate(h):
        if phases[0] == phases[1]:
            equal.add(i)
        phases[side] = (phases[side] + 1) % period
    if phases[0] == phases[1]:
        equal.add(len(h))
    return equal


def nearest(h, left, right, free):
    """Minimize the count error subject to saving at least two turns.

    At each cut retain one cheapest prefix for each U count and last tag.
    The two finite source lengths are deliberately ignored in this DP.
    """
    given = set(turns(h, left, right))
    goal = sum(h)
    layers = [{(0, left): (0, None)}]
    for i in range(len(h)):
        nxt = {}
        for (used, last), (cost, _) in layers[-1].items():
            for side in TAGS:
                if i not in free and (side != last) != (i in given):
                    continue
                new = used + side, side
                value = cost + (side != last), (used, last)
                if new not in nxt or value < nxt[new]:
                    nxt[new] = value
        layers.append(nxt)
    i = len(h)
    candidates = []
    for (used, last), (cost, _) in layers[-1].items():
        if i not in free and (right != last) != (i in given):
            continue
        if cost + (right != last) <= len(given) - 2:
            candidates.append((abs(used - goal), (used, last)))
    delta, state = min(candidates)
    assert delta > 0
    e = int(state[0] < goal)
    reverse = []
    for layer in reversed(layers[1:]):
        reverse.append(state[1])
        _, state = layer[state]
    return tuple(reversed(reverse)), e, delta


def select(h, left, right, free):
    """Construct an exact move, starting with any given minimum mask."""
    cuts = turns(h, left, right)
    assert len(cuts) >= 3
    active = free.intersection(cuts)
    if len(active) <= 1:
        return h, next(t for t in triples(cuts) if active.issubset(t)), "sparse"

    p, e, delta = nearest(h, left, right, free)
    gain = [0]
    for side in p:
        gain.append(gain[-1] + (1 if side != e else -1))
    _, x, z = min(
        (j - i, i, j)
        for i in free for j in range(i + 1, len(p) + 1)
        if gain[j] - gain[i] >= delta
    )
    assert z in free and gain[z] - gain[x] == delta
    assert all(0 < gain[j] - gain[x] < delta for j in range(x + 1, z))
    chosen = p[:x] + tuple(1 - b for b in p[x:z]) + p[z:]
    steps = turns(chosen, left, right)
    assert len(steps) == len(cuts) and sum(chosen) == sum(h)
    lo, hi = steps.index(x), steps.index(z)
    if hi == lo + 1:
        start = min(lo, len(steps) - 3)
        return chosen, steps[start:start+3], "adjacent"
    assert hi >= lo + 3
    return chosen, steps[lo:lo+3], "interior"


@lru_cache(maxsize=None)
def masks(n):
    rows = [[] for _ in range(n + 1)]
    for h in product(TAGS, repeat=n):
        rows[sum(h)].append(h)
    return rows


def tables(sources):
    v, u = sources
    return {h: emit(sources, h) for h in masks(len(u)+len(v))[len(u)]}


def costs(words, left, right):
    # The oracle recomputes minima from all literal masks. No heads,
    # compatibility criteria or count relaxation occur here.
    least = {}
    for h, w in words.items():
        cost = len(turns(h, left, right))
        if w not in least or cost < least[w]:
            least[w] = cost
    return least


def check_cycles(max_n, max_period):
    stats = Counter()
    for n in range(2, max_n + 1):
        for d in range(1, max_period + 1):
            for offset in range(d):
                for m in range(1, n):
                    v = tuple(i % d for i in range(n-m))
                    u = tuple((offset+i) % d for i in range(m))
                    words = tables((v, u))
                    free = {h: ties(h, d, offset) for h in words}
                    stats["parameters"] += 1
                    for left, right in ENDS:
                        least = costs(words, left, right)
                        stats["masks_with_ends"] += len(words)
                        valid = set()
                        for h, w in words.items():
                            r = least[w]
                            cuts = turns(h, left, right)
                            if r < 3 or len(cuts) != r:
                                continue
                            stats["eligible_minima"] += 1
                            good = False
                            for t in triples(cuts):
                                cand = exchange(h, t)
                                exact = least[words[cand]] == r - 2
                                if len(free[h].intersection(t)) >= 2:
                                    assert exact
                                    stats["two_free_triples"] += 1
                                good |= exact
                            if r <= 6 or len(free[h].intersection(cuts)) <= 2:
                                assert good
                            if good:
                                valid.add(w)
                            best, triple, branch = select(h, left, right, free[h])
                            assert words[best] == w
                            best_cuts = turns(best, left, right)
                            assert len(best_cuts) == r and triple in triples(best_cuts)
                            assert least[words[exchange(best, triple)]] == r - 2
                            stats[branch] += 1
                        assert valid == {w for w, c in least.items() if c >= 3}
                        stats["eligible_outputs"] += len(valid)
    print(f"Cycles of periods 1..{max_period}, all relative offsets, "
          f"positive lengths of total 2..{max_n}, all four boundaries")
    for key in ("parameters", "masks_with_ends", "eligible_outputs",
                "eligible_minima", "two_free_triples", "sparse", "adjacent", "interior"):
        print(f"  {key} {stats[key]}")

def reversible(u, v):
    edges = list(zip(u, u[1:])) + list(zip(v, v[1:]))
    return all((a == c) == (b == d) for a, b in edges for c, d in edges)


@lru_cache(maxsize=None)
def factors(w):
    return {w[i:j] for i in range(len(w)) for j in range(i+1, len(w)+1)}


def hereditary(u, v):
    return all(reversible(a, b) for a in factors(u) for b in factors(v)
               if a[0] == b[0] and a[-1] == b[-1] and set(a) == set(b))


def check_factors(alphabet, max_n):
    count = extra = tested = 0
    for n in range(max_n + 1):
        for w in product(range(alphabet), repeat=n):
            for m in range(n + 1):
                u, v = w[:m], w[m:]
                if not hereditary(u, v):
                    continue
                count += 1
                extra += not reversible(u, v)
                words = tables((v, u))
                for left, right in ENDS:
                    seen = set(costs(words, left, right).values())
                    assert all(r - 2 in seen for r in seen if r >= 3)
                    tested += len(words)
    print(f"Matched factors on {alphabet} letters, total 0..{max_n}, "
          f"including empty sources and all four boundaries")
    print(f"  qualifying_pairs {count}")
    print(f"  qualifying_nonreversible_pairs {extra}")
    print(f"  masks_with_ends {tested}")


def example():
    # Ma, Zhang and Hughes, Proposition 5. Their bad minimum is supplied
    # directly to the constructive algorithm, without a search over minima.
    v, u = tuple("01010101"), tuple("01010")
    bad = tuple(int(c == "U") for c in "UVVVVUVUUVVVU")
    words = tables((v, u))
    least = costs(words, 0, 0)
    w = words[bad]
    assert "".join(w) == "0010110011010"
    assert least[w] == len(turns(bad, 0, 0)) == 8
    drops = [least[words[exchange(bad, t)]] // 2 for t in triples(turns(bad, 0, 0))]
    assert drops == [2] * 6
    best, t, branch = select(bad, 0, 0, ties(bad, 2, 0))
    assert words[best] == w and len(turns(best, 0, 0)) == 8
    assert t in triples(turns(best, 0, 0))
    new = exchange(best, t)
    assert least[words[new]] == len(turns(new, 0, 0)) == 6
    print("Ma-Zhang-Hughes, Proposition 5")
    print(f"  six degrees {drops}")
    print(f"  chosen mask {''.join('VU'[c] for c in best)} via {branch}")
    print(f"  cuts {t}, new mask {''.join('VU'[c] for c in new)}")
    print(f"  new output {''.join(words[new])}, degree 3")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled")
    example()
    check_cycles(11, 5)
    check_factors(2, 8)
    check_factors(3, 6)
    print("All checks passed.")
