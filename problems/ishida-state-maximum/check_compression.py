"""Independent finite tests for the grid estimates in the paper.

The compression argument itself is formalized in Lean. The random
examples below exercise the definitions with labelled priority orders
and a concrete reverse decoder. They do not prove any asymptotic claim.
"""

from math import comb, prod
from random import Random

from check_counts import grids, run


def small_markets(random):
    """Check moving a block, factorial moments, and clipping."""
    cells = 0
    for n in range(1, 10):
        for repeat in range(6):
            ask = [random.sample(range(n), n) for _ in range(n)]
            keep = [random.sample(range(n), n) for _ in range(n)]
            if repeat == 0:
                ask = [list(range(n))] * n
                keep = [list(range(n))] * n
            factors = grids(ask, keep)
            moments = [[0] * (n-h+1) for h in range(n+1)]
            for mask, row in enumerate(factors):
                h = mask.bit_count()
                outside = [p for p in range(n) if (mask >> p) & 1 == 0]
                u = sum(row[p] == h + 1 for p in outside)
                for j in range(u+1):
                    moments[h][j] += comb(u, j)

                caps = [n * ((mask >> p) & 1) for p in range(n)]
                _, held = run(ask, keep, caps)
                w = set(r for r in range(n) if held[r] is not None)
                assert len(w) == h
                front = [sorted(order, key=lambda r: r not in w) for order in ask]
                for p in outside:
                    caps[p] = n
                    trials, _ = run(front, keep, caps)
                    assert trials[p] >= row[p]
                    assert set(ask[p][:row[p]-1]) <= w
                    caps[p] = 0

                for k in range(h+1):
                    a = h - k
                    z = sum(sum(row[p] > h-i for p in outside)
                            for i in range(1, k+1))
                    assert sum(max(row[p] - a, 0) for p in outside) <= n + z
                    assert a**(n+z) * prod(row) <= a**(n-h) * (a+1)**(n+z)
                cells += 1
            for h in range(n+1):
                for j, count in enumerate(moments[h]):
                    assert count <= comb(n, h+j)
                    if repeat == 0:
                        assert count == comb(n, h+j)
    print(f"Checked transfer, clipping, and moments on {cells:,} grids.")


def trial_count(order, priority, rows):
    """Return each rank, with h+1 marking an attempt past the block."""
    h = len(priority)
    ranks = {p: 0 for p in rows}
    pending = list(rows)
    held = {}
    while pending:
        p = pending.pop()
        ranks[p] += 1
        if ranks[p] > h:
            continue
        r = order[p][ranks[p]-1]
        q = held.get(r)
        if q is None or priority[r][q] < priority[r][p]:
            held[r] = p
            if q is not None:
                pending.append(q)
        else:
            pending.append(p)
    assert sum(a > h for a in ranks.values()) == max(len(rows) - h, 0)
    return ranks


def make_lists(order, priority, k):
    """Level j uses one-based position h-j+1."""
    lists = {}
    for j in range(1, k+1):
        for r in range(len(priority)):
            group = [p for p, row in enumerate(order) if row[-j] == r]
            lists[j, r] = sorted(group, key=priority[r].__getitem__, reverse=True)
    return lists


def expand(random, order, priority, h, k, g):
    n = len(order)
    lists = make_lists(order, priority, k)
    base = set(random.sample(range(n), h))
    outside = set(range(n)) - base
    pool = {k: {p for p in outside
                if trial_count(order, priority, base | {p})[p] > h-k}}
    gaps = {}
    for j in range(k, 0, -1):
        m = max(1, n // (16*h*2**(k-j)))
        gaps[j] = []
        for r in range(h):
            current = []
            for p in lists[j, r]:
                if p in base:
                    if current:
                        gaps[j].append(current)
                    current = []
                elif p in pool[j]:
                    current.append(p)
            if current:
                gaps[j].append(current)
        assert len(gaps[j]) <= 2*h
        pool[j-1] = {p for gap in gaps[j] for p in gap[m:]}
        assert len(pool[j]) - len(pool[j-1]) <= 2*h*m

    assert len(pool[0]) >= g
    trace = [set(random.sample(sorted(pool[0]), g))]
    depth = {}
    for j in range(1, k+1):
        added = set()
        for gap in gaps[j]:
            first = next((i for i, p in enumerate(gap) if p in trace[-1]), None)
            if first is not None:
                assert first > 0
                q = random.choice(gap[:first])
                assert q not in trace[-1] and q not in added
                depth[q] = j
                added.add(q)
        trace.append(trace[-1] | added)
        assert len(trace[-1]) <= g*2**j and trace[-1] <= pool[j]

    active = base | trace[-1]
    ranks = trial_count(order, priority, active)
    for j, stage in enumerate(trace):
        assert all(ranks[p] > h-j for p in stage)
    assert not (base & trace[-1])
    assert sum(k+1-j for j in depth.values()) <= 2*g*2**k

    # Decode using only the final restriction, roots, colours and
    # a subset of the inferred candidates at each stage.
    skipped = 0
    for colours in range(6):
        label = {p: random.randrange(1 << k).bit_length() for p in active}
        if colours == 0:
            label = {p: k for p in active}
        label.update(depth)
        current = trace[0].copy()
        for j in range(1, k+1):
            candidates = set()
            for r in range(h):
                last = None
                for p in lists[j, r]:
                    if p in current and last is not None:
                        candidates.add(last)
                    if p in active and label[p] == j:
                        last = p
            assert len(candidates) <= len(current)
            added = trace[j] - current
            assert added <= candidates
            skipped += len(candidates - added)
            current |= added
        assert active - current == base
    return len(active) - h, len([p for p in base if ranks[p] > h]), skipped


def main():
    if not __debug__:
        raise SystemExit("Run without -O so that all assertions are active.")
    random = Random(405173)
    small_markets(random)
    traces = total = displaced = skipped = 0
    for n, h in ((80, 3), (200, 5), (500, 7)):
        k = h
        for g in (1, 3, 5):
            for _ in range(8):
                order = [random.sample(range(h), h) for _ in range(n)]
                priority = [random.sample(range(n), n) for _ in range(h)]
                inserted, lost, extra = expand(random, order, priority, h, k, g)
                total += inserted
                displaced += lost
                skipped += extra
                traces += 1
    assert displaced > 0 and skipped > 0
    print(f"Decoded {traces} traces with {total:,} insertions. "
          f"{displaced} original holders passed the block. "
          f"Skipped {skipped:,} extra candidates across colourings.")


if __name__ == "__main__":
    main()
