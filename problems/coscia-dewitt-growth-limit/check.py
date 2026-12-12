"""Finite checks for the growth-limit argument. Python 3.10+ standard library.

The small constants used for these tests exercise the local transformations.
The proof of their asymptotic availability is separate.
"""
from collections import Counter
from itertools import chain, permutations, product
from random import Random


def bend(p):
    return max((a + c - 2*b for a, b, c in zip(p, p[1:], p[2:])), default=0)


def good_path(p, k):
    return len(set(p)) == len(p) and bend(p) <= k


def good_cycle(p, k):
    return len(p) >= 3 and len(set(p)) == len(p) and bend(p + p[:2]) <= k


def edges(p):
    return tuple(zip(p, p[1:] + p[:1]))


def without(p, start, end):
    """Open a cycle at an edge, retaining endpoints in the indicated order."""
    i = p.index(start)
    q = p[i:] + p[:i]
    if q[1] == end:
        q = q[:1] + q[:0:-1]
    assert q[-1] == end
    return q


def width(t, p, cycles):
    return sum((a < t) != (b < t) for a, b in chain(
        zip(p, p[1:]), *(edges(q) for q in cycles)))


def width_drop(old, new):
    labels = set(chain(old[0], *old[1]))
    assert set(chain(new[0], *new[1])) <= labels
    assert all(width(t, *new) <= width(t, *old) for t in labels)


def transfer(p, cycles, lo, hi, stats):
    """Connect the first endpoint to lo and release hi, from any component."""
    if lo in p:
        i, j = p.index(lo), p.index(hi)
        if i == j + 1:
            stats["rotation"] += 1
            q = p[:i][::-1] + p[i:]
            b = q.index(p[0])
            assert q[:b+1][::-1] + q[b+1:] == p
            return q, cycles
        assert j == i + 1 and j >= 3
        stats["new cycle"] += 1
        return p[j:], cycles + (p[:j],)
    q = next(q for q in cycles if lo in q)
    stats["absorption"] += 1
    return without(q, hi, lo) + p, tuple(r for r in cycles if r != q)


def advancing_step(p, cycles, k, m, j, stats):
    """One step with the chosen active endpoint already facing left."""
    e = p[0]
    t = e - m
    if p[1] > e + m:
        stats["erase"] += 1
        return p[1:], cycles

    # A descending crossing on the main path, or a crossing on a cycle.
    for hi, lo in zip(p, p[1:]):
        if lo < t and hi >= e + m:
            return transfer(p, cycles, lo, hi, stats)
    for q in cycles:
        for x, y in edges(q):
            lo, hi = sorted((x, y))
            if lo < t and hi >= e + m:
                return transfer(p, cycles, lo, hi, stats)

    assert width(t, p, cycles) <= 4*m + 1
    for lo, hi in zip(p, p[1:]):
        if lo < t and hi >= e + j:
            return transfer(p, cycles, lo, hi, stats)

    for q in (p,) + cycles:
        for oriented in (q, q[::-1]):
            r = oriented if q == p else oriented + oriented[:2]
            for u, v, w in zip(r, r[1:], r[2:]):
                if not (u < t <= v and w >= e + 2*j):
                    continue
                if v > e:
                    stats["near upper"] += 1
                    p, cycles = transfer(p, cycles, u, v, stats)
                    assert p[:2] == (v, w)
                    return p[1:], cycles
                assert v < e
                stats["near lower"] += 1
                while len(p) > 1 and p[0] < e + j and p[1] + v > 2*p[0] + k:
                    assert p[1] > p[0]
                    p = p[1:]
                if p[0] < e + j:
                    if len(p) == 1:
                        stats['singleton absorption'] += 1
                    p, cycles = transfer(p, cycles, v, w, stats)
                assert p[0] >= e + j
                return p, cycles

    # This cut permits a split into separately treated intervals.
    stats["split"] += 1
    for q in (p,) + cycles:
        for oriented in (q, q[::-1]):
            r = oriented if q == p else oriented + oriented[:2]
            for i, (x, y) in enumerate(zip(r, r[1:])):
                if x < t <= y:
                    assert y < e + j
                    if i + 2 < len(r):
                        assert r[i+2] < e + 2*j
    return None


def verify_step(p, cycles, k, m, j, stats):
    assert good_path(p, k) and all(good_cycle(q, k) for q in cycles)
    assert m >= k and j > m
    r = advancing_step(p, cycles, k, m, j, stats)
    if r is not None:
        q, out = r
        assert q[0] >= p[0] + m and q[-1] == p[-1]
        assert good_path(q, k) and all(good_cycle(w, k) for w in out)
        assert len(set(chain(q, *out))) == len(q) + sum(map(len, out))
        width_drop((p, cycles), r)
    return r


def valley(a, d, i, offset=0, *, rows):
    """Two interlaced quadratic arms, then constant stride."""
    w = d * (d + 4)
    start = a + i*w

    def arm(e):
        c = offset + 16*i + 8 + 8*e
        assert 8 <= c <= d - 16
        b = [start + 3 + j*(j+e) for j in range(d + 1)]
        b.extend(range(start + (d+1+e)*d + c, a + total + c + 1, d))
        assert b[-1] == a + total + c and b[-1] - b[-2] == d
        return tuple(b)

    total = rows * w
    p = arm(0)[:0:-1] + arm(1)
    assert good_path(p, 3) and all((x-a) % 4 != 2 for x in p)
    return p


def regions(h, K, pairs, rises, fixed=()):
    """Example bridge/valley systems. Test with small safe strides."""
    assert 0 <= rises <= 2
    fixed = set(fixed)
    d = 16 * (5 + (K + 16*pairs + 4*len(fixed)) // 4)
    total = pairs*d*(d+4)
    for shift in range(d//4+1):
        a = h - total - d//2 + shift
        words = [valley(a, d, i, rows=pairs) for i in range(pairs)]
        if fixed.isdisjoint(chain(*words)):
            break
    else:
        raise AssertionError("template not found")

    q = a - 3*d*d
    while any(q <= x < q + 3*d*d for x in fixed):
        q -= 3*d*d
    through = []
    used = set()
    for e in range(rises):
        for c in range(8, d-15):
            base = q-4+c
            if (base-a) % 4 != 2 or base % d in used:
                continue
            if any((x-base) % d == 0 for x in fixed):
                continue
            z = base + (h-K-1-base)//d*d
            if z >= h+K-d:
                break
        else:
            raise AssertionError("residue not found")
        used.add(base % d)
        w = tuple(q-1+i*(i+e) for i in range(1, d+1))
        w += tuple(range(base+(d+1+e)*d, z+1, d))
        assert w[0] == q+e and good_path((q-1,) + w + (h+K,), 3)
        through.append(w)
    labels = tuple(chain(*words, *through))
    assert all(q <= x < h and x not in fixed for x in labels)
    assert len(labels) == len(set(labels))
    for p in words:
        assert good_path((h+K,) + p + (h+K+1,), 3)
    for p in words + through:
        assert h + K - d <= p[-1] <= h - K - 1
    return q, words, through


def stack_cycles(blocks, m):
    """Cycle mode, with highest labels adjacent and one extra final hole."""
    out = blocks[0]
    for i, p in enumerate(blocks[1:], 1):
        h = i*m - 2
        old = without(out, h, h-1)
        low = p.index(0)
        new = without(p, 0, p[low-1])
        out = old + tuple(x + i*m for x in new)
    h = len(blocks)*m - 2
    return without(out, h, h-1)


def pack(blocks, m, cyclic, k, pad=0):
    """Fill omitted ranks through every copy and check a full permutation."""
    n = len(blocks)
    assert n % 2 == 0
    holes = sorted(set(range(m)).difference(blocks[0]))
    assert all(set(p) == set(blocks[0]) for p in blocks)
    if cyclic:
        assert holes and max(blocks[0]) == m-2
        main = stack_cycles(blocks, m)
    else:
        main = tuple(x+i*m for i, p in enumerate(blocks) for x in p)
    assert good_path(main, k)

    wires = []
    for i, t in enumerate(holes):
        if cyclic and i == 0:
            wires.append(tuple(range(t, n*m, m)))
        else:
            wires.append(tuple(range(t, n*m, 2*m)))
            wires.append(tuple(range(t+m, n*m, 2*m)))
    pairs = (len(wires) + int(cyclic)) // 2
    offset = 8 * (m + 1)
    d = offset + 16*(pairs+2)
    top = pairs*(d+4)*d+d+2*m
    valleys = [valley(0, d, i, offset, rows=pairs) for i in range(pairs)]
    occupied = set(chain(*valleys))
    answer = list(range(pad))
    answer.extend(pad+x for x in range(top) if x not in occupied)
    gap = pad + top
    climbs = [tuple(gap+x for x in w) for w in wires]
    primary = tuple(gap+x for x in main)
    if not cyclic:
        answer.extend(primary)
    for i, p in enumerate(valleys):
        if i or not cyclic:
            answer.extend(reversed(climbs[2*i-int(cyclic)]))
        answer.extend(pad+x for x in p)
        answer.extend(climbs[2*i+1-int(cyclic)])
    if cyclic:
        answer.extend(primary)
    assert len(answer) == gap + n*m
    assert min(answer) == 0 and max(answer) == len(answer)-1
    assert good_path(answer, k)
    # Recover the tuple from visible edges in occupied positions.
    if cyclic:
        j = blocks[0][-1]
        assert all(p[0] == 0 and p[-1] == j for p in blocks)
        for i, p in enumerate(blocks):
            base = gap+i*m
            used = set(p)
            seen = {frozenset((x-base, y-base)) for x, y in zip(answer, answer[1:])
                    if x-base in used and y-base in used}
            seen.add(frozenset((m-3, m-2)))
            if i:
                seen.add(frozenset((0, j)))
            assert seen == {frozenset(e) for e in edges(p)}
    else:
        for i, p in enumerate(blocks):
            base = gap+i*m
            used = set(p)
            assert tuple(x-base for x in answer if x-base in used) == p
    assert answer[:2] == [0, 1]
    n = len(answer)
    assert answer[-2] + n <= 2*answer[-1] + k
    answer.extend((n, n+1))
    assert good_path(answer, k)
    return len(answer)


def test_moves():
    count = 0
    stats = Counter()
    for n in range(2, 10):
        for p in permutations(range(n)):
            if bend(p) <= 3:
                verify_step(p, (), 3, 3, 6, stats)
                count += 1
    i = 30
    left = tuple(x*x for x in range(i, 0, -1))
    right = tuple(x*(x+1) for x in range(i+2))
    e = i*(i+1)
    for start in [(e-1,), (e+1,), (e+1,e+7)]:
        verify_step(start + left + right, (), 3, 8, 12, stats)
    c = left + right[:-1]
    verify_step((e-15, e-14), (c,), 3, 8, 12, stats)
    verify_step(tuple(range(12, 22)) + (2,), (), 3, 8, 12, stats)
    verify_step((1, 200), (), 3, 8, 12, stats)
    # Erase to a singleton while the far neighbor remains on a cycle.
    left2 = tuple(x*x + max(0, x-6) for x in range(i+1, 0, -1))
    verify_step((e+1, e+6), (right+left2,), 3, 8, 12, stats)
    assert stats['singleton absorption']
    assert all(stats[x] for x in (
        "erase", "split", "rotation", "new cycle", "absorption", "near lower", "near upper"))
    companions = 0
    for n in range(5, 9):
        for p in permutations(range(n)):
            for cut in range(2, n-2):
                q, c = p[:cut], p[cut:]
                if min(c) != c[0] or c[1] > c[-1]:
                    continue
                if good_cycle(c, 3) and good_path(q, 3):
                    verify_step(q, (c,), 3, 3, 5, stats)
                    companions += 1
    print(f"Checked {count} small paths, {companions} path-cycle pairs and seven targeted transitions.")


def test_dense():
    count = 0
    for p in permutations(range(8)):
        if not good_cycle(p, 3):
            continue
        r = tuple(2*x for x in p)
        for h in range(5, 14, 2):
            c = tuple(range(1, h+1, 4))
            c += tuple(reversed(range(3, h+1, 4)))
            assert good_cycle(c, 6)
            # h is the cluster maximum. Remove its occupied level in c.
            cut = c.index(h)
            part = c[cut+1:] + c[:cut]
            # Start the main cycle below h.
            i = r.index(0)
            s = r[i:] + r[:i]
            i = 1
            while i < len(s):
                if s[i] < h:
                    i += 1
                    continue
                j = i + 1
                while j < len(s) and s[j] >= h:
                    j += 1
                if max(s) not in s[i:j]:
                    out = s[:i] + part + s[j:]
                    assert good_cycle(out, 6)
                    width_drop(((), (s, c)), ((), (out,)))
                    count += 1
                i = j
    assert count
    print(f"Checked {count} excursion replacements and all corresponding cut widths.")


def test_strips():
    rng = Random(247035)
    count = 0
    for k in (3, 7, 19, 61):
        for _ in range(15):
            h = rng.randrange(100, 100000)
            a = rng.randrange(5)
            b = rng.randrange(3)
            F = {h-rng.randrange(1, 2000000) for _ in range(12)}
            d = 16 * (5 + (k + 16*a + 4*(len(F)+2)) // 4)
            # Include obstructions close to both ends of a possible row.
            F.add(h-d//2+8)
            F.add(h-a*d*(d+4)-d//2+3)
            q, pairs, moves = regions(h, k, a, b, F)
            assert all(p[0] <= h-k-1 and p[-1] <= h-k-1 for p in pairs)
            assert all(p[0] == q+i for i, p in enumerate(moves))
            count += 1
    print(f"Checked {count} connector systems with prescribed unavailable positions.")



def test_sparse_merges():
    count = 0
    for h in (50000, 97430):
        K = 9
        q, _, (u, v) = regions(h, K, 0, 2)
        d = 64
        low = valley(q-17-d*(d+4), d, 0, rows=1)
        assert low[0] == q-9 and low[-1] == q-1
        cycle = low + u + (h,) + v[::-1]
        assert max(cycle) == h and good_cycle(cycle, 3)

        # No light crossing. An edge adjacent to the high minimum gives
        # two ports, served from the lower fragment by separate climbs.
        r = tuple(range(h+1, h+21, 2)) + tuple(range(h+20, h+1, -2))
        assert good_cycle(r, 3)
        out = low + u + r + v[::-1]
        assert good_cycle(out, 3)
        assert max(out) == max(r)
        assert width(q, (), (out,)) == 2
        count += 1

        # A bridge crossing lightly. Reuse its high and low outer pieces,
        # send one climbing path to the high piece, and cap the two
        # remaining low ports against one another.
        occupied = set(cycle)
        p = tuple(x for x in range(q-6, h+21) if x not in occupied)
        assert good_path(p, 3)
        lo = tuple(x for x in p if x < q)
        hi = tuple(x for x in p if x >= h)
        out = lo + low + u + hi
        assert good_path(out, 3)
        assert out[:2] == p[:2] and out[-2:] == p[-2:]
        assert width(q, out, ()) == 1
        count += 1

    # A long crossing with its lower endpoint u inside the rebuilt strip.
    # A second long crossing goes directly over the strip.  The two
    # crossing charges at cuts t<=u use the edge below u and the latter
    # crossing respectively.
    d = 256
    stride = d*(d+4)
    deep = valley(0, stride, 0, rows=1)
    u = deep[1]
    h = u+2
    high = valley(h, d, 0, rows=1)
    r = deep + high + (high[-1]+1,)
    assert good_cycle(r, 3)
    q, _, (up, down) = regions(h, 9, 0, 2, fixed=(u,))
    assert q <= u < h and deep[2] < q and deep[-3] < q
    low = valley(q-17-64*68, 64, 0, rows=1)
    c = low + up + (h,) + down[::-1]
    assert good_cycle(c, 3) and set(c).isdisjoint(r)
    old = without(r, h+3, h+4)
    out = low + up + old + down[::-1]
    assert good_cycle(out, 3)
    top = max(out)
    assert any({x,y} == {top,top-1} for x,y in edges(out))
    assert width(q, (), (out,)) == 4
    for t in (q, (h+q)//2, u, u+1, h-1):
        assert width(t, (), (r,)) == 2
        assert width(q, (), (out,)) <= width(t, (), (r, c)) + 2
    count += 1

    types = 0
    for ll, hh, lh in product(range(1, 8), range(8), range(9)):
        if not (hh or lh):
            continue
        pieces = ["LL"] * ll
        if lh:
            pieces.append("LH")
        pieces += ["HH"] * hh
        pieces.extend("HL" if j % 2 else "LH" for j in range(1, lh))
        cross = sum(a[-1] != b[0] for a, b in edges(pieces))
        assert cross == (lh % 2 if lh else 2)
        types += 1
    print(f"Checked {count} sparse mergers and {types} combinations of port types.")


def test_stacks():
    rng = Random(314159)
    tests = total = 0
    for k in (3, 4, 9):
        for cyclic, m, used in [
            (False, 5, (0, 3, 4)),
            (False, 8, tuple(range(8))),
            (True, 4, (0, 1, 2)),
            (False, 7, (0, 3, 4, 5, 6)),
            (False, 9, (0, 1, 2, 3, 5, 7, 8)),
            (True, 8, (0, 1, 2, 3, 4, 5, 6)),
            (True, 9, (0, 1, 2, 4, 6, 7)),
        ]:
            if cyclic:
                # Common j and orientation from 0 to j give one
                # rooted representative per undirected cycle.
                options = [p for p in permutations(used) if good_cycle(p, k)
                           and any({x,y} == {m-3,m-2} for x,y in edges(p))
                           and p[0] == 0 and p[-1] == 1]
            else:
                options = [p for p in permutations(used) if good_path(p, k)
                           and p[:2] == (0, 3) and p[-2:] == (m-2, m-1)]
            assert options
            for copies in (2, 6, 12):
                blocks = rng.choices(options, k=copies)
                total += pack(blocks, m, cyclic, k, pad=rng.randrange(35))
                tests += 1
    print(f"Checked {tests} framed stacks totaling {total} labels.")


def successors(state, k, w):
    """Finite search with offsets from the least unused label."""
    a, b, mask = state
    for d in range(min(w, 2*b+k-a)+1):
        bit = 1 << d
        if bit & mask:
            continue
        moved = mask | bit
        jump = 0
        while moved & 1:
            moved >>= 1
            jump += 1
        yield b-jump, d-jump, moved


def transfer_graph(k, w):
    """Root component with each edge choice retained separately."""
    root = (-2, -1, 0)
    order = [root]
    seen = {root}
    reverse = {}
    out = {}
    for u in order:
        nbrs = out[u] = list(successors(u, k, w))
        for v in nbrs:
            a, b, mask = v
            assert -2*(w+1) <= a <= w and -w-1 <= b <= w
            assert not mask & 1 and mask < 2**(w+1)
            reverse.setdefault(v, []).append(u)
            if v not in seen:
                seen.add(v)
                order.append(v)
    # Intersect the forward and backward reachable sets.
    order = [root]
    index = {root: 0}
    for v in order:
        for u in reverse.get(v, []):
            if u not in index:
                index[u] = len(order)
                order.append(u)
    arr = [[index[v] for v in out[u] if v in index] for u in order]
    return order, arr


def transfer_counts(k, w, length):
    """Counts of closed walks through length L, with exact integers."""
    order, arr = transfer_graph(k, w)
    counts = [1] + [0]*(len(order)-1)
    series = [1]
    for _ in range(length):
        counts = [sum(counts[v] for v in row) for row in arr]
        series.append(counts[0])
    return len(order), series


def small_certificate():
    """Recover the Lean witness by exact iteration in reverse BFS order."""
    states, adj = transfer_graph(3, 7)
    assert len(states) == 375 and sum(map(len, adj)) == 641
    x = [1] + [0]*(len(states)-1)
    dist = [0] + [None]*(len(states)-1)
    for n in range(1, 140):
        x = [sum(x[j] for j in row) for row in adj]
        for i, count in enumerate(x):
            if count > 0 and dist[i] is None:
                dist[i] = n
    assert max(dist) == 9
    scale = 10**9
    top = max(x)
    weight = [scale*t//top for t in x]
    assert min(weight) > 0
    lines = []
    for i, ((a, b, mask), row) in enumerate(zip(states, adj)):
        assert i == 0 or any(dist[j] < dist[i] for j in row)
        assert 21105503*weight[i] <= 10**7*sum(weight[j] for j in row)
        used = [d for d in range(8) if mask & (1 << d)]
        edges = []
        for j in row:
            r = b - states[j][0]
            d = r + states[j][1]
            edges.append(f"⟨{d},{r},{j}⟩")
        lines.append(f"  ⟨⟨{a},{b},{used}⟩,{weight[i]},{dist[i]},[{','.join(edges)}]⟩")
    return ",\n".join(lines)


def test_certificate():
    from pathlib import Path
    source = (Path(__file__).parent / "ConvexGrowth" / "Small.lean").read_text(
        encoding="utf-8").splitlines()
    start = source.index("-- Begin generated rows") + 1
    end = source.index("-- End generated rows")
    assert "\n".join(source[start:end]) == small_certificate()
    print("Regenerated all 375 Lean witness rows, including 641 transitions.")


def test_transfer():
    for k in (3, 4, 5):
        _, series = transfer_counts(k, 6, 8)
        for n in range(4, 11):
            direct = sum(
                bend((0, 1) + p + (n-2, n-1)) <= k
                for p in permutations(range(2, n-2)))
            assert series[n-2] == direct
    for w in (3, 5, 7, 8):
        states, row = transfer_counts(3, w, 128)
        print(f"k=3, W={w}, {states} states, 128 steps: {row[-1]}")
        assert row[0] == 1
    assert row[-1] > 2**128


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are active.")
    test_moves()
    test_dense()
    test_strips()
    test_sparse_merges()
    test_stacks()
    test_transfer()
    test_certificate()
