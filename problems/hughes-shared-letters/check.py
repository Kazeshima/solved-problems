"""Independent finite checks using only the Python standard library.

The symbolic patterns enumerate equality types of the concatenation u+v.
All masks are generated directly from subsets of output positions.
"""

from functools import lru_cache
from itertools import combinations
from operator import itemgetter
from typing import NamedTuple


def patterns(n, prefix=(), symbols=0):
    if len(prefix) == n:
        yield prefix
        return
    for z in range(symbols + 1):
        yield from patterns(n, prefix + (z,), max(symbols, z + 1))


def protected(u, v):
    """Check all aligned occurrences, including interior factors of longer matches."""
    for i, x in enumerate(u):
        for j, y in enumerate(v):
            if x != y:
                continue
            k = 1
            mixed = False
            while i+k < len(u) and j+k < len(v) and u[i+k] == v[j+k]:
                mixed |= x != u[i+k]
                k += 1
                if mixed:
                    z = u[i:i+k]
                    if len(set(z)) < k:
                        return False
                    for t, start in ((u, i), (v, j)):
                        if start and t[start-1] in z:
                            return False
                        if start+k < len(t) and t[start+k] in z:
                            return False
    return True


def diagonal_test(u, v):
    """Scan only maximal equal segments on each alignment diagonal."""
    for offset in range(1-len(v), len(u)):
        i, j = max(offset, 0), max(-offset, 0)
        while i < len(u) and j < len(v):
            if u[i] != v[j]:
                i += 1
                j += 1
                continue
            a, b = i, j
            symbols = set()
            while i < len(u) and j < len(v) and u[i] == v[j]:
                symbols.add(u[i])
                i += 1
                j += 1
            if len(symbols) > 1:
                if len(symbols) < i-a:
                    return False
                for t, lo, hi in ((u, a, i), (v, b, j)):
                    if lo and t[lo-1] in symbols:
                        return False
                    if hi < len(t) and t[hi] in symbols:
                        return False
    return True


def clean(u, v):
    left = set(zip(u, u[1:]))
    right = set(zip(v, v[1:]))
    return all(u.count(z) == v.count(z) == 1
               for x, y in left & right if x != y for z in (x, y))


class Row(NamedTuple):
    mask: str
    word: object
    cost: int
    left: tuple
    right: tuple
    down: tuple
    up: tuple
    blocks: tuple


@lru_cache(None)
def layout(m, n):
    length = m + n
    masks = []
    for pos in combinations(range(length), m):
        chosen = set(pos)
        masks.append(''.join('U' if i in chosen else 'V' for i in range(length)))
    assert sorted(masks) == masks
    index = {x: j for j, x in enumerate(masks)}
    rows = []
    for j, x in enumerate(masks):
        a = iter(range(m))
        b = iter(range(m, length))
        coords = tuple(next(a if c == 'U' else b) for c in x)
        word = itemgetter(*coords) if length else tuple
        cost = max(1, ('V'+x).count('VU'))
        left, right, down, up = [], [], [], []
        blocks = [set(), set()]
        cuts = [0] + [i for i in range(1, length) if x[i] != x[i-1]] + [length]
        for lo, cut, hi in zip(cuts, cuts[1:], cuts[2:]):
            def move(i, k):
                return index[x[:i] + x[cut:k] + x[i:cut] + x[k:]]
            side = int(x[cut] == 'V')  # zero moves U left
            (down, up)[side].append(move(cut-1, cut+1))
            for i in range(lo, cut):
                for k in range(cut+1, hi+1):
                    blocks[side].add(move(i, k))
            t = move(lo, hi)
            if ('V'+masks[t]).count('VU') == cost - 1:
                (left, right)[side].append(t)
        assert all(i < j for i in down) and all(j < i for i in up)
        rows.append(Row(x, word, cost, tuple(left), tuple(right), tuple(down),
                        tuple(up), tuple(map(tuple, blocks))))
    return rows


def degrees(u, v):
    rows = layout(len(u), len(v))
    words = [row.word(u + v) for row in rows]
    best = {}
    for w, row in zip(words, rows):
        if best.get(w, 10**9) > row.cost:
            best[w] = row.cost
    return rows, words, [best[w] for w in words]


def check(u, v):
    rows, words, d = degrees(u, v)
    jumps = 0
    nontrivial = 0
    for i, row in enumerate(rows):
        if row.cost == d[i] > 1:
            nontrivial += 1
            for targets in (row.left, row.right):
                assert any(d[t] == d[i]-1 for t in targets), (u, v, row, words[i], d[i])
        for side, neighbors in enumerate((row.down, row.up)):
            for j in neighbors:
                if d[j] < d[i]-1:
                    jumps += 1
                    assert d[j] == d[i]-2, (u, v, row, rows[j])
                    assert any(d[t] == d[i]-1 for t in row.blocks[side]), (u, v, row, rows[j])
    # Compute each principal ideal and filter by independent union of degree sets.
    for direction in (1, -1):
        sets = [0]*len(rows)
        for i in range(len(rows))[::direction]:
            s = 1 << (d[i]-1)
            for j in (rows[i].down if direction == 1 else rows[i].up):
                s |= sets[j]
            assert s & (s+1) == 0, (u, v, rows[i], s)
            sets[i] = s
    return len(rows), nontrivial, jumps


def examples():
    u, v = 'ABC', 'BCF'
    rows, words, d = degrees(u, v)
    lookup = {row.mask: j for j, row in enumerate(rows)}
    for mask, w, level in (('UVVUVU', 'ABCBFC', 3), ('UVVUUV', 'ABCBCF', 1),
                           ('UUVVVU', 'ABBCFC', 2)):
        i = lookup[mask]
        assert ''.join(words[i]) == w and d[i] == level
    i = lookup['UVVUVU']
    assert lookup['UVVUUV'] in rows[i].down and lookup['UUVVVU'] in rows[i].left
    for u, v in [('ABCX'*2, 'ABCY'*2), ('ABX'*3, 'ABY'*2), ('ZABCDPAB', 'TABCDXA')]:
        assert protected(u, v) and diagonal_test(u, v)
        assert not clean(u, v)
        counts = check(u, v)
        print(f'{u} {v} masks={counts[0]} nontrivial={counts[1]} jumps={counts[2]}')


def run(limit=8):
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    print('size protected pairs  beyond-clean pairs  masks  minimum-cost-above-one  jumps')
    for size in range(limit+1):
        count = extra = masks = nontrivial = jumps = 0
        for w in patterns(size):
            for m in range(size+1):
                u, v = w[:m], w[m:]
                local = protected(u, v)
                assert diagonal_test(u, v) == local, (u, v)
                assert local or not clean(u, v), (u, v)
                if size < 6:
                    rows, _, d = degrees(u, v)
                    assert all(abs(d[i]-d[j]) <= 1 for i, row in enumerate(rows)
                               for j in row.down), (u, v)
                if local:
                    count += 1
                    extra += not clean(u, v)
                    a, b, c = check(u, v)
                    masks += a
                    nontrivial += b
                    jumps += c
        print(size, count, extra, masks, nontrivial, jumps, flush=True)
    examples()


if __name__ == '__main__':
    run()
