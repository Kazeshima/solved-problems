"""Direct endpoint growth and all-face checks. Python 3, no dependencies."""

from collections import Counter
import hashlib

# SHA-256 of comma-separated decimal values, without spaces or a final newline.
# https://oeis.org/A160124 terms 0..56
TOTAL = "8e232c6dc78763cfd2da1bb1e302d60da4104e227c61535e98771c1fe2f47f1f"
# https://oeis.org/A211016 flattened rows 1..8 (terms 1..36)
AREAS = "a3986ff5415433e8a29921178c8790cbee1d2db0b7e3f3c3735a477d7f79bf70"


def digest(values):
    return hashlib.sha256(",".join(map(str, values)).encode("ascii")).hexdigest()


def geometry(v, h):
    """Scan all lower left corners. No guesses for the two lengths."""
    faces = set()
    for x, y in v & h:
        r = x + 1
        while (r, y) not in v and (r, y) in h:
            r += 1
        if (r, y) not in v:
            continue
        t = y + 1
        while (x, t) not in h and (x, t) in v:
            t += 1
        if (x, t) not in h:
            continue
        if any((u, t) not in h for u in range(x, r)):
            continue
        if any((r, z) not in v for z in range(y, t)):
            continue
        if any((u, z) in v for u in range(x+1, r) for z in range(y, t)):
            continue
        if any((u, z) in h for u in range(x, r) for z in range(y+1, t)):
            continue
        faces.add((x, r, y, t))
    return faces


def expected(n):
    p, result = 1, set()
    while 4*p-1 <= n:
        for w, h, start in ((p, 2, 4*p-1), (2, p, 4*p),
                            (1, p, 8*p-2), (p, 1, 8*p-1)):
            if start <= n:
                result.add((w, h))
        p *= 2
    return result


def chart(root, k, d, box):
    def point(x, y):
        if root:
            return (-x if d >= 2 else x, -y if d % 2 else y)
        return ((x, y), (x+k, y+k), (k-x, y+k), (k-1+y, k-x))[d]

    l, r, b, t = box
    x, y = point(l, b)
    u, z = point(r, t)
    return min(x, u), max(x, u), min(y, z), max(y, z)


def labels(root, rank):
    """Output path, four-arm label, exponent, box and predicted debut."""
    if not rank:
        return
    k = 2 ** rank
    for i in range(rank):
        p = 2 ** i
        if root:
            arms = [(p-1, 2*p-1, -1, 1), (-1, 1, p, 2*p),
                    (1-2*p, 1-p, -1, 1), (-1, 1, -2*p, -p)]
            starts = (4*p-1, 4*p, 4*p-1, 4*p)
        else:
            arms = [(k+p-1, k+2*p-1, k-1, k+1), (k-1, k+1, k+p, k+2*p),
                    (k+1-2*p, k+1-p, k, k+1), (k-1, k, k+1-2*p, k+1-p)]
            starts = tuple(2*k+4*p-delay for delay in (1, 0, 1, 2))
        for d in range(4):
            yield (), d, i, arms[d], starts[d]
    for path, d, i, box, start in labels(False, rank-1):
        for e in range(4):
            lag = 0 if root else (0, 2*k, 2*k, 2*k-1)[e]
            yield (e,) + path, d, i, chart(root, k, e, box), start+lag


def checkpoint(r, seen):
    k = 2 ** r
    tiles, groups, cells = {}, Counter(), set()
    for path, d, i, a, birth in labels(True, r):
        assert len(path) + i < r and a not in tiles
        tiles[a] = birth
        groups[path] += 1
        l, u, b, t = a
        assert 1-k <= l < u <= k-1 and -k <= b < t <= k
        for x in range(l, u):
            for y in range(b, t):
                assert (x, y) not in cells
                cells.add((x, y))
    assert len(cells) == 2*k*(2*k-2)
    assert Counter(groups.values()) == {4*(r-d): 4**d for d in range(r)}
    assert len(groups) == (4**r-1)//3
    assert tiles == seen
    areas = Counter((u-l)*(t-b) for l, u, b, t in tiles)
    return [areas[2**q] for q in range(r+1)]


def split(k, times):
    missing = 100*k
    checks = 0
    for x in range(1, 2*k+2):
        for y in range(1, 2*k+2):
            target = times.get((x, y), missing)
            if y > k:
                source = times.get((x-k, y-k), missing)
            elif x < k:
                source = target-2*k if target <= 2*k else missing
            elif y == k:
                source = times.get((x-k, 0), missing)
            else:
                source = times.get((k-y, x-k+1), missing)-1
            for j in range(2*k+2):
                assert (target <= 2*k+j) == (source <= j), (k, j, x, y)
                checks += 1
    return checks


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so that all assertions are checked.")
    v, h, used, times, seen = set(), set(), set(), {}, {}
    total, areas = [0], []
    frontier = {(0, 0): 0}  # 0 vertical, 1 horizontal
    for n in range(1, 258):
        pending = {}
        for (x, y), d in frontier.items():
            assert (x, y) not in times and (x+y) % 2 == d
            times[x, y] = n
            used.add((x, y))
            for s in (-1, 1):
                q = x+s*d, y+s*(1-d)
                if q in used:
                    pending.pop(q, None)
                else:
                    pending[q] = 1-d
                used.add(q)
                edge = (x, y) if s == 1 else q
                lane = h if d else v
                assert edge not in lane
                lane.add(edge)
        frontier = pending
        assert len(h) + len(v) == 2*len(times)
        if n == 257:  # last extra step in the split lemma
            break
        faces = geometry(v, h)
        assert len(faces) == len(h) + len(v) - len(used) + 1
        assert {(r-l, t-b) for l, r, b, t in faces} == expected(n)
        assert seen.keys() <= faces
        for a in faces:
            seen.setdefault(a, n)
        total.append(len(faces))
        if n >= 2 and n & (n-1) == 0:
            areas.extend(checkpoint(n.bit_length()-2, seen))
            print(f"n={n:3}   sticks={len(times):5}   faces={len(seen):5}")
    assert digest(total[:57]) == TOTAL
    assert digest(areas) == AREAS
    print("A160124 at 0..56 and A211016 rows 1..8 agree.")
    print("Face persistence, Euler and ordered dimensions at stages 1..256.")
    print("Rectangles checked with multiplicity:", sum(total))
    print("Exact locations, births, groups and tilings at 8 checkpoints.")
    print("Split comparisons through stage 257:", sum(split(2**i, times) for i in range(7)))


if __name__ == "__main__":
    main()
