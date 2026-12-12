"""Independent geometric tests. Python 3.10+ and the standard library only."""
import hashlib
from collections import Counter

# Values only, 0..181, comma-separated in decimal without spaces or a newline.
# Nathaniel Johnston's table at https://oeis.org/A188346/b188346.txt
JOHNSTON = "a32fb87fd037605af7bfb6bb4efed2e453acf589b2a5d2796a456b21ca6203da"


def insert(points, p, tangent):
    # None means occupied by at least two arcs, or blocked by a stick center.
    points[p] = None if p in points else tangent


def next_arcs(arcs):
    # A tuple is center x,y and the two signed radii at its endpoints.
    # Tangents are directed from the endpoint into the existing arc.
    points = {}
    for x, y, a, b in arcs:
        insert(points, (x + a, y), (0, b))
        insert(points, (x, y + b), (a, 0))
    more = set()
    for (x, y), tangent in points.items():
        if tangent is not None:
            a, b = tangent
            for sign in (-1, 1):
                if a:
                    more.add((x, y + sign, -a, -sign))
                else:
                    more.add((x + sign, y, -sign, -b))
    assert arcs.isdisjoint(more)
    return arcs | more


def next_sticks(sticks):
    # 0 is vertical, 1 is horizontal. Include all centers among blockers.
    if not sticks:
        return {(0, 0, 0)}
    points = {}
    for x, y, h in sticks:
        insert(points, (x, y), None)
        for sign in (-1, 1):
            insert(points, (x + sign*h, y + sign*(1-h)), h)
    return sticks | {(x, y, 1-h) for (x, y), h in points.items() if h is not None}


def cells(arcs):
    assert all(x % 2 == y % 2 == 0 for x, y, _, _ in arcs)
    out = {(x + min(a, 0), y + min(b, 0)) for x, y, a, b in arcs}
    assert len(out) == len(arcs)
    return out


def reconstruct(n, sticks):
    """Use only the ordinary pattern at n and the folding formula."""
    occupied = {(x, y) for x, y, _ in sticks}
    assert len(occupied) == len(sticks)
    assert all((x+y) % 2 == h for x, y, h in sticks)
    assert all(abs(x) <= n//2 and abs(y) <= n//2 for x, y in occupied)
    out = set()
    # Include the one-step neighborhood as well as both diagonal clocks.
    r = n//2 + 2
    for y in range(-r, r+1):
        for x in range(-r, y+1):
            if (x+y) % 2 == 0:
                west = (x-1, y) in occupied
                east = (x+1, y) in occupied if x < y else x == 0 or 2*abs(x+1)+2 <= n
                block = (west, east, west, east)
            else:
                south = (x, y-1) in occupied
                north = (x, y+1) in occupied
                block = (south, south, north, north)
            for k, on in enumerate(block):
                if on:
                    u, v = 2*(x-1) + k % 2, 2*y + k//2
                    out.add((u, v))
                    out.add((v, u))
        if (y+1, y+1) in occupied:
            out.update([(2*y+1, 2*y), (2*y, 2*y+1), (2*y+1, 2*y+1)])
    out.add((0, 0))
    return out


# Directions index positive quarter turns, starting with the lobes up.
ROT = [(1, 0), (0, 1), (-1, 0), (0, -1)]
PRESENT = [(1, 0), (-1, 1), (2, 1), (-1, 2), (0, 2), (1, 2), (2, 2)]


def hearts(q):
    result = set()
    for x, y in q:
        d = (0, 1, 3, 2)[x % 2 + 2*(y % 2)]
        a, b = ROT[d]
        if (x-b, y+a) in q or (x+a-b, y+a+b) in q:
            continue
        if all((x+i*a-j*b, y+i*b+j*a) in q for i, j in PRESENT):
            result.add((x, y))
    return result


def rooms(sticks):
    edges = {(x+i*h, y+i*(1-h), h) for x, y, h in sticks for i in (-1, 0)}
    result = set()
    for x, y, h in edges:
        if h:
            continue
        for a, b in ((1, 2), (2, 1)):
            if (x+a-1, y+b-1, 2-a) in edges:
                continue
            if (all((x+i, y, 1) in edges and (x+i, y+b, 1) in edges for i in range(a))
                    and all((x, y+j, 0) in edges and (x+a, y+j, 0) in edges for j in range(b))):
                result.add((x, y, a))
    return result


def forward(cell):
    a, b = cell
    u, v = a//2, b//2
    d = (0, 1, 3, 2)[a % 2 + 2*(b % 2)]
    assert u != v
    if u < v:
        x, y = u+1, v
    else:
        x, y, d = -v-1, -u, (1-d) % 4
    dx, dy = ROT[d]
    assert (x+y) % 2 == abs(dx)
    return x-int(d != 3), y-int(d != 0), 1+abs(dx)


def backward(room):
    u, v, width = room
    if width == 1:
        x, y, d = (u+1, v+1, 1) if (u+v) % 2 == 0 else (u, v+1, 3)
    else:
        x, y, d = (u+1, v, 0) if (u+v) % 2 == 0 else (u+1, v+1, 2)
    if x < y or (x == y and d == 1):
        i, j = x-1, y
    else:
        i, j, d = -y, -x-1, (1-d) % 4
    return 2*i+int(d in (1, 2)), 2*j+int(d in (2, 3))


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so that all assertions are checked.")
    arcs, sticks = {(0, 0, 1, 1)}, set()
    counts = [0, len(hearts(cells(arcs)))]
    totals = Counter()
    for n in range(180):
        arcs = next_arcs(arcs)
        if n:
            sticks = next_sticks(sticks)
        q = cells(arcs)
        assert q == reconstruct(n, sticks), n
        h, r = hearts(q), rooms(sticks)
        assert len(h) == len(r), n
        assert {forward(p) for p in h} == r, n
        assert all(backward(forward(p)) == p for p in h), n
        assert all(forward(backward(p)) == p for p in r), n
        counts.append(len(h))
        totals.update(arcs=len(q), sticks=len(sticks), pairs=len(h))
        if n in (0, 1, 2, 3, 4, 8, 16, 32, 64, 128, 179):
            print(f"n={n:3}   sticks={len(sticks):5}   arcs={len(q):6}   pairs={len(h):4}")
    digest = hashlib.sha256(",".join(map(str, counts)).encode("ascii")).hexdigest()
    assert digest == JOHNSTON, digest
    print("A188346 at 0..181 agrees with Johnston's table.")
    print("SHA-256 of value string:", digest)
    print("All 180 full patterns and both inverse maps verified.")
    print("Totals with multiplicity:", dict(totals))


if __name__ == "__main__":
    main()
