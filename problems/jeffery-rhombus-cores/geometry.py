"""Independent exact-coordinate check of A233333(4,1). Python 3.10+.

A vector (a,b,c,d) represents a + b*z + c*z**2 + d*z**3, z = exp(pi*i/4).
The polynomial X**4+1 is the minimal polynomial, so comparisons are exact.
The quotient here acts on geometric sets of rhombi, each given by its corners.
"""

from collections import Counter
from functools import cache
from itertools import combinations, permutations, product


def unit(i):
    return tuple((-1)**((i % 8)//4) if j == i % 4 else 0 for j in range(4))


def add(x, y):
    return tuple(a+b for a, b in zip(x, y))


def tile(x, i, j):
    a, b = unit(i), unit(j)
    return frozenset((x, add(x, a), add(x, b), add(add(x, a), b)))


origin = (0, 0, 0, 0)
opposite = add(unit(0), unit(3))
vertices = (origin, unit(0), opposite, unit(3))
edge_dirs = (0, 3, 4, 7)
center = frozenset(vertices)


def fans(v, first, last):
    """All fans at v from first to last in lifted eighth-turn directions."""
    if first == last:
        yield ()
    for nxt in range(first+1, min(last, first+3)+1):
        for rest in fans(v, nxt, last):
            yield (tile(v, first, nxt),) + rest


def configurations():
    choices = [range(i-3, i) for i in edge_dirs]
    for directions in product(*choices):
        sides = tuple(map(tile, vertices, edge_dirs, directions))
        starts = (directions[3]-8,) + directions[:3]
        for sectors in product(*map(fans, vertices, starts, directions)):
            pieces = (center,) + sides + sum(sectors, ())
            patch = frozenset(pieces)
            assert len(patch) == len(pieces)
            yield patch


def sign(a, b):
    """Sign of a + b*sqrt(2), by integer arithmetic."""
    if a*b >= 0:
        return (a+b > 0) - (a+b < 0)
    return (1 if a > 0 else -1) * (1 if a*a > 2*b*b else -1)


def diff(x, y):
    return tuple(a-b for a, b in zip(x, y))


def components(v):
    # Twice the Cartesian coordinates, each in Z[sqrt(2)].
    a, b, c, d = v
    return (2*a, b-d), (2*c, b+d)


def compare(x, y):
    u, v = components(diff(x, y))
    return sign(*u) or sign(*v)


def side(x, y, z):
    # Sign of the determinant of y-x and z-x.
    (a, b), (c, d) = components(diff(y, x))
    (e, f), (g, h) = components(diff(z, x))
    return sign(a*g+2*b*h-c*e-2*d*f, a*h+b*g-c*f-d*e)


@cache
def edges(piece):
    # Strictly convex quadrilateral, with the interior to the left.
    oriented = tuple((x, y) for x, y in permutations(piece, 2)
                     if all(side(x, y, z) > 0 for z in piece if z != x and z != y))
    assert len(oriented) == 4
    assert all(diff(y, x) in {unit(i) for i in range(8)} for x, y in oriented)
    return oriented


@cache
def compatible(a, b):
    # A supporting line separates interiors. No vertex may be strictly
    # inside another edge, so any shared segment is a whole edge.
    separated = False
    for first, second in ((a, b), (b, a)):
        for x, y in edges(first):
            signs = {z: side(x, y, z) for z in second}
            if max(signs.values()) <= 0:
                separated = True
            for z, s in signs.items():
                if s == 0 and compare(x, z)*compare(y, z) < 0:
                    return False
    return separated


def check_patch(patch):
    assert all(piece & center for piece in patch)
    assert all(compatible(a, b) for a, b in combinations(patch, 2))
    multiplicities = Counter(frozenset((x, y)) for piece in patch
                             for x, y in edges(piece))
    assert all(m == 2 if edge & center else m in (1, 2)
               for edge, m in multiplicities.items())


def reflect(x):
    # Reflection across the line from 0 to 1+z**3 sends z**i to z**(3-i).
    return x[::-1]


def half_turn(x):
    return tuple(a-b for a, b in zip(opposite, x))


def act(f, patch):
    return frozenset(frozenset(map(f, piece)) for piece in patch)


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so that the checks are active.")
    raw = list(configurations())
    patches = set(raw)
    assert len(raw) == len(patches) == 1452
    orbits, fixed = set(), Counter()
    for patch in patches:
        check_patch(patch)
        r = act(reflect, patch)
        h = act(half_turn, patch)
        t = act(half_turn, r)
        for label, image in zip(("identity", "half", "short", "long"), (patch, h, r, t)):
            if patch == image:
                fixed[label] += 1
        orbit = frozenset((patch, h, r, t))
        assert orbit <= patches
        orbits.add(orbit)
    assert fixed == {"identity": 1452, "half": 38, "short": 16, "long": 34}
    assert len(orbits) == 385
    print(f"Checked {len(patches)} patches for disjoint interiors and complete central stars")
    print("Fixed coordinates", {k: fixed[k] for k in ("identity", "half", "short", "long")})
    print("Orbits by size", dict(sorted(Counter(map(len, orbits)).items())))
    print("Number of geometric orbits", len(orbits))


if __name__ == "__main__":
    main()
