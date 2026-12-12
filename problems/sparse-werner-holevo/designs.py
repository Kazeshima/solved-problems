"""Almost-resolvable systems of four-cycles, built one class at a time.

The transposition from classes to sparse unitaries is in sparse.py. Vertex n-1
is the distinguished point. The short class is always last. All indices
start at zero. Python 3.10+ and the standard library suffice.
"""

from __future__ import annotations

from functools import lru_cache
from itertools import product
from typing import Iterator

Bit = (0, 1)
Row = tuple[int, ...]

# Each four consecutive values describe a cycle in cyclic order.
# 17 and 25 were found by finite search here. For 41 and 57 we use the
# numerical starters of Billington, Hoffman, Lindner and Meszka (2011),
# Appendix A, with point i_j represented by (j-1)*t + i for n=8*t+1.
# https://ajc.maths.uq.edu.au/pdf/50/ajc_v50_p073.pdf#page=11
_STARTERS = {
    17: (
        (4, 12, 16, 15, 5, 3, 8, 10, 13, 11, 1, 14, 7, 2, 6, 9),
        (4, 3, 12, 10, 5, 8, 13, 9, 7, 15, 11, 14, 16, 2, 0, 6),
        (12, 6, 1, 5, 4, 9, 10, 16, 15, 0, 14, 8, 11, 3, 13, 7),
        (12, 13, 4, 14, 6, 15, 10, 11, 2, 8, 1, 9, 5, 16, 0, 7),
        (9, 11, 5, 15, 8, 7, 1, 16, 10, 6, 14, 3, 13, 0, 12, 2),
        (15, 13, 6, 3, 12, 1, 10, 7, 2, 14, 16, 11, 0, 4, 8, 9),
        (4, 1, 15, 2, 11, 12, 8, 0, 16, 7, 3, 9, 14, 5, 13, 10),
        (2, 10, 0, 5, 16, 13, 1, 3, 6, 4, 11, 8, 12, 15, 14, 9),
    ),
    25: (
        (18, 10, 15, 11, 8, 1, 17, 23, 12, 7, 3, 9, 19, 22, 21, 2, 14, 13, 6, 4, 24, 5, 16, 20),
        (19, 21, 8, 20, 15, 5, 0, 14, 16, 10, 2, 17, 24, 6, 12, 23, 4, 9, 11, 22, 13, 18, 7, 1),
        (0, 18, 14, 10, 16, 2, 3, 4, 17, 8, 9, 7, 21, 12, 24, 11, 15, 20, 1, 22, 23, 13, 5, 19),
        (12, 10, 3, 18, 23, 11, 20, 4, 13, 15, 24, 0, 16, 19, 6, 8, 5, 14, 17, 22, 2, 7, 21, 1),
    ),
    41: (
        (1, 2, 39, 3, 4, 5, 38, 6, 7, 8, 34, 9, 10, 11, 37, 12, 13, 15, 36, 16, 14, 18, 40, 20, 17, 19, 33, 21, 22, 23, 32, 24, 25, 26, 31, 27, 28, 30, 29, 35),
        (0, 8, 39, 9, 1, 10, 38, 11, 2, 13, 34, 14, 3, 15, 33, 16, 4, 12, 36, 18, 6, 17, 29, 19, 7, 20, 37, 21, 22, 27, 40, 32, 23, 25, 35, 26, 24, 28, 31, 30),
        (0, 16, 38, 20, 1, 22, 37, 23, 2, 21, 19, 25, 3, 27, 14, 28, 4, 26, 39, 30, 5, 11, 34, 12, 6, 33, 36, 35, 7, 29, 15, 31, 8, 17, 18, 24, 9, 32, 13, 40),
        (0, 30, 35, 38, 1, 33, 39, 40, 2, 31, 3, 37, 4, 22, 5, 25, 6, 16, 21, 18, 7, 10, 20, 26, 8, 23, 14, 29, 9, 13, 19, 27, 11, 24, 12, 28, 17, 32, 34, 36),
    ),
    57: (
        (1, 2, 55, 3, 4, 7, 54, 8, 5, 10, 53, 11, 6, 14, 52, 15, 9, 12, 56, 17, 13, 16, 51, 18, 19, 20, 49, 21, 22, 23, 50, 24, 25, 28, 48, 29, 26, 31, 47, 32, 27, 34, 45, 35, 30, 33, 43, 36, 37, 41, 42, 46, 38, 39, 44, 40),
        (0, 3, 53, 8, 1, 10, 48, 14, 2, 16, 47, 19, 4, 15, 45, 21, 5, 17, 46, 23, 6, 22, 54, 25, 9, 11, 52, 18, 12, 13, 43, 24, 20, 26, 56, 28, 27, 29, 55, 36, 30, 39, 50, 40, 31, 32, 37, 33, 34, 35, 49, 41, 38, 44, 42, 51),
        (0, 22, 47, 27, 1, 28, 53, 29, 2, 31, 54, 32, 3, 34, 20, 35, 4, 30, 19, 37, 5, 36, 26, 39, 6, 41, 56, 42, 7, 18, 43, 21, 8, 23, 13, 24, 9, 15, 17, 38, 10, 33, 16, 40, 11, 44, 55, 45, 12, 25, 49, 48, 46, 51, 50, 52),
        (0, 32, 16, 36, 1, 42, 4, 55, 2, 50, 53, 56, 3, 43, 6, 45, 5, 35, 24, 54, 7, 33, 25, 46, 8, 39, 20, 52, 9, 30, 51, 44, 10, 37, 12, 38, 11, 28, 13, 31, 14, 34, 48, 47, 15, 18, 23, 26, 17, 29, 49, 40, 19, 22, 41, 27),
    ),
}

# Triangles partitioning the complete multipartite graph on m parts of size
# 4 and one part of size 6 (m=3,4) or 10 (m=5). Generated independently.
_TRIPLES = {
    3: (
        (0, 4, 8), (1, 5, 9), (2, 6, 10), (3, 7, 11), (3, 8, 12), (2, 7, 12),
        (6, 11, 12), (4, 9, 12), (1, 10, 12), (0, 5, 12), (2, 9, 13), (5, 10, 13),
        (3, 4, 13), (1, 11, 13), (7, 8, 13), (0, 6, 13), (4, 10, 14), (0, 7, 14),
        (5, 11, 14), (3, 9, 14), (1, 6, 14), (2, 8, 14), (2, 5, 15), (3, 6, 15),
        (7, 10, 15), (4, 11, 15), (1, 8, 15), (0, 9, 15), (7, 9, 16), (0, 10, 16),
        (6, 8, 16), (2, 11, 16), (3, 5, 16), (1, 4, 16), (2, 4, 17), (1, 7, 17),
        (5, 8, 17), (6, 9, 17), (3, 10, 17), (0, 11, 17),
    ),
    4: (
        (0, 4, 8), (1, 5, 9), (2, 6, 10), (3, 7, 11), (0, 5, 12), (1, 6, 13),
        (2, 7, 14), (3, 4, 15), (0, 9, 13), (1, 10, 14), (2, 11, 15), (3, 8, 12),
        (4, 9, 12), (5, 10, 13), (6, 11, 14), (7, 8, 15), (8, 13, 16), (7, 9, 16),
        (2, 12, 16), (1, 15, 16), (5, 14, 16), (4, 11, 16), (3, 10, 16), (0, 6, 16),
        (6, 12, 17), (4, 10, 17), (0, 7, 17), (3, 14, 17), (5, 11, 17), (1, 8, 17),
        (2, 13, 17), (9, 15, 17), (3, 13, 18), (2, 4, 18), (5, 15, 18), (7, 12, 18),
        (0, 10, 18), (9, 14, 18), (1, 11, 18), (6, 8, 18), (1, 12, 19), (8, 14, 19),
        (3, 9, 19), (6, 15, 19), (4, 13, 19), (7, 10, 19), (2, 5, 19), (0, 11, 19),
        (10, 15, 20), (11, 12, 20), (1, 4, 20), (0, 14, 20), (6, 9, 20), (7, 13, 20),
        (3, 5, 20), (2, 8, 20), (2, 9, 21), (1, 7, 21), (5, 8, 21), (0, 15, 21),
        (3, 6, 21), (4, 14, 21), (11, 13, 21), (10, 12, 21),
    ),
    5: (
        (0, 4, 9), (1, 5, 10), (2, 6, 11), (3, 7, 8), (4, 8, 13), (5, 9, 14),
        (6, 10, 15), (7, 11, 12), (8, 12, 17), (9, 13, 18), (10, 14, 19), (11, 15, 16),
        (12, 16, 1), (13, 17, 2), (14, 18, 3), (15, 19, 0), (16, 0, 5), (17, 1, 6),
        (18, 2, 7), (19, 3, 4), (2, 14, 20), (11, 19, 20), (10, 17, 20), (4, 12, 20),
        (1, 8, 20), (3, 16, 20), (5, 13, 20), (7, 9, 20), (0, 6, 20), (15, 18, 20),
        (0, 7, 21), (14, 17, 21), (2, 10, 21), (8, 16, 21), (4, 15, 21), (1, 13, 21),
        (5, 19, 21), (11, 18, 21), (6, 9, 21), (3, 12, 21), (6, 18, 22), (2, 4, 22),
        (9, 19, 22), (7, 10, 22), (15, 17, 22), (13, 16, 22), (1, 14, 22), (0, 8, 22),
        (5, 12, 22), (3, 11, 22), (1, 18, 23), (7, 17, 23), (0, 10, 23), (14, 16, 23),
        (9, 15, 23), (8, 19, 23), (6, 13, 23), (2, 12, 23), (4, 11, 23), (3, 5, 23),
        (8, 15, 24), (6, 14, 24), (2, 16, 24), (7, 19, 24), (0, 11, 24), (3, 13, 24),
        (4, 17, 24), (10, 12, 24), (1, 9, 24), (5, 18, 24), (9, 16, 25), (1, 15, 25),
        (11, 13, 25), (6, 8, 25), (5, 17, 25), (3, 10, 25), (2, 19, 25), (0, 12, 25),
        (4, 18, 25), (7, 14, 25), (8, 14, 26), (4, 16, 26), (0, 13, 26), (9, 12, 26),
        (1, 7, 26), (6, 19, 26), (2, 5, 26), (3, 15, 26), (10, 18, 26), (11, 17, 26),
        (6, 12, 27), (5, 11, 27), (3, 17, 27), (1, 4, 27), (13, 19, 27), (2, 9, 27),
        (10, 16, 27), (7, 15, 27), (8, 18, 27), (0, 14, 27), (5, 15, 28), (4, 10, 28),
        (11, 14, 28), (7, 13, 28), (3, 9, 28), (6, 16, 28), (0, 17, 28), (12, 18, 28),
        (1, 19, 28), (2, 8, 28), (5, 8, 29), (1, 11, 29), (7, 16, 29), (12, 19, 29),
        (10, 13, 29), (3, 6, 29), (4, 14, 29), (0, 18, 29), (2, 15, 29), (9, 17, 29),
    ),
}


def _double(seed: tuple[Row, ...]) -> tuple[Row, ...]:
    """Two copies on 16+16 points, sharing a pole as in the order-33 method.

    In our 17-point design the first eight classes miss 0, ..., 7 in order.
    Use an idempotent Latin square of order 8 to reattach the displaced edges.
    """
    pairs = []
    rows = []
    for i, row in enumerate(seed[:-1]):
        p = row.index(16)
        pairs.append((row[p ^ 1], row[p ^ 3]))
        rows.append(tuple(16+i if x == 16 else x for x in row) + tuple(16+x for x in row))

    for j in range(8):
        out = []
        for i, (x, y) in enumerate(pairs):
            k = i ^ j
            # Multiply by X modulo X^3+X+1 in the binary field of order 8.
            latin = i ^ (2*k) ^ ((k >> 2)*11)
            out.extend((x, 24+k, y, 16+latin if k else 32))
        rows.append(tuple(out))
    rows.append(seed[-1] + tuple(16+x for x in seed[-1]))
    return tuple(rows)


@lru_cache(maxsize=5)
def seed(n: int) -> tuple[Row, ...]:
    """The five fixed designs from which the construction starts."""
    if n == 33:
        return _double(seed(17))
    if n == 17:
        return _STARTERS[n] + (tuple(range(8)),)
    t = n // 8
    rows = []
    for base in _STARTERS[n]:
        for shift in range(t):
            rows.append(tuple(x if x == n-1 else t*(x//t)+(x+shift) % t for x in base))
    rows.append(tuple(t*a+j for j in range(t) for a in range(4)))
    return tuple(rows)


def parameters(n: int) -> tuple[int, int, bool]:
    """Return m, d and the choice of finite or cyclic frame."""
    if n in (73, 89, 121):
        m, d = {73: (3, 3), 89: (4, 3), 121: (5, 5)}[n]
        return m, d, True
    d = {1: 2, 9: 3, 17: 0, 25: 5}[n % 32]
    return (n-1-8*d)//16, d, False


def matching(m: int, d: int, finite: bool, q: int) -> Iterator[tuple[int, int]]:
    """One matching of the frame. It misses precisely the group of q."""
    if finite:
        for tri in _TRIPLES[m]:
            if q in tri:
                x, y = (v for v in tri if v != q)
                yield x, y
        return

    if q < 4*m:
        i, bits = divmod(q, 4)
        s, t = divmod(bits, 2)
        for e, a, b in product(range(1, (m+1)//2), Bit, Bit):
            x = 4*((i-e) % m) + 2*a + (b ^ s)
            y = 4*((i+e) % m) + 2*b + (a ^ t)
            j = 2*(e-1) + a
            if j < d and a != b:
                yield x, 4*m + 2*j + (s ^ t)
                yield y, 4*m + 2*j + (s ^ t ^ 1)
            else:
                yield x, y
        return

    j, z = divmod(q-4*m, 2)
    e, a = j//2+1, j % 2
    for i, b in product(range(m), Bit):
        yield (4*i + 2*a + b, 4*((i+2*e) % m) + 2*(1-a) + (b ^ z))


def square_class(n: int, slot: int) -> Row:
    """Return the squares of one class as consecutive quadruples in cyclic order.

    n is at least 17 and congruent to 1 modulo 8, 0 <= slot <= (n-1)/2.
    Vertices missing from the result carry singleton diagonal entries.
    """
    if type(n) is not int or n < 17 or n % 8 != 1:
        raise ValueError("the square construction needs n = 8t+1 with t >= 2")
    if type(slot) is not int or not 0 <= slot <= n//2:
        raise ValueError("invalid class index")
    if n in (17, 25, 33, 41, 57):
        return seed(n)[slot]
    m, d, finite = parameters(n)
    out = []
    if slot == n//2:
        for g in range(m + int(d > 0)):
            local = 17 if g < m else 8*d+1
            out.extend(16*g + x for x in seed(local)[-1])
        return tuple(out)
    q, layer = divmod(slot, 2)
    g = min(q//4, m)
    local = 17 if g < m else 8*d+1
    for x in seed(local)[slot - 8*g]:
        out.append(n-1 if x == local-1 else 16*g+x)
    for x, y in matching(m, d, finite, q):
        for b in Bit:
            a = 4*x + 2*b
            c = 4*y + 2*(b ^ layer)
            out.extend((a, c, a+1, c+1))
    return tuple(out)
