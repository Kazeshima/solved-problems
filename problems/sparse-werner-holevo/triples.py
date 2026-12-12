"""Partition K_(12m+3) into triangles and square classes.

The two finite designs below were found by permutation search. Each block
of four entries is a cycle in cyclic order. Python 3.10+ suffices.
"""

from __future__ import annotations

from itertools import product
from typing import Iterator, NamedTuple

# The first six rows omit local triples 0, 0, 1, 1, 2, 3 respectively.
# The last two omit the common triple, vertices 12, 13, 14.
_SMALL = (
    (13, 3, 14, 11, 7, 9, 8, 4, 10, 6, 12, 5),
    (5, 14, 6, 11, 13, 7, 10, 4, 9, 3, 8, 12),
    (6, 8, 0, 7, 2, 11, 10, 12, 14, 9, 13, 1),
    (11, 8, 1, 12, 0, 13, 6, 9, 14, 10, 2, 7),
    (0, 14, 4, 12, 3, 2, 9, 11, 5, 1, 10, 13),
    (0, 5, 6, 4, 14, 2, 13, 8, 3, 12, 7, 1),
    (11, 7, 3, 0, 5, 9, 10, 8, 2, 6, 1, 4),
    (3, 10, 0, 6, 1, 11, 4, 9, 5, 2, 8, 7),
)

# Three starters, rotated simultaneously on triples 0..3 and 4..7.
_LARGE = (
    (25, 16, 26, 10, 12, 13, 7, 17, 3, 11, 19, 21, 23, 24, 9, 4, 18, 5, 14, 8, 6, 15, 22, 20),
    (19, 3, 22, 23, 8, 4, 17, 9, 7, 12, 10, 18, 20, 13, 21, 5, 11, 24, 16, 6, 26, 14, 25, 15),
    (6, 26, 2, 25, 0, 23, 15, 17, 5, 19, 8, 10, 3, 16, 11, 18, 24, 4, 20, 21, 22, 7, 9, 1),
)


class Row(NamedTuple):
    squares: tuple[int, ...]
    triple: tuple[int, int, int]
    layer: int | None  # None marks a single class with three diagonal holes.


def _row(squares, group: int, layer: int | None) -> Row:
    a = 3*group
    return Row(tuple(squares), (a, a+1, a+2), layer)


def _special(q: int) -> Row:
    if q < 12:
        shift = q//2 if q < 8 else q-8
        base = _LARGE[q % 2 if q < 8 else 2]
        row = (x if x >= 24 else 12*(x//12) + (x+3*shift) % 12 for x in base)
        return _row(row, q//2 if q < 8 else q-4, q % 2 if q < 8 else None)
    row = []
    for r, i in product(range(3), range(2)):
        if q == 12:
            x = 3*i + r
            row.extend((x, x+6, x+18, x+12))
        else:
            x = 12*i + r
            row.extend((x, x+3, x+6, x+9))
    return _row(row, 8, q-12)


def pairs(m: int, g: int, t: int) -> Iterator[tuple[int, int]]:
    """One of two matchings omitting the points 2g, 2g+1."""
    if m % 2:
        for d, x in product(range(1, (m+1)//2), range(2)):
            yield 2*((g-d) % m) + x, 2*((g+d) % m) + (x ^ t)
        return
    s = m-1
    if g == s:
        for i in range(s):
            yield 2*i+t, 2*((i+1) % s)+1-t
        return
    i = (g-m//2) % s
    j = (i+1) % s
    yield 2*i+t, 2*j+t
    yield 2*i+1-t, 2*s+1-t
    yield 2*j+1-t, 2*s+t
    for d, x in product(range(1, (s-1)//2), range(2)):
        yield 2*((i-d) % s)+x, 2*((i+d+1) % s)+(x ^ t)


def triple_class(n: int, q: int) -> Row:
    """One square class, its unused triple, and its layer.

    For a double class both layers use the same triple. Their squares
    are edge disjoint. A single class uses a loop on each unused vertex.
    """
    if type(n) is not int or n < 15 or n % 12 != 3:
        raise ValueError("the triple construction needs n = 12m+3 with m >= 1")
    if type(q) is not int or not 0 <= q <= n//2:
        raise ValueError("invalid class index")
    m = n//12
    if m == 2:
        return _special(q)
    g, w = divmod(q, 6)
    if g == m:
        row = (12*i+x for i in range(m) for x in _SMALL[6+w])
        return _row(row, 4*m, w)
    row = [12*g+x if x < 12 else 12*m+x-12 for x in _SMALL[w]]
    t, ell = divmod(w, 3)
    for x, y in pairs(m, g, t):
        for z in range(3):
            a = 6*x+2*z
            b = 6*y+2*((ell-z) % 3)
            row.extend((a, b, a+1, b+1))
    return _row(row, 4*g + (w//2 if w < 4 else w-2), w % 2 if w < 4 else None)
