"""Sample a term of a sparse minimum-length symmetric Werner–Holevo mixture.

Python 3.10+ and the standard library suffice. Use entries(n, term) for
complex numbers and exact_entries(n, term) for symbolic expressions.
The order, row, column and term conventions are documented in README.md.
"""

from __future__ import annotations

import argparse
import cmath
from fractions import Fraction
from itertools import product
from math import sqrt, tau
from typing import Iterator, NamedTuple

from designs import square_class
from triples import triple_class, Row

Position = tuple[int, int]
Bit = (0, 1)


class Entry(NamedTuple):
    """The number (x sqrt(d) + i y sqrt(e)) exp(2 pi i turns) / 8."""
    x: int
    d: int
    y: int
    e: int
    turns: Fraction

    def evaluate(self) -> complex:
        c = self.x * sqrt(self.d) + 1j * self.y * sqrt(self.e)
        return c * cmath.exp(1j * tau * float(self.turns)) / 8


class _Amplitude(NamedTuple):
    """Same coefficient as Entry, without the final Fourier phase."""
    x: int
    d: int = 1
    y: int = 0
    e: int = 1

    def rotate(self, p: int) -> _Amplitude:
        """Multiply by i^p."""
        x, d, y, e = self
        if p % 2:
            x, d, y, e = -y, e, x, d
        if p % 4 >= 2:
            x, y = -x, -y
        return _Amplitude(x, d, y, e)


_ONE = _Amplitude(8)
_HALF = _Amplitude(4)
_ROOT = _Amplitude(4, 2)
_SQRT3 = _Amplitude(0, 1, 4, 3)


class _Slot(NamedTuple):
    """One unordered position in one layer, before Fourier evaluation."""
    row: int
    col: int
    freq: int
    amp: _Amplitude


def size(n: int) -> int:
    """Number of equally weighted terms in any order."""
    if type(n) is not int or n < 1:
        raise ValueError("the dimension must be a positive integer")
    return n * (n + 1) // 2


def method(n: int, *, three: bool = False) -> str:
    """Identify the construction used. Two-sparse families take priority."""
    size(n)
    if n == 1:
        return "singleton"
    if n == 3:
        return "qutrit"
    if n % 12 == 3 and (not three or n == 15):
        return "triples"
    if n % 8 == 1 and n >= 17 and not three:
        return "squares"
    if n % 4 == 1 and n != 9:
        return "groups"
    if n % 4 == 3 and n >= 23:
        return "zigzag"
    raise ValueError("supported orders are 1, 3, 5, 13, 15, 17 and every odd n >= 21")


def _qutrit(i: int, t: int) -> Iterator[_Slot]:
    a = _Amplitude(-1, 1, 1, 15)
    b = _Amplitude(-3, 5, -1, 3)
    for x in range(3):
        yield _Slot(x, x, 0, _ONE if x == i else a)
    yield _Slot((i+1) % 3, (i+2) % 3, 0, b.rotate(2*t))


def _square(a: int, b: int, c: int, d: int, start: int) -> Iterator[_Slot]:
    for x, y in product(Bit, repeat=2):
        yield _Slot((a, c)[x], (b, d)[y], start + 2*x + y, _ROOT.rotate(1 + 2*x*y))


def _squares(n: int, i: int) -> Iterator[_Slot]:
    row = square_class(n, i)
    for k in range(0, len(row), 4):
        yield from _square(*row[k:k+4], k)
    active = set(row)
    next_freq = len(row)
    for v in range(n):
        if v not in active:
            yield _Slot(v, v, next_freq, _ONE)
            next_freq += 1


def _triples(row: Row, h: int) -> Iterator[_Slot]:
    """The pair of frequencies (u,f) is encoded by R*u+f."""
    squares, tri, t = row
    if t is None:
        for i, a in enumerate(tri):
            yield _Slot(a, a, len(squares)+i, _ONE)
        for k in range(0, len(squares), 4):
            yield from _square(*squares[k:k+4], k)
        return
    for a, b, _, amp in _qutrit(h, t):
        yield _Slot(tri[a], tri[b], 0, amp)
    size = len(squares)//3  # R-1, divisible by four
    for k in range(0, len(squares), 4):
        yield from _square(*squares[k:k+4], k + 1 + k//size)


def _triple_entries(n: int, term: int) -> dict[Position, Entry]:
    q, j = divmod(term, n)
    row = triple_class(n, q)
    m = n//3
    h, k = divmod(j, m)
    matrix = {}
    for a, b, f, amp in _triples(row, h):
        if row.layer is None:
            phase = Fraction(j*f % n, n)
        else:
            u, g = divmod(f, m)
            phase = (Fraction(h*u, 3) + Fraction(k*g, m)) % 1
        matrix[a, b] = matrix[b, a] = Entry(*amp, phase)
    return matrix


def _bow(p: int, q: int, t: int, start: int) -> Iterator[_Slot]:
    """The center is vertex 0. Point p denotes the pair 1+2p, 2+2p."""
    for b, point in enumerate((p, q)):
        a = 1 + 2*point
        for x in Bit:
            yield _Slot(a+x, a+x, start + 2*x, _HALF if b == t else _SQRT3)
            if b == t:
                yield _Slot(0, a+x, start + 3 + x, _ROOT)
        yield _Slot(a, a+1, start + 1, _HALF.rotate(2 if b == t or b else 0))


def _triangle(n: int, t: int) -> Iterator[_Slot]:
    v = (0, n-2, n-1)
    diag = _Amplitude(-2, 1, 2, 7)
    for x in range(3):
        for y in range(x, 3):
            amp = diag if x == y else _HALF
            p = (1, 2, 0)[x] + (1, 2, 0)[y]
            f = (1, 2, 4)[x] + (1, 2, 4)[y] - 1
            yield _Slot(v[x], v[y], f, amp.rotate(t*p))


# Each tuple gives the frequency and quarter-turns of a base mark,
# followed by the frequency and quarter-turns of a vertex step.
_NINE = (
    (9, 0, 0, 0), (0, 0, 6, 0), (12, 0, 7, 2),
    (11, 0, 0, 0), (0, 2, 6, 0), (10, 0, 8, 0),
    (20, 0, 0, 0), (7, 0, 1, 0), (16, 0, 6, 0),
)
_EIGHT = (
    (10, 0, 0, 0), (1, 0, 1, 1), (16, 0, 2, 2),
    (12, 0, 0, 0), (5, 0, 1, 2), (14, 0, 1, 0),
    (0, 0, 0, 0), (9, 0, 8, 0),
)


def _cycle(points: list[int], t: int, start: int, seed: tuple = ()) -> Iterator[_Slot]:
    """Doubled cycle. start is the first free frequency beyond seed."""
    k = len(points)
    marks = list(seed)
    for j in range(k - len(seed)):
        marks.append((start + 2*j, 0, j % 2, 0))
    for j, p in enumerate(points):
        q = points[(j+1) % k]
        f, a, g, b = marks[j]
        _, _, h, c = marks[(j+1) % k]
        # At a zero step the two directions use disjoint coordinate axes.
        for x, y in product(Bit, repeat=2):
            if (not g and x != t) or (not h and y == t):
                continue
            amp = _HALF if g and h else _ROOT
            phase = t*(a + b*x + c*y) + (2 if h and y else 0)
            yield _Slot(1+2*p+x, 1+2*q+y, f + g*x + h*y, amp.rotate(phase))


def _groups(r: int, i: int, t: int) -> Iterator[_Slot]:
    """One class of the group schedule in dimension 4r+1."""
    if i == r:
        yield _Slot(0, 0, 0, _ONE)
        for g in range(r):
            a = 4*g+1
            yield from _square(a, a+2, a+1, a+3, a)
        return

    if r % 2:
        yield from _bow(2*i, 2*i+1, t, 0)
        s, shift, start = r, 0, 5
    else:
        s = r-1
        g = s if i == s else (i + r//2) % s
        yield from _bow(2*g, 2*g+1, t, 0)
        if i == s:
            yield from _cycle([2*(j % s) + j % 2 for j in range(2*s)], t, 5)
            return
        j = (i+1) % s
        yield from _cycle([2*i, 2*j, 2*s+1, 2*i+1, 2*j+1, 2*s], t, 5)
        shift, start = 1, 17

    for d in range(1, (s+1)//2 - shift):
        a, b = 2*((i-d) % s), 2*((i+d+shift) % s)
        yield from _cycle([a, b+1, a+1, b], t, start)
        start += 8


def _zigzag(r: int, i: int, t: int) -> Iterator[_Slot]:
    """One class of the shortened Walecki schedule in dimension 4r+3."""
    m = 2*r
    if i == r:
        yield from _triangle(4*r+3, t)
        yield from _cycle(list(range(m)), t, 19, _EIGHT)
        return
    yield from _bow(i, i+r, t, 1)
    walk = [(-1 if j % 2 else 1)*((j+1)//2) for j in range(1, r)]
    points = [m] + [(i+j) % m for j in walk] + [(i+r+j) % m for j in reversed(walk)]
    yield from _cycle(points, t, 23, _NINE)


def _slots(n: int, family: str, i: int, t: int) -> Iterator[_Slot]:
    if family == "singleton":
        yield _Slot(0, 0, 0, _ONE)
    elif family == "qutrit":
        yield from _qutrit(i, t)
    elif family == "squares":
        yield from _squares(n, i)
    elif family == "groups":
        yield from _groups(n//4, i, t)
    elif family == "zigzag":
        yield from _zigzag(n//4, i, t)
    else:
        raise ValueError("unknown construction")


def exact_entries(n: int, term: int, *, three: bool = False) -> dict[Position, Entry]:
    """Return all nonzero entries of one unitary. Indices start at zero."""
    family = method(n, three=three)
    if type(term) is not int or not 0 <= term < size(n):
        raise ValueError(f"the term index must be between 0 and {size(n)-1}")
    if family == "triples":
        return _triple_entries(n, term)
    if family == "qutrit":
        i, t, j = term//2, term % 2, 0
    elif family in ("squares", "singleton"):
        i, t, j = term//n, 0, term % n
    else:
        i, t, j = term//(2*n), (term//n) % 2, term % n
    matrix = {}
    for a, b, f, amp in _slots(n, family, i, t):
        matrix[a, b] = matrix[b, a] = Entry(*amp, Fraction(j*f % n, n))
    return matrix


def entries(n: int, term: int, *, three: bool = False) -> dict[Position, complex]:
    """Evaluate exact_entries using Python complex arithmetic."""
    return {p: v.evaluate() for p, v in exact_entries(n, term, three=three).items()}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument("term", type=int)
    parser.add_argument("--exact", action="store_true", help="print exact coefficients")
    parser.add_argument("--three", action="store_true", help="prefer the three-sparse family")
    args = parser.parse_args()
    try:
        table = exact_entries(args.n, args.term, three=args.three)
    except ValueError as exc:
        parser.error(str(exc))
    print(f"weight = 1/{size(args.n)}, method = {method(args.n, three=args.three)}")
    if args.exact:
        print("row col x d y e p q")
    for pos, entry in sorted(table.items()):
        if args.exact:
            print(*pos, entry.x, entry.d, entry.y, entry.e,
                  entry.turns.numerator, entry.turns.denominator)
        else:
            print(*pos, entry.evaluate())
