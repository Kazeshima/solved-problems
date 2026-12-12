"""Evaluate the symmetric Werner–Holevo basis one term at a time (Python 3.10+).

Use exact_entries for the algebraic formulas, or entries for complex numbers.
Only the five small odd orders require a different numerical representation.
Indices are zero based. A matrix is a dictionary of its nonzero entries.
"""
from __future__ import annotations

import argparse
import cmath
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import sqrt, tau
from typing import NamedTuple

from tests import check_packets as packets
from tests.check_small import certificate

Position = tuple[int, int]
SMALL = frozenset((3, 5, 7, 9, 11))


class Entry(NamedTuple):
    """The number (x + i y sqrt(d)) exp(2 pi i turns) / 4."""
    x: int
    y: int
    d: int
    turns: Fraction

    def evaluate(self) -> complex:
        return (self.x + 1j * self.y * sqrt(self.d)) * cmath.exp(1j * tau * float(self.turns)) / 4


def size(n: int) -> int:
    """Number of equally weighted terms."""
    if type(n) is not int or n < 1:
        raise ValueError("the dimension must be a positive integer")
    return n * (n + 1) // 2


def _validate(n: int, term: int) -> None:
    total = size(n)
    if type(term) is not int or not 0 <= term < total:
        raise ValueError(f"the term index must be between 0 and {total - 1}")


def _diagonal(n: int, j: int) -> dict[Position, Entry]:
    return {(a, a): Entry(4, 0, 1, Fraction(j*a % n, n)) for a in range(n)}


def _even(n: int, term: int) -> dict[Position, Entry]:
    # The first n terms cover loops. The remaining rounds are perfect matchings.
    if term < n:
        return _diagonal(n, term)
    m = n // 2
    i, j = divmod(term - n, m)
    matrix = {}
    for d in range(m):
        a = n-1 if d == 0 else (i-d) % (n-1)
        b = (i+d) % (n-1)
        matrix[a, b] = matrix[b, a] = Entry(4, 0, 1, Fraction(j*d % m, m))
    return matrix


@lru_cache(maxsize=1)
def _schedule(n: int):
    r = n // 4
    insert = n % 4 == 3
    frames, matching = packets.packet_centers(r, insert)
    sites = [packets.INF] + packets.vertices(product(range(r), packets.Bit))
    if insert:
        sites += packets.vertices([None])
    return frames, matching, {v: i for i, v in enumerate(sites)}


@lru_cache(maxsize=1)
def _round(n: int, i: int):
    """Collect amplitudes and frequencies for one of the 2n-term rounds."""
    r = n // 4
    frames, matching, index = _schedule(n)
    gram = packets.Gram()
    if i == r:
        gram.last(matching)
        marks = packets.last_packet(matching)
    else:
        main, rest = frames[i]
        h = (i + r//2) % (r-1) if r % 2 == 0 and i < r-1 else i
        core = [packets.INF] + packets.vertices([(h, 0), (h, 1)])
        gram.five(core)
        gram.cycle(main)
        marks = packets.main_packet(core, main)
        for cycle in rest:
            gram.cycle(cycle)
            offset = len(marks) // 2
            for edge, (f, p) in packets.even_packet(cycle).items():
                marks[edge] = packets.Label(f + offset, p)
    return tuple((index[u], index[v], amp, marks[u, v])
                 for (u, v), amp in gram.amplitudes.items())


def exact_entries(n: int, term: int) -> dict[Position, Entry]:
    """Algebraic coefficients for n=1, n even, and every odd n >= 13."""
    _validate(n, term)
    if n in SMALL:
        raise ValueError("use entries for the small odd orders, which use implicit certified roots")
    if n % 2 == 0:
        return _even(n, term)
    i, slot = divmod(term, 2*n)
    if i == n//4 and n % 4 == 1:
        return _diagonal(n, slot)
    t, j = divmod(slot, n)
    matrix = {}
    for a, b, (x, y, d), (f, p) in _round(n, i):
        if p < 0 and p != -1-t:
            continue
        turns = (Fraction(j*f, n) + Fraction(t*max(p, 0), 16)) % 1
        matrix[a, b] = matrix[b, a] = Entry(x, y, d, turns)
    return matrix


@lru_cache(maxsize=5)
def _small_data(n: int):
    r = n // 2
    q = 2*r*r + 9*r + 1
    y, _ = certificate(n, q)
    values = iter(v / 2**100 for v in y[2:])
    # k[:, 0] is real. Only the last row of the warped array has new variables.
    kernel = [[next(values) + (1j*next(values) if j else 0)
               for j in range(r+1)] for _ in range(r+1)]
    for _ in range(2*r):
        next(values)
    g = [1] + [next(values) + 1j*next(values) for _ in range(n-1)]
    return kernel, g


def _small(n: int, term: int) -> dict[Position, complex]:
    # Evaluate (12) at the certified center Y/Q, without a numerical solver.
    i, j = divmod(term, n)
    kernel, g = _small_data(n)
    matrix = {}
    for a in range(n):
        for b in range(a, n):
            value = kernel[i][min(b-a, n+a-b)]
            if i == n//2:
                value *= g[(2*a*a + 2*b*b) % n]
            value *= cmath.exp(1j * tau * ((j*(a+b)) % n) / n)
            if value != 0:
                matrix[a, b] = matrix[b, a] = value
    return matrix


def entries(n: int, term: int) -> dict[Position, complex]:
    """Complex approximation, including the certified centers in small odd orders."""
    _validate(n, term)
    if n in SMALL:
        return _small(n, term)
    return {pos: entry.evaluate() for pos, entry in exact_entries(n, term).items()}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, help="matrix dimension")
    parser.add_argument("term", type=int, help="zero-based term index")
    parser.add_argument("--exact", action="store_true", help="print exact coefficients where available")
    args = parser.parse_args()
    try:
        if args.exact:
            data = exact_entries(args.n, args.term)
            print("# row col x y d p q    value = (x + i y sqrt(d)) exp(2 pi i p/q) / 4")
            for (a, b), (x, y, d, turns) in sorted(data.items()):
                print(a, b, x, y, d, turns.numerator, turns.denominator)
        else:
            approx = entries(args.n, args.term)
            print("# row col real imaginary    approximate")
            for (a, b), z in sorted(approx.items()):
                print(a, b, z.real, z.imag)
    except ValueError as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
