"""Exact packet verification for the odd-order symmetric Werner–Holevo basis."""
from __future__ import annotations

from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, product
from typing import Optional, NamedTuple, Iterable

Bit = (0, 1)
Point = tuple[int, int]
Node = Optional[Point]
Vertex = tuple[int, int, int]  # (-1, 0, 0) is central, (-2, 0, x) the optional extra pair
Edge = tuple[Vertex, Vertex]
Cycle = tuple[Node, ...]
INF = (-1, 0, 0)


def edge(a: Vertex, b: Vertex) -> Edge:
    return min(a, b), max(a, b)


def node(v: Node, x: int) -> Vertex:
    return (-2, 0, x) if v is None else v + (x,)


def vertices(points: Iterable[Node]) -> list[Vertex]:
    return [node(v, x) for v in points for x in Bit]


Frame = tuple[Cycle, list[Cycle]]
Matching = list[tuple[Point, Point]]


def packet_centers(r: int, insert: bool) -> tuple[list[Frame], Matching]:
    """Return cycles in each class and, for order 4r+3, the removed matching."""
    frames = []
    rainbow = []
    if r % 2:
        for i in range(r):
            def square(d):
                a, b = (i - d) % r, (i + d) % r
                return ((a, 0), (b, 1), (a, 1), (b, 0))

            rainbow.append(square(1)[:2])
            frames.append((square(1), [square(d) for d in range(2, (r + 1) // 2)]))
    else:
        s = r - 1
        for i in range(s):
            j = (i + 1) % s
            six = ((i, 0), (j, 0), (s, 1), (i, 1), (j, 1), (s, 0))
            squares = []
            for d in range(1, (s - 1) // 2):
                a, b = (i - d) % s, (i + 1 + d) % s
                squares.append(((a, 0), (b, 1), (a, 1), (b, 0)))

            # Before insertion, order 19 uses two triangles in two rounds.
            if s == 3 and insert:
                if i == 0:
                    rainbow.append(((0, 0), (1, 1)))
                    frames.append((((0, 0), (1, 1), (3, 0)), [((0, 1), (1, 0), (3, 1))]))
                    continue
                rainbow.append(((3, i - 1), (i, i - 1)))
            elif i < s - 4:
                rainbow.append(((i, i % 2), (j, i % 2)))
            elif i == s - 4:
                rainbow.append(((s, 1), (i, 1)))
            elif i == s - 3:
                rainbow.append(((i, 1), (j, 1)))
            elif i == s - 2:
                rainbow.append(((s - 3, 0), (0, 1)))
            else:
                rainbow.append(((s, 0), (i, 0)))
            frames.append((six, squares))

        if s == 3 and insert:
            rainbow.append(((2, 0), (0, 1)))
            frames.append((((2, 0), (0, 1), (1, 1)), [((2, 1), (0, 0), (1, 0))]))
        else:
            long = tuple((i % s, i % 2) for i in range(2 * s))
            rainbow.append(((s - 2, 0), (s - 1, 1)))
            frames.append((long, []))

    if not insert:
        return frames, []
    out = []
    for (a, b), (first, rest) in zip(rainbow, frames, strict=True):
        cycles = [first] + rest
        containing = next(k for k, C in enumerate(cycles) if a in C and b in C)
        seq = cycles.pop(containing)
        j = seq.index(a)
        seq = seq[j:] + seq[:j]
        assert b == seq[1] or b == seq[-1]
        cycles.append((a, None) + seq[1:] if b == seq[1] else seq + (None,))
        odd = [C for C in cycles if len(C) % 2]
        assert len(odd) == 1
        out.append((odd[0], [C for C in cycles if len(C) % 2 == 0]))
    assert Counter(sum(rainbow, ())) == Counter(product(range(r), Bit))
    return out, rainbow


class Label(NamedTuple):
    freq: int
    # exponent e means the two layers have relative phase exp(i pi e / 8).
    # If e=-1 or -2, the layer vector is instead e0 or e1.
    phase: int


def check_slots(n: int, labels: dict[Edge, Label]) -> None:
    assert len(labels) == 2 * n
    bins = defaultdict(list)
    for (a, b), (freq, phase) in labels.items():
        assert a <= b and 0 <= freq < n
        bins[freq].append(phase)
    assert len(bins) == n
    for A, B in bins.values():
        assert (A >= 0 and B >= 0 and (A - B) % 16 == 8) or {A, B} == {-1, -2}


def cycle_labels(C: Cycle, delta: list[int], base: list[int],
                 slope: list[int], angle: list[int]) -> dict[Edge, Label]:
    out = {}
    k = len(C)
    assert k >= 3 and len(set(C)) == k
    for i, x, y in product(range(k), Bit, Bit):
        j = (i + 1) % k
        e = edge(node(C[i], x), node(C[j], y))
        out[e] = Label(base[i] + x * delta[i] + y * delta[j],
                       (angle[i] + x * slope[i] + y * slope[j]) % 16)
    return out


def main_packet(core: list[Vertex], C: Cycle) -> dict[Edge, Label]:
    k = len(C)
    assert len(core) == 5
    if k % 2:
        a, t, u = [0, 1, 1, 2, 4], -1, [0, 8, 0, 0, 0]
        delta, base = [1, 2, 3], [7, 3, 6]
        slope, angle = [4, 0, 4], [0, 8, 4]
    else:
        a, t, u = [0, 2, 2, 3, 6], -2, [4, 8, 0, 0, 0]
        delta, base = [1, 2, 3, 3], [9, 7, 5, 1]
        slope, angle = [4, 4, 8, 0], [4, 8, 8, 12]

    out = {edge(core[i], core[j]): Label(a[i] + a[j] + t, (u[i] + u[j]) % 16)
           for i, j in combinations(range(5), 2)}

    while len(delta) < k:
        v = 5 + 2 * len(delta)
        delta.extend([1, 0])
        slope.extend([4, 8])
        base.extend([v, v + 2])
        angle.extend([0, 0])
    out.update(cycle_labels(C, delta, base, slope, angle))
    check_slots(5 + 2 * k, out)
    return out


def even_packet(C: Cycle) -> dict[Edge, Label]:
    k = len(C)
    assert k % 2 == 0
    out = cycle_labels(C, [1 - i % 2 for i in range(k)], [2 * i for i in range(k)],
                       [4 + 4 * (i % 2) for i in range(k)], [0] * k)
    check_slots(2 * k, out)
    return out


def last_packet(rainbow: Matching) -> dict[Edge, Label]:
    tri = [INF] + vertices([None])
    v = [1, 2, 4]
    h = [5, 11, 15]
    out = {edge(tri[i], tri[j]): Label(v[i] + v[j] - 1, (h[i] + h[j]) % 16)
           for i, j in combinations_with_replacement(range(3), 2)}

    for m, ab in enumerate(rainbow):
        P = vertices(ab)
        if m < 3:
            a = [[0, 3, 1, 5], [0, 6, 3, 7], [4, 6, 5, 7]][m]
            u = [[14, 8, 4, 4], [2, 6, 12, 4], [10, 2, 0, 0]][m]
            for i, j in list(product(range(2), range(2, 4))) + [(i, i) for i in range(4)]:
                out[edge(P[i], P[j])] = Label(a[i] + a[j], (u[i] + u[j]) % 16)
        else:
            f = 3 + 4 * m
            for i in range(4):
                out[edge(P[i], P[i])] = Label(f + i, -1)
                out[edge(P[i // 2], P[2 + i % 2])] = Label(f + i, -2)
    check_slots(3 + 4 * len(rainbow), out)
    return out


class Gram:
    """Check MM* in each layer as a Laurent polynomial before taking n-th roots.

    A stored amplitude (a, b, D) represents (a + i b sqrt(D))/4.
    A component uses just one of D = 2, 3 or 7. The angle tag is used as
    an additional formal grading. Thus no floating-point comparison is made.
    """

    def __init__(self):
        self.amplitudes = {}

    def add(self, a, b, x, y=0, D=2):
        e = edge(a, b)
        assert e not in self.amplitudes
        self.amplitudes[e] = (x, y, D)

    def five(self, core):
        for i, j in combinations(range(5), 2):
            c = 0 if i == 0 else 1 if i + j == 5 else 2 if (i + j) % 2 == 0 else 0
            x, y = [(2, 0), (-1, 1), (-1, -1)][c]
            self.add(core[i], core[j], x, y, 3)

    def cycle(self, C):
        for j, p in enumerate(C):
            for x, y in product(Bit, repeat=2):
                self.add(node(p, x), node(C[(j + 1) % len(C)], y), 2 * (-1)**y)

    def last(self, rainbow):
        tri = [INF] + vertices([None])
        for a, b in combinations_with_replacement(tri, 2):
            self.add(a, b, *([(-1, 1), (2, 0)][a != b]), 7)
        for j, ab in enumerate(rainbow):
            p = vertices(ab)
            for a in p:
                self.add(a, a, *[(0, 2), (4, 0)][j >= 3])
            for x, y in product(Bit, repeat=2):
                s = 2 * (-1)**(x * y)
                self.add(p[x], p[2 + y], *[(s, 0), (0, s)][j >= 3])

    def check(self, labels, sites):
        assert self.amplitudes.keys() == labels.keys()
        # Multiply 2 * sum_t |alpha_t|^2 = 1 + [p=q] by the denominator 16.
        for (p, q), (x, y, D) in self.amplitudes.items():
            layers = 2 if labels[p, q].phase >= 0 else 1
            assert 2 * layers * (x * x + D * y * y) == 16 * (1 + (p == q))
        for t in Bit:
            by_column = defaultdict(list)
            for (p, q), (x, y, D) in self.amplitudes.items():
                f, a = labels[p, q]
                if a < 0 and a != -1 - t:
                    continue
                a = t * a if a >= 0 else 0
                by_column[q].append((p, x, y, D, f, a))
                if p != q:
                    by_column[p].append((q, x, y, D, f, a))
            assert set(by_column) == sites
            gram = defaultdict(lambda: (0, 0))
            for terms in by_column.values():
                for (p, x, y, D, f, a), (q, u, v, E, g, b) in product(terms, repeat=2):
                    assert D == E
                    key = (p, q, f - g, (a - b) % 16)
                    real, imag = gram[key]
                    gram[key] = (real + x * u + D * y * v, imag + y * u - x * v)
            assert all(gram[x, x, 0, 0] == (16, 0) for x in sites)
            assert sum(v != (0, 0) for v in gram.values()) == len(sites)


def check(n: int) -> None:
    assert n >= 13 and n % 2 == 1
    r = n // 4
    insert = n % 4 == 3
    frames, rainbow = packet_centers(r, insert)
    cover = Counter()
    for i, (main, rest) in enumerate(frames):
        h = (i + r // 2) % (r - 1) if r % 2 == 0 and i < r - 1 else i
        core = [INF] + vertices([(h, 0), (h, 1)])
        V = core + vertices(main) + sum((vertices(C) for C in rest), [])
        assert len(set(V)) == len(V) == n
        gram = Gram()
        gram.five(core)
        gram.cycle(main)
        A = main_packet(core, main)
        for C in rest:
            gram.cycle(C)
            shift = len(A) // 2
            A.update({e: Label(f + shift, phi) for e, (f, phi) in even_packet(C).items()})
        check_slots(n, A)
        gram.check(A, set(V))
        cover.update(A.keys())
    V = [INF] + vertices(product(range(r), Bit))
    if insert:
        V += vertices([None])
        gram = Gram()
        gram.last(rainbow)
        labels = last_packet(rainbow)
        gram.check(labels, set(V))
        cover.update(labels.keys())
    else:
        cover.update((a, a) for a in V)
    assert len(V) == n
    assert cover == Counter(combinations_with_replacement(sorted(V), 2))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run Python without -O so that all checks execute.")
    for n in range(13, 102, 2):
        check(n)
    print("Layer Gram matrices, labels, phase pairs and multiplicities verified for odd orders 13..101.")
