"""Exact independent checks of sparse.py, designs.py and the packed Lean data."""

from __future__ import annotations

from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations_with_replacement, product
from math import gcd
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

import designs
import sparse
import triples


def packed(items, bits):
    xs = list(items)
    assert all(0 <= x < (1 << bits) for x in xs)
    return sum(x << (bits*i) for i, x in enumerate(xs))


def lean_numbers(name):
    src = (ROOT / "SparseWH" / (name + ".lean")).read_text(encoding="utf-8")
    return [int(s, 16) for s in re.findall(r"0x[0-9a-f]+", src)]


def test_seeds():
    """Reconstruct every Lean integer from the readable combinatorial data."""
    data = []
    for n in (17, 25, 33, 41, 57):
        pos, back = [], []
        which = [-1]*(n*n)
        for i in range(n//2+1):
            row = designs.square_class(n, i)
            order = []
            for j in range(0, len(row), 4):
                a, b, c, d = row[j:j+4]
                order.extend((a, c, b, d))
                for x in (a, c):
                    for y in (b, d):
                        which[n*x+y] = which[n*y+x] = i
            for x in range(n):
                if x not in row:
                    order.append(x)
                    which[n*x+x] = i
            assert sorted(order) == list(range(n))
            back.extend(order)
            pos.extend(order.index(x) for x in range(n))
        data.extend(packed(xs, 6) for xs in (pos, back, which))
    assert data == lean_numbers("Seeds")

    data = []
    for m, d in ((3, 3), (4, 3), (5, 5)):
        k = 4*m + 2*d
        table = []
        for i in range(k):
            row = list(range(k))
            for x, y in designs.matching(m, d, True, i):
                assert row[x] == x and row[y] == y and x != y
                row[x], row[y] = y, x
            table.extend(row)
        data.append(packed(table, 5))
    assert data == lean_numbers("Finite")
    data = []
    for n in (15, 27):
        pos, back = [], []
        which = [-1]*(n*n)
        for q in range(n//2+1):
            row, tri, t = triples.triple_class(n, q)
            order = []
            for j in range(0, len(row), 4):
                a, b, c, d = row[j:j+4]
                order.extend((a, c, b, d))
                for x in (a, c):
                    for y in (b, d):
                        which[n*x+y] = which[n*y+x] = q
            order.extend(tri)
            for x in tri:
                if t is None:
                    which[n*x+x] = q
                elif t == 0:
                    for y in tri:
                        which[n*x+y] = q
            assert sorted(order) == list(range(n))
            back.extend(order)
            pos.extend(order.index(x) for x in range(n))
        data.extend(packed(xs, 5) for xs in (pos, back, which))
    assert data == lean_numbers("DuplexData")
    print("All 24 packed Lean constants reproduced")


def test_designs():
    """Check all unordered edges and all diagonal holes once each."""
    for n in range(17, 426, 8):
        seen = set()
        for i in range(n//2+1):
            row = designs.square_class(n, i)
            assert len(set(row)) == len(row) == (n-1)//(2 if i == n//2 else 1)
            assert min(row) >= 0 and max(row) < n
            for j, x in enumerate(row):
                y = row[4*(j//4)+(j+1) % 4]
                seen.add((min(x, y), max(x, y)))
            used = set(row)
            seen.update((x, x) for x in range(n) if x not in used)
        assert len(seen) == n*(n+1)//2
    print("All square systems of orders 17, 25, ..., 425 passed")
    for n in range(15, 520, 12):
        seen = set()
        prev = None
        for q in range(n//2+1):
            row, tri, t = triples.triple_class(n, q)
            assert sorted(row + tri) == list(range(n))
            if t == 1:
                assert prev == tri
                prev = None
            else:
                assert prev is None
                if t == 0:
                    seen.update(combinations_with_replacement(sorted(tri), 2))
                    prev = tri
                else:
                    seen.update((x, x) for x in tri)
            for j, x in enumerate(row):
                y = row[4*(j//4)+(j+1) % 4]
                seen.add((min(x, y), max(x, y)))
        assert prev is None and len(seen) == n*(n+1)//2
    print("All triangle systems of orders 15, 27, ..., 519 passed")


@lru_cache(maxsize=None)
def mul(z, w):
    """Expand 64 z conjugate(w) as real or imaginary squarefree terms."""
    assert all(d in (1, 2, 3, 5, 7, 15) for d in (z.d, z.e, w.d, w.e))
    parts = []
    for x, d, y, e, imag in ((z.x, z.d, w.x, w.d, 0), (z.y, z.e, w.y, w.e, 0),
                             (z.y, z.e, w.x, w.d, 1), (-z.x, z.d, w.y, w.e, 1)):
        if x and y:
            g = gcd(d, e)
            parts.append((imag, (d//g)*(e//g), x*y*g))
    return parts


def check_layer(n, slots, cap):
    """Laurent coefficients of 64*(U U* - I) vanish without reducing exponents."""
    cols = [[] for _ in range(n)]
    seen = set()
    for a, b, f, z in slots:
        assert 0 <= min(a, b) <= max(a, b) < n and 0 <= f < n
        assert (z.x or z.y) and (min(a, b), max(a, b)) not in seen
        seen.add((min(a, b), max(a, b)))
        cols[b].append((a, f, z))
        if a != b:
            cols[a].append((b, f, z))
    assert all(1 <= len(col) <= cap for col in cols)
    coeff = Counter({(a, a, 0, 0, 1): -64 for a in range(n)})
    for col in cols:
        for a, f, z in col:
            for c, g, w in col:
                for imag, d, v in mul(z, w):
                    coeff[a, c, f-g, imag, d] += v
    assert not any(coeff.values())


def check_class(n, layers, width, cap):
    """Check the Gram matrix between upper triangular positions over a class."""
    vectors = defaultdict(dict)
    freq = {}
    groups = defaultdict(list)
    for t, slots in enumerate(layers):
        check_layer(n, slots, cap)
        for a, b, f, z in slots:
            p = min(a, b), max(a, b)
            assert 0 <= f < width
            if p not in freq:
                freq[p] = f
                groups[f].append(p)
            assert freq[p] == f and t not in vectors[p]
            vectors[p][t] = z
    assert len(groups) == width
    for positions in groups.values():
        for p, q in combinations_with_replacement(positions, 2):
            coeff = Counter()
            if p == q:
                coeff[0, 1] = -64*n*(1 + int(p[0] == p[1]))
            for t, z in vectors[p].items():
                if t in vectors[q]:
                    for imag, d, v in mul(z, vectors[q][t]):
                        coeff[imag, d] += 2*width*v
            assert not any(coeff.values()), (p, q, freq[p], coeff)
    return set(freq)


def test_triples(n):
    """Test C3 x C_(n/3) harmonic labels and the qutrit coefficient identities."""
    seen = set()
    tri = None
    r = n//3
    for q in range(n//2+1):
        row = triples.triple_class(n, q)
        assert sorted(row.squares + row.triple) == list(range(n))
        if row.layer is None:
            assert tri is None
            edges = check_class(n, [list(sparse._triples(row, 0))], n, 2)
        else:
            if row.layer == 0:
                assert tri is None
                tri = row.triple
                low = []
            else:
                assert row.layer == 1 and row.triple == tri
            high = None
            for h in range(3):
                slots = list(sparse._triples(row, h))
                check_layer(n, slots, 2)
                small = []
                large = []
                for a, b, f, z in slots:
                    if f == 0:
                        small.append((tri.index(a), tri.index(b), f, z))
                    else:
                        assert a not in tri and b not in tri
                        assert f % r != 0
                        large.append((a, b, f, z))
                low.append(small)
                if high is not None:
                    assert high == large
                high = large
            assert {f for a, b, f, z in high} == set(range(n)) - {0, r, 2*r}
            edges = set()
            for a, b, f, z in high:
                assert a != b and mul(z, z) == [(0, 1, 32)]
                edges.add((min(a, b), max(a, b)))
            if row.layer == 1:
                extra = check_class(3, low, 1, 2)
                assert len(extra) == 6
                edges.update((tri[a], tri[b]) for a, b in extra)
                tri = None
        assert not seen.intersection(edges)
        seen.update(edges)
    assert tri is None and len(seen) == sparse.size(n)


def test_one(n, three):
    family = sparse.method(n, three=three)
    if family == "triples":
        test_triples(n)
        return
    cap = {"singleton": 1, "qutrit": 2, "squares": 2, "groups": 3, "zigzag": 3}[family]
    if family == "qutrit":
        layers = [list(sparse._slots(n, family, i//2, i % 2)) for i in range(6)]
        seen = check_class(n, layers, 1, cap)
    else:
        seen = set()
        for i in range(n//2+1 if family in ("squares", "singleton") else n//4+1):
            both = family == "zigzag" or (family == "groups" and i < n//4)
            layers = [list(sparse._slots(n, family, i, t)) for t in range(1+both)]
            edges = check_class(n, layers, n, cap)
            assert not seen.intersection(edges)
            seen.update(edges)
    assert len(seen) == sparse.size(n)


def check_reader(n, three):
    """Direct numerical Gram test through the public functions, every term."""
    earlier = []
    gram = defaultdict(complex)
    limit = {"singleton": 1, "qutrit": 2, "triples": 2, "squares": 2, "groups": 3, "zigzag": 3}
    for j in range(sparse.size(n)):
        exact = sparse.exact_entries(n, j, three=three)
        u = sparse.entries(n, j, three=three)
        assert u == {p: v.evaluate() for p, v in exact.items()}
        assert all(u[b, a] == z for (a, b), z in u.items())
        rows = [dict() for _ in range(n)]
        upper = {}
        for (a, b), z in u.items():
            rows[a][b] = z
            if a <= b:
                upper[a, b] = z
        assert max(map(len, rows)) <= limit[sparse.method(n, three=three)]
        for a, b in product(range(n), repeat=2):
            z = sum(x * rows[b].get(c, 0).conjugate() for c, x in rows[a].items())
            assert abs(z - int(a == b)) < 1e-10
        for p, q in combinations_with_replacement(sorted(upper), 2):
            gram[p, q] += upper[p] * upper[q].conjugate()
        for v in earlier:
            assert abs(sum(z * v.get(p, 0).conjugate() for p, z in u.items())) < 1e-10
        earlier.append(u)
    for p in combinations_with_replacement(range(n), 2):
        gram[p, p] -= n if p[0] == p[1] else n/2
    assert max(map(abs, gram.values())) < 1e-10


def test_reader():
    for n in (1, 3, 5, 13, 15, 17, 21, 23, 25, 27):
        check_reader(n, False)
    check_reader(17, True)
    check_reader(27, True)
    for pair in ((0, 0), (1, -1), (3, 6), (7, 0), (9, 0), (19, 0), (8, 0), (5, 0.1)):
        try:
            sparse.exact_entries(*pair)
        except ValueError:
            continue
        raise AssertionError(pair)
    print("Public entry points passed direct small-order checks")


def main():
    if not __debug__:
        raise RuntimeError("run without -O so assertions are enabled")
    test_seeds()
    test_designs()
    cases = [(n, False) for n in (1, 3, 5, 13, 15, 17, *range(21, 102, 2), 121, 137, 153)]
    cases.extend((n, True) for n in range(17, 102, 8))
    cases.extend((n, True) for n in range(27, 102, 12))
    cases.extend((n, False) for n in (111, 123, 135, 147, 159))
    for n, three in cases:
        test_one(n, three)
    print(f"Exact Laurent, coverage and column Gram checks passed for {len(cases)} families")
    test_reader()


if __name__ == "__main__":
    main()
