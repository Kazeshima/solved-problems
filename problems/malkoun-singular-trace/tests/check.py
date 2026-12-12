"""Verify the dimension-free trace certificate, independently of Lean.

Work with raw noncommutative words and cyclic traces. Unlike the generator,
expand every one of the six permutations and cancel individual W W* pairs.
The only arithmetic is integer arithmetic. Run without -O.
"""

from collections import defaultdict
from functools import lru_cache
from itertools import permutations, product
import json
from pathlib import Path


DATA = Path(__file__).resolve().parents[1] / "certificate.json"
MODES = ((0, 0), (1, 0), (0, 1), (0, -1), (-1, 0))
UNITARY = 7                 # -7 denotes W*, 0 to 5 are Hermitian
PERMS = [p + tuple(x+3 for x in p) for p in permutations(range(3))]
WEIGHTS = {"A": ((0, 1),), "N": ((3, 1),),
           "P": ((0, 4), (1, -1), (2, -1), (3, 1))}


def power(k):
    return (UNITARY if k > 0 else -UNITARY,) * abs(k)


def adj(word):
    return tuple(-x if abs(x) == UNITARY else x for x in reversed(word))


def column(j):
    l, r = MODES[j // 6]
    return power(l) + (j % 6,) + power(r)


@lru_cache(None)
def canonical(word):
    """Cancel inverses, including across the cyclic seam, then take a minimum."""
    stack = []
    for x in word:
        if abs(x) == UNITARY and stack and stack[-1] == -x:
            stack.pop()
        else:
            stack.append(x)
    while abs(stack[0]) == UNITARY and stack[0] == -stack[-1]:
        stack = stack[1:-1]
    assert sum(abs(x) != UNITARY for x in stack) == 3
    return min(u[k:] + u[:k] for u in (tuple(stack), adj(stack)) for k in range(len(u)))


def add_orbit(poly, word, coefficient):
    if not coefficient:
        return
    for p in PERMS:
        u = tuple(x if abs(x) == UNITARY else p[x] for x in word)
        poly[canonical(u)] += coefficient


def pivots(gram):
    """Sylvester's criterion, with fraction-free symmetric elimination."""
    prev = 1
    while gram:
        pivot = gram[0][0]
        assert pivot > 0
        yield pivot
        new = []
        for row in gram[1:]:
            out = []
            for j in range(1, len(gram)):
                q, r = divmod(pivot * row[j] - row[0] * gram[0][j], prev)
                assert r == 0
                out.append(q)
            new.append(out)
        gram, prev = new, pivot


def expand_block(poly, block):
    h = block["gram"]
    b = block["basis"]
    n = len(b)
    assert n > 0 and len(h) == n
    assert all(len(row) == n and all(type(x) is int for x in row) for row in h)
    assert h == list(map(list, zip(*h)))
    assert all(len(row) == 30 and all(type(x) is int for x in row) for row in b)
    minors = list(pivots(h))
    print(f'{block["weight"]}: {n} positive leading minors, determinant {minors[-1]}')
    rows = [[(column(i), c) for i, c in enumerate(row) if c] for row in b]
    for i, j in product(range(n), repeat=2):
        for (u, a), (v, d), (w, c) in product(rows[i], rows[j], WEIGHTS[block["weight"]]):
            add_orbit(poly, (w,) + adj(u) + v, a*d*c*h[i][j])


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions for this check.")
    cert = json.loads(DATA.read_text(encoding="utf-8"))
    factor = cert["factor"]
    assert type(factor) is int and factor > 0
    lhs = defaultdict(int)
    for block in cert["blocks"]:
        expand_block(lhs, block)
    for k, label, r, s in cert["relations"]:
        assert all(type(x) is int for x in (k, label, r, s)) and 0 <= label < 6
        assert max(abs(r), abs(s)) <= 2
        for w, c in WEIGHTS["P"]:
            add_orbit(lhs, (3, w) + power(r) + (label,) + power(s), c*k)
    rhs = defaultdict(int)
    for a, b, c in product(range(3), repeat=3):
        t = (a, b, c)
        rhs[canonical(t)] += 6 * factor * (4 + 24 * (a == b == c) + 5 * (b == c))
        if b == c:
            rhs[canonical(t + (UNITARY,))] -= 6 * factor * 25
    keys = set(lhs) | set(rhs)
    different = [(k, lhs[k], rhs[k]) for k in sorted(keys) if lhs[k] != rhs[k]]
    assert not different, different[:3]
    print(f'{len(cert["relations"])} terms killed by N P = 0')
    print(f'{len(keys)} real trace classes checked, {sum(bool(v) for v in rhs.values())} nonzero')
    print(f'Identity verified with total multiplier {6 * factor}.')


if __name__ == "__main__":
    main()
