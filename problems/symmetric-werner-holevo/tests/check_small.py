"""Independently verify all five small-order dyadic certificates in pure Python.

Use integer arithmetic throughout. This script decodes the Lean files directly.
It does not invoke Lean, a nonlinear solver, or a numerical library.
"""

from itertools import combinations
from pathlib import Path
import re


def unpack(value: str, width: int, n: int) -> list[int]:
    """Least-significant word first, with offset-binary signed values."""
    x = int(value)
    mask = (1 << width) - 1
    assert x >> (n * width) == 0
    return [((x >> (j * width)) & mask) - (1 << (width - 1)) for j in range(n)]


def certificate(n: int, count: int) -> tuple[list[int], list[list[int]]]:
    f = Path(__file__).resolve().parents[1] / "WernerHolevo" / f"Order{n}.lean"
    source = f.read_text(encoding="utf-8")
    fields = re.search(
        r"center\s*:=\s*(\d+)\s+directions j\s*:=\s*#\[([\s\d,]+)\]\.getD j 0",
        source,
    )
    assert fields
    y = unpack(fields[1], 103, count + 2)
    c = [unpack(x, 43, count + 2) for x in fields[2].split(",")]
    assert len(c) == count
    assert y[:2] == [2**100, 0]
    assert all(v[:2] == [0, 0] for v in c)
    return y, c


def equations(n: int) -> list[list[tuple[int, int, int]]]:
    """Generate signed quadratic terms directly from the complex equations."""
    r = (n - 1) // 2
    m = r + 1
    nxt = 2

    def symbol(real=False):
        nonlocal nxt
        pair = (nxt, 1 if real else nxt + 1)
        nxt += 1 if real else 2
        return pair

    k = [[symbol(j == 0) for j in range(m)] for _ in range(m)]
    h = k[:-1] + [[k[-1][0]] + [symbol() for _ in range(r)]]
    g = [(0, 1)] + [symbol() for _ in range(n - 1)]

    def product(u, v, w):
        a, b = u
        c, d = v
        return [[(1, a, c), (-1, b, d), (-1, w[0], 0)],
                [(1, a, d), (1, b, c), (-1, w[1], 0)]]

    def gram(u, v):
        a, b = u
        c, d = v
        return [(1, a, c), (1, b, d)], [(1, b, c), (-1, a, d)]

    def radius(j):
        return min(j % n, -j % n)

    system = []
    for j in range(1, n):
        system.extend(product(g[j], g[1], g[(j + 1) % n]))
    for d in range(1, m):
        system.extend(product(k[r][d], g[d * d % n], h[r][d]))
    for row in k:
        for d in range(1, m):
            system.append(sum((gram(row[radius(x + d)], row[radius(x)])[0]
                               for x in range(n)), []))
    for d in range(m):
        sq = sum((gram(row[d], row[d])[0] for row in h), [])
        system.append(sq * (1 if d == 0 else 2) + [(-1, 0, 0)])
    for d, e in combinations(range(m), 2):
        for part in range(2):
            system.append(sum((gram(row[d], row[e])[part] for row in h), []))
    assert len(system) == nxt - 2
    return system


def check(n: int) -> None:
    system = equations(n)
    count = len(system)
    y, c = certificate(n, count)
    assert count <= 128 and max(map(len, system)) <= 64
    residual = 0
    defect = 0
    for i, row in enumerate(system):
        residual = max(residual, abs(sum(s * y[a] * y[b] for s, a, b in row)))
        for j, v in enumerate(c):
            deriv = sum(s * (y[a] * v[b] + y[b] * v[a]) for s, a, b in row)
            defect = max(defect, abs(deriv - (2**130 if i == j else 0)))
    assert residual <= 2**127
    assert defect <= 2**119
    print(f"n={n:2d}  variables={count:2d}  "
          f"residual={residual.bit_length()} bits  defect={defect.bit_length()} bits")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run Python without -O so that all checks execute.")
    for order in (3, 5, 7, 9, 11):
        check(order)
