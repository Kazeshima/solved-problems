"""Independent integral tests of the transfer formula and prefix laws."""
from collections import Counter
from itertools import permutations, product
from math import comb
from random import Random

from brute import avoid_12_0, avoid_23_1_4, perm_data


def matrix(b, z, y, d, quiet=False):
    """Output width j+1, input width i+1. Index d is a sentinel."""
    t = [[0] * (d + 1) for _ in range(d + 1)]
    for i in range(d + 1):
        for j in range(i + 1):
            # Collapse i-j+1 adjacent units, with l on the left.
            for l in range(j + 1):
                tick = i > j or l == 0
                if tick and quiet:
                    continue
                t[i][j] += (b if tick else 1) * (z if l == j else 1)
        if i < d:
            t[i][i + 1] = y
    return t


def dot(a, b):
    return sum(i * j for i, j in zip(a, b))


def moments(t, n):
    # q[i][m] sums row zero of T^m from column i onward.
    # r[i][m] reads row i of the first column of T^m.
    d = len(t)
    tt = list(zip(*t))
    q, r = ([[] for _ in t] for _ in range(2))
    col = row = [1] + [0] * (d - 1)
    for _ in range(n + 1):
        for i in range(d):
            q[i].append(sum(row[i:]))
            r[i].append(col[i])
        row = [dot(row, v) for v in tt]
        col = [dot(v, col) for v in t]
    return q, r


def boundary(b, z, y, d):
    t = matrix(b, z, y, d)
    q, r = moments(t, d)
    for i in range(d):
        a = [z * b * v for v in q[i + 1]]
        for k in range(i):
            c = (b - 1) * (z + k)
            a = [v + c * u for u, v in zip(a, a[1:])]
        # Every upward step changes the row by at most one. For
        # r[i+1][m], keep only m+i+1 <= d so truncation is immaterial.
        for m in range(d - i):
            if a[m] != y ** (i + 1) * r[i + 1][m]:
                raise AssertionError((b, z, y, i, m))


def check_tail(b, z, y, n, data):
    t, quiet = (matrix(b, z, y, n, flag) for flag in (False, True))
    actual = [0] * n
    for (last, right, left, asc), count in data.items():
        actual[last] += count * b ** right * z ** left * y ** asc
    for m in range(n + 1):
        col = [1] + [0] * n
        for step in range(n):
            op = t if step < m else quiet
            col = [dot(v, col) for v in op]
        if sum(actual[:m]) != col[0]:
            raise AssertionError((b, z, y, n, m))


def check_prefixes(d):
    # All inversion sequences, no reference to growth histories.
    a = [Counter() for _ in range(d)]
    e = [Counter() for _ in range(d - 1)]
    for n in range(1, d + 1):
        for w in product(*(range(1 + i) for i in range(n))):
            if w[-1] > 1 or not avoid_12_0(w):
                continue
            table = e[n - 2] if w[-1] else a[n - 1]
            table[w.count(0) - 1] += 1
    for n in range(d - 1):
        for j in range(d):
            x = a[n][j - 1] + j * a[n][j]
            y = a[n][j] + (j + 1) * sum(v for i, v in a[n].items() if i > j)
            z = sum(comb(n, h) * a[h][j - 1] for h in range(n + 1))
            if a[n + 1][j] != x or e[n][j] != y or x != z:
                raise AssertionError((n, j, x, y, z))
    return sum(sum(u.values()) for u in a + e)


def run():
    rng = Random(2314110)
    weights = [(1, 1, 1), (0, 0, 0), (2, -3, 0), (1, -2, 4), (0, 2, -1)]
    weights += [tuple(rng.randint(-6, 6) for _ in range(3)) for _ in range(20)]
    d = 24
    for b, z, y in weights:
        boundary(b, z, y, d)
    print("Row to column entries:", len(weights) * (d + 1) * d // 2)
    for n in range(1, 9):
        table = Counter(perm_data(w)[:4] for w in permutations(range(1, n + 1))
                        if avoid_23_1_4(w))
        for b, z, y in weights:
            check_tail(b, z, y, n, table)
    print("Cumulative comparisons:", len(weights) * sum(range(2, 10)))
    print("Prefixes through length nine:", check_prefixes(9))


if __name__ == "__main__":
    run()
