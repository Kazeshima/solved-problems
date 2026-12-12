"""Exact zero-field cumulants, evaluated without derivatives or series."""
from collections import defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations_with_replacement as multisets, combinations
from math import prod
from spins import ID2, X2, lift, check


def observables(n, edges, m, x):
    # The first coordinate is a single spin. The next n are fibre sums.
    weights = defaultdict(int)
    for mask in range(1 << (n*m)):
        row = tuple(1-2*((mask >> i) & 1) for i in range(n*m))
        weight = prod(a if row[u] != row[v] else b for u, v, a, b in edges)
        data = (row[x],) + tuple(sum(row[m*v:m*(v+1)]) for v in range(n))
        weights[data] += weight
    z = sum(weights.values())

    @lru_cache(None)
    def moment(labels):
        if len(labels) % 2:
            return 0
        return Q(sum(w*prod(row[i] for i in labels) for row, w in weights.items()), z)

    @lru_cache(None)
    def cumulant(labels):
        # Remove the block containing position 0. Positions are distinguished
        # even when the observables have identical labels.
        res = moment(labels)
        for k in range(1, len(labels)-1, 2):
            for other in combinations(range(1, len(labels)), k):
                block = (labels[0],) + tuple(labels[j] for j in other)
                rest = tuple(labels[j] for j in range(1, len(labels)) if j not in other)
                res -= cumulant(block)*moment(rest)
        return res
    return cumulant


def compare(n, base, perms, distinct=False):
    m = len(perms[0])
    cover = lift(base, perms)
    tested = strict = 0
    for v in range(n):
        low = observables(n, base, 1, v)
        for i in range(m):
            high = observables(n, cover, m, m*v+i)
            for k in range(1, 4):
                if distinct:
                    tails = combinations([j+1 for j in range(n) if j != v], 2*k-1)
                else:
                    tails = multisets(range(1, n+1), 2*k-1)
                for tail in tails:
                    point = (0,) + tail
                    a, b = [(-1)**(k-1)*f(point) for f in (low, high)]
                    check(b >= a >= 0, v, i, point, a, b)
                    strict += b > a
                    tested += 1
    print(f"{m} sheets on {n} vertices, {tested} comparisons, {strict} strict.")


if __name__ == "__main__":
    # Two vertex-disjoint negative cycles. Every deletion destroys one.
    compare(4, ((0, 1, 2, 5), (1, 2, 3, 5), (2, 3, 4, 5),
                (2, 3, 1, 7), (0, 1, 2, 3)), (ID2, ID2, ID2, X2, X2))
    # Three sheets along a single edge.
    e, c, t = (0, 1, 2), (1, 2, 0), (1, 0, 2)
    compare(4, ((0, 1, 1, 2), (1, 2, 3, 4), (0, 2, 1, 3),
                (1, 3, 4, 9), (0, 3, 5, 6)), (e, e, e, e, c))
    # Noncommuting permutations on two doubled pendant edges.
    compare(4, ((0, 1, 2, 3), (0, 1, 1, 3), (0, 2, 4, 9),
                (0, 2, 1, 5), (0, 3, 5, 7)), (e, c, e, t, e), distinct=True)
