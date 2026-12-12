"""Verify the double-cover identities as polynomial identities in w/4.

This test computes every active coefficient directly from edge subsets
and their connected components. No symbolic algebra package is used.
"""
from fractions import Fraction as Q
from itertools import product
from math import prod
from spins import ID2, X2, check, lift, multiply, spins


def piece_weights(n, edges, perms):
    ends = [{u, v} for u, v, _, _ in edges]
    weight = [Q(a, b) for _, _, a, b in edges]
    alpha = [(1-z)**2 / 2 for z in weight]
    beta = [(1-z*z) / 2 for z in weight]
    for mask in range(1, 1 << len(edges)):
        chosen = {e for e in range(len(edges)) if (mask >> e) & 1}
        remaining = chosen.copy()
        value = Q(1)
        while remaining:
            c = {remaining.pop()}
            while True:
                touched = set.union(*(ends[e] for e in c))
                more = {e for e in remaining if touched & ends[e]}
                if not more:
                    break
                remaining -= more
                c |= more
            value_c = 0
            c = sorted(c)
            for bits in product(range(2), repeat=len(c)):
                odd = {e for e, a in zip(c, bits) if a}
                if sum(perms[e] == X2 for e in odd) % 2 == 0:
                    continue
                if any(sum(v in ends[e] for e in odd) % 2 for v in touched):
                    continue
                value_c += 2*prod(beta[e] if e in odd else alpha[e] for e in c)
            value *= value_c
        if not value:
            continue
        vertices = set.union(*(ends[e] for e in chosen))
        far = [e for e in range(len(edges)) if ends[e].isdisjoint(vertices)]
        value *= prod(weight[e] for e in range(len(edges))
                      if e not in chosen and e not in far)
        value *= 2**len(vertices)
        # Each marked site contributes w/2 = 2u.
        es = tuple(edges[e] for e in far)
        ts = tuple(perms[e] for e in far)
        p, num = spins(n*2, lift(es, ts) if ts else ())
        yield vertices, value, p, num


def check_double(n, edges, perms):
    base, base_num = spins(n, edges)
    high, high_num = spins(2*n, lift(edges, perms))
    lhs = [multiply(base, base)] + [multiply(base, row) for row in base_num]
    rhs = [high] + high_num[::2]
    sums = [[Q(0)]*(2*n+1) for _ in lhs]
    count = 0
    for vertices, c, p, num in piece_weights(n, edges, perms):
        check(c > 0)
        count += 1
        for idx, row in enumerate([p]+num[::2]):
            if idx-1 in vertices:
                continue
            for j, a in enumerate(row):
                sums[idx][j+len(vertices)] += c*a
    for l, r, s in zip(lhs, rhs, sums):
        for j, a in enumerate(l):
            s[j] -= a
        for j, a in enumerate(r):
            s[j] += a
        check(not any(s), edges, perms, l, r, s)
    return count


def main():
    cases = [
        # Three triangles through one edge.
        (5, ((0, 1, 1, 2), (0, 2, 1, 3), (0, 3, 5, 6), (0, 4, 4, 7),
             (1, 2, 3, 5), (1, 3, 4, 5), (1, 4, 2, 3))),
        # A long negative cycle can be disjoint from a negative digon.
        (5, ((0, 1, 1, 3), (1, 2, 2, 3), (2, 3, 3, 7), (3, 4, 4, 5),
             (0, 1, 3, 4), (2, 4, 1, 2), (0, 2, 3, 7))),
        # Two disjoint digons can both survive deletion of the middle vertex.
        (5, ((0, 1, 1, 3), (1, 2, 1, 2), (2, 3, 6, 7), (3, 4, 4, 5),
             (0, 1, 2, 3), (3, 4, 1, 5))),
        # All sign classes on K4 with an extra parallel edge.
        (4, ((0, 1, 7, 9), (0, 2, 1, 8), (0, 3, 1, 2), (1, 2, 4, 7),
             (1, 3, 4, 5), (2, 3, 3, 4), (2, 3, 2, 7))),
    ]
    tested, terms, equations = 0, 0, 0
    for n, edges in cases:
        for tail in product((ID2, X2), repeat=len(edges)-n+1):
            terms += check_double(n, edges, (ID2,)*(n-1)+tail)
            tested += 1
            equations += n+1
    print(f"{tested} double covers, {terms} nonzero defect terms, "
          f"{equations} exact polynomial identities.")


if __name__ == "__main__":
    main()
