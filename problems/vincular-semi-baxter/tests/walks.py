"""Integer dynamic programs for the two generating trees.

Compare both histograms and check their totals against Proposition 13
of Bouvel, Guerrini, Rechnitzer and Rinaldi, arXiv:1702.04529.
The empty permutation is included. This does not affect the recurrence,
since the coefficient of size 0 at n=2 vanishes.
"""
from collections import Counter


def pairs(h, k):
    for p in range(h, 0, -1):
        yield h + 1 - p, k + p
    for j in range(k + 1):
        yield h + 1, j


def blocks(*a):
    for p in range(len(a)):
        for lost in range(a[p]):
            yield (1 + sum(a[:p]), a[p] - lost) + a[p+1:]
    yield (1 + sum(a),)


def advance(row, children):
    result = Counter()
    for state, mult in row.items():
        for q in children(*state):
            result[q] += mult
    return result


def group(row):
    d = Counter()
    for state, mult in row.items():
        d[1+sum(state)] += mult
    return d


def histograms(depth):
    a = Counter({(0, 0): 1})
    b = Counter({(): 1})
    hist = []
    for n in range(depth+1):
        h = group(a)
        assert h == group(b)
        if n >= 1:
            assert h.total() == sum(k*v for k, v in hist[-1].items())
        if n >= 2:
            assert ((n+4)*(n+3)*h.total()
                    == (11*n*n+11*n-6)*hist[-1].total()
                    + (n-3)*(n-2)*hist[-2].total())
        hist.append(h)
        if n < depth:
            a = advance(a, pairs)
            b = advance(b, blocks)
    return hist


if __name__ == "__main__":
    print("n total   counts by number of legal sites (1,...,n+1)")
    for n, h in enumerate(histograms(17)):
        print(n, h.total(), [h[i] for i in range(1, n+2)])
