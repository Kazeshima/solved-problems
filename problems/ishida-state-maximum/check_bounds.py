"""Independent exact arithmetic for Sections 25–30. Python standard library."""

import csv
from fractions import Fraction as Q
from itertools import combinations_with_replacement, permutations, product
from math import comb, factorial, prod

from check_counts import leading_pair, run, grids

BELL = [1]
for n in range(14):
    BELL.append(sum(comb(n, i) * BELL[i] for i in range(n+1)))


def layers(n):
    return [sum(comb(n, h+j) * h**(n-h-j) for j in range(n-h+1)) for h in range(n+1)]


def deletion():
    """Check all admissible integer spectra, independent of the vertex proof."""
    assert layers(8) == [1, 255, 5281, 21067, 21985, 7741, 1057, 57, 1]
    totals = []
    spectra = 0
    for h in range(9):
        t = 8 - h

        def coefficient(j):
            m = t - j
            return 200 * h**m - (121*m*h**(m-1) if m else 0)

        if h >= 3:
            assert all(coefficient(j) >= 200 - 121*(t-j) for j in range(t+1))
            assert all(coefficient(j) >= 0 for j in range(1, t+1))
            totals.append(sum(coefficient(j)*comb(8, h+j) for j in range(t+1)))
        else:
            assert 121*(t-1) >= 200*(h+1)
            totals.append((200 - 121*t) * comb(8, h))
        for q in combinations_with_replacement(range(1, h+2), t):
            p = prod(q)
            d = sum(p // x for x in q)
            u = q.count(h + 1)
            bound = (sum(comb(u, j)*coefficient(j) for j in range(u+1))
                     if h >= 3 else 200 - 121*t)
            assert 200*p - 121*d <= bound
            spectra += 1
    assert totals == [-768, -5176, -14728, 350112, 1875360, 1005152, 169776, 10432, 200]
    total = sum(totals) + 121*8*6037
    assert total == 9234176 and total // 200 == 46170
    print(f"Checked {spectra} spectra. Unrestricted size 8 upper bound {total // 200:,}.")


def exp_enclosure(x):
    degree = 14
    lower = sum(x**j / factorial(j) for j in range(degree+1))
    first = x**(degree+1) / factorial(degree+1)
    assert 0 < x < degree + 2
    return lower, lower + first / (1 - x / (degree+2))


def suffix():
    c = {5: Q(26, 4), 6: Q(214, 5), 7: Q(1897, 6)}
    for k in (5, 6, 7):
        d = k - 3
        r = sum(comb(k-2, s-2)*c[s] / d**(s-2) for s in range(5, k+1))
        assert r < 1 + Q(k-2, d)
        print(f"Suffix size {k}, d = {d}, R = {r}, capacity {1 + Q(k-2, d)}.")

    d, k = 5, 8
    c = {5: Q(21, 4), 6: Q(28), 7: Q(235), 8: Q(25023, 7)}
    excess = {5: Q(5, 3), 6: Q(51, 4), 7: Q(487, 5)}
    single = {5: 229, 6: 1068, 7: 6037}
    maximum = {5: 232, 6: 1091, 7: 6037, 8: 46170}
    for s in (5, 6, 7):
        assert maximum[s] - BELL[s+1] <= 2*(s-2)*c[s]
        assert leading_pair(s-1, 1) - BELL[s+1] <= (s-1)*c[s]
        assert single[s] - BELL[s+1] == (s-1)*c[s] + (s-2)*excess[s]
    assert [leading_pair(s-1, 1) for s in (5, 6, 7)] == [224, 1017, 4948]
    r = sum(comb(k-2, s-2)*c[s] / d**(s-2) for s in c)
    v = sum(comb(k-3, s-3)*excess[s] / d**(s-3) for s in excess)
    assert r < 1 + Q(k-2, d) and v < Q(247, 100) < 1 + Q(2*(k-3), d)
    print(f"Suffix size 8, d = 5, R = {r}, extra test {v}.")

    x = Q(3, 5)
    zmin, zmax = Q(18221, 10000), Q(18222, 10000)
    assert zmin < exp_enclosure(x)[0] < exp_enclosure(x)[1] < zmax
    wmax = Q(5438, 1000)
    assert x*(1+zmax) == Q(169332, 100000)
    assert exp_enclosure(x*(1+zmax))[1] < wmax
    fmax = (wmax*((1+x)*zmax*(zmax-1)-1)+zmax) / (zmin-1)**2
    assert (1+x)*zmin*(zmin-1) > 1
    fs = [sum(layers(i)) for i in range(9)]
    assert fs == [1, 2, 5, 16, 63, 291, 1528, 8940, 57445]
    gamma = [0]*5 + [maximum[i]-BELL[i+1] for i in range(5, 9)]
    bound = fmax/x - sum((fs[i] - gamma[i])*x**(i-2)/factorial(i-1) for i in range(1, 9))
    assert bound < Q(149, 100) < 1 + x
    print("R < 1.49 at x = 3/5 using the exponential series bound.")


def counterexamples():
    gains = []
    for k in range(5, 9):
        d = k - 4
        gain = sum(comb(k-1, j)*d**(k-1-j)*(BELL[j+1]+1-2**(j+1)) for j in range(k))
        gains.append(gain)
        n = k + d
        ordinary = tuple(range(n))
        changed = tuple(range(d)) + (d+1, d) + tuple(range(d+2, n))
        ask = [ordinary]*n
        keep = [tuple(reversed(range(n))) for _ in range(n)]
        baseline = sum(map(prod, grids(ask, keep)))
        assert baseline == BELL[n+1]
        ask[d] = changed
        keep[d] = tuple(n if p == d else p for p in range(n))
        keep[d+1] = tuple(0 if p == d else p+1 for p in range(n))
        assert sum(map(prod, grids(ask, keep))) - baseline == gain
    assert gains == [5, 110, 2217, 47285]
    print(f"Counterexample gains checked from actual preference lists: {gains}.")


def eight_table():
    with open("eight.tsv", newline="", encoding="utf-8") as file:
        data = [list(map(int, row.values())) for row in csv.DictReader(file, delimiter="\t")]
    assert len(data) == 10 and sum(row[3] for row in data) == 194394240
    assert max(row[4] for row in data) == 35764
    assert [(a, b, c, ties) for a, b, c, _, value, ties in data if value == 35764] == [(4, 4, 0, 96)]
    for a, b, c, profiles, _, _ in data:
        first = [0]*a + [1]*b + [2]*c
        count = 0
        for bits in product(range(2), repeat=8):
            second = [(x+1+bit) % 3 for x, bit in zip(first, bits)]
            count += prod(factorial(f+second.count(r)) // factorial(f)
                          for r, f in enumerate((a, b, c)))
        assert count == profiles

    ask = [(0, 2, 1)]*2 + [(0, 1, 2)]*2 + [(1, 2, 0)]*3 + [(1, 0, 2)]
    caps = [[3 * ((s >> p) & 1) for p in range(8)] for s in range(256)]

    def weight(priority, test_all=False):
        scores = [tuple(8-row.index(p) for p in range(8)) for row in priority]
        trials = [run(ask, scores, cap)[0] for cap in caps]
        if test_all:
            assert trials[-1] == (3,) * 8
        return sum(BELL[max(0, k.bit_count()-3)+1]
                   * prod(trials[k | (1 << p)][p] for p in range(8) if not ((k >> p) & 1))
                   for k in range(256))

    normalized = set()
    demotions = best = 0
    for ij in permutations((4, 5, 6)):
        for v in permutations((0, 1)):
            for final in permutations((ij[2], v[1])):
                for b in permutations((2, 3)):
                    priority = ((4, 5, 6, 7, 0, 1, 2, 3), (0, 1) + b + (4, 5, 6, 7),
                                (2, 3, 7) + ij[:2] + (v[0],) + final)
                    assert weight(priority, True) == 35764
                    normalized.add(priority)
                    for p in range(8):
                        r = ask[p][2]
                        row = list(priority[r])
                        row.remove(p)
                        row.insert((3, 2, 3)[r], p)
                        altered = list(priority)
                        altered[r] = tuple(row)
                        best = max(best, weight(altered))
                        demotions += 1
    assert len(normalized) == 48 and demotions == 384 and best < 35764
    print(f"Size 8 common triple, 48 optima per orientation. {demotions} demotions at most {best}.")
    labels = (8*7*6*factorial(8)*48*6*2*6*factorial(8)**5*factorial(5)**3
              * prod(factorial(i) for i in range(1, 6)))
    print(f"Size 8 has {labels:,} labelled common-triple maxima.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that all assertions are active.")
    deletion()
    suffix()
    counterexamples()
    eight_table()
