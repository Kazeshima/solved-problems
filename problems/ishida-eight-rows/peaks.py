"""Independent finite checks for the eight largest distinct state counts.

Check a one-row deletion from each extremal leading block under all
orderings of the final offers. Count eligible sets by direct schedules
on one example. Verify the weight recursion, the three-row criterion
and all frequencies above the second distinct prefix score. Reproduce
the two extra Lean examples.
"""

import argparse
import sys
from collections import Counter
from itertools import combinations, permutations, product
from math import comb, factorial
from pathlib import Path

import examples
from reference import explore


def prefix_orders():
    """Best to worst, including all orders among third bidders."""
    for x, v in product(permutations((4, 5, 6)), permutations((0, 1))):
        for rest, middle in product(permutations((x[-1], v[-1])), permutations((2, 3))):
            for a, b, c in product(permutations((4, 5, 6)), permutations((0, 1)),
                                   permutations((2, 3, 7))):
                yield (a + (7, 0, 1, 2, 3), b + middle + (4, 5, 6, 7),
                       c + x[:2] + (v[0],) + rest)


def deletion(words):
    count = 0
    prefix = [w[:3] for w in words]
    for order in prefix_orders():
        priority = [tuple(-line.index(p) for p in range(8)) for line in order]
        q, partner = examples.run(prefix, priority, [3] * 8)
        assert q == [3] * 8
        residual = {i for i in range(8) if partner[i] is None}
        assert len(residual) == 5
        weights = Counter()
        for row in range(8):
            caps = [3] * 8
            caps[row] = 0
            q, partner = examples.run(prefix, priority, caps)
            assert q == caps
            left = {i for i in range(8) if partner[i] is None and i != row}
            assert left < residual and len(left) == 4
            missing, = residual - left
            weights[missing] += 3
        marked = {order[0][2], order[2][2]}
        assert marked < residual
        assert weights == {p: 3 if p in marked else 6 for p in residual}
        count += 1
    assert count == 3456
    print("Optimal prefixes in one orientation", count, "single deletions", 8 * count)


def all_subsets(e):
    for k in range(len(e) + 1):
        for subset in combinations(e, k):
            yield frozenset(subset)


def shift(w, order):
    """Sum over actual nonempty supports. Remove each first winner."""
    result = Counter()
    for active, mult in w.items():
        for support in all_subsets(active):
            if support:
                p = min(support, key=order.index)
                result[support - {p}] += mult
    e = frozenset(order)
    best = order[0]
    rest = e - {best}
    assert result[rest] == w[e] == 1
    for p in rest:
        extra = w[e - {best}] + w[e] if p == order[1] else 0
        assert result[rest - {p}] == w[e - {p}] + w[e] + extra
    return result


def weight_check(words, scores):
    w = Counter()

    def visit(q, holds):
        eligible = frozenset(i for i, size in enumerate(q) if size == 3 and i not in holds)
        w[eligible] += 1

    explore([v[:3] for v in words], scores[:3], observe=visit)
    e = max(w, key=len)
    assert len(e) == 5 and set(w) == set(all_subsets(e))
    cheap = {x for x in e if w[e - {x}] == 3}
    assert len(cheap) == 2
    orders = favorable = 0
    pair_sums = Counter()
    for first in permutations(e):
        v = shift(w, first)
        for second in permutations(first[1:]):
            u = shift(v, second)
            f = frozenset(second[1:])
            minimal = {x for x in f if u[f - {x}] == 5}
            assert minimal == cheap.difference(first[:2], second[:2])
            favorable += comb(len(minimal), 2)
            for x, y in combinations(f, 2):
                size = u[f - {x}] + u[f - {y}]
                if size <= 15:
                    assert not {x, y}.intersection((first[1], second[1]))
                    assert {x, y}.intersection(cheap)
                    assert size == 16 - 3 * len({x, y}.intersection(cheap))
                pair_sums[size] += 1
            orders += 1
    assert (favorable, orders) == (144, 2880)
    assert {s: n for s, n in pair_sums.items() if s <= 15} == {10: 144, 13: 864}
    assert sum(pair_sums.values()) == 3 * orders
    print("Prefix states", sum(w.values()), "favourable orders", favorable, "of", orders)
    return pair_sums


def criterion(words, scores):
    groups = Counter(w[0] for w in words)
    if len(groups) != 2:
        return False
    a, b = sorted(groups, key=groups.get, reverse=True)
    if any(set(w[:2]) != {a, b} for w in words):
        return False
    x, y = sorted((i for i, w in enumerate(words) if w[0] == a),
                  key=scores[a].__getitem__, reverse=True)
    z = next(i for i, w in enumerate(words) if w[0] == b)
    return scores[a][z] > scores[a][x] and scores[b][y] > scores[b][z]


def three_rows():
    count = favorable = universal = 0
    losses = Counter()
    for profile in product(permutations(range(3)), repeat=6):
        words, scores = profile[:3], profile[3:]
        _, _, levels = explore(words, scores)
        n = sum(levels)
        assert n <= 15
        crossing = sum(x[0] != y[0] for x, y in combinations(words, 2))
        if crossing:
            assert n + crossing <= 15
            assert (n == 13) == criterion(words, scores)
            if words[0][0] == words[1][0]:
                favorable += int(n == 13)
                losses[15 - n] += 1
            if crossing == 3:
                assert n == 8
        else:
            universal += int(n == 15)
        count += 1
    assert (count, favorable, universal) == (46656, 216, 2592)
    assert losses == {d: 216 * m for d, m in enumerate((1, 5, 18, 24), 2)}
    print("Three-row markets", count, "specified pair", favorable, "maximum", universal)
    return losses


def labelled(pair_sums, losses):
    highest = (8 * 7 * 6 * factorial(8) * 48 * 6 * 2 * 6 * factorial(8)**5
               * factorial(5)**3 * 1 * 2 * 6 * 24 * 120)
    numerator = highest * 144 * 216
    denominator = 2880 * 2592
    assert numerator % denominator == 0
    third = numerator // denominator
    assert third * 240 == highest
    print("Labelled frequencies", highest, highest, third)
    ratios = Counter({0: 240, 1: 240})
    for s, count in pair_sums.items():
        for gap, freq in losses.items():
            n = count * freq * 240
            if s + gap < 18:
                assert n % denominator == 0
                ratios[s + gap] += n // denominator
    assert ratios == {0: 240, 1: 240, 12: 1, 13: 5, 14: 18, 15: 30, 16: 30, 17: 108}
    print("Scores above 35746 in units of L/240",
          *(f"{35764 - i}={ratios[i]}" for i in sorted(ratios)))


def examples_source(words, scores):
    result = examples.HEADER.replace(
        "Generated by examples.py from conditional.tsv.",
        "Generated by peaks.py by modifying the 44 example.")
    alternate = words.copy()
    alternate[0] = alternate[0][:6] + (7, 6)
    third = words.copy()
    third[0] = third[0][:5] + (6, 5, 7)
    high = scores.copy()
    high[3:6] = examples.columns("01264753 60172345 71234560")
    for title, total, rows, priority in (("GapOne", 35763, alternate, scores),
                                         ("GapTwelve", 35752, third, high)):
        assert all(sorted(w) == list(range(8)) for w in rows + priority)
        _, _, levels = explore(rows, priority)
        assert sum(levels) == total
        print("Example", total, "levels", *levels)
        result += examples.section(title, total, rows, priority, levels, sizes="44") + "\n"
    return result + "end EightRows\n"


def main():
    if not __debug__:
        sys.exit("Use normal Python assertions for verification.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, help="Write Lean source instead of checking it")
    args = parser.parse_args()
    base = Path(__file__).parent
    records = list(examples.read(base))
    (words, scores), = [(w, s) for part, _, w, s in records if part == "44"]
    table = (base / "peaks.tsv").read_text(encoding="ascii").splitlines()
    upper = [tuple(map(int, row.split())) for row in table]
    assert upper == sorted(upper) and upper[-2:] == [(35746, 96), (35764, 96)]
    deletion(words)
    labelled(weight_check(words, scores), three_rows())
    source = examples_source(words, scores)
    if args.out:
        args.out.write_bytes(source.encode("utf-8"))
    else:
        expected = base / "EightRows" / "GapExamples.lean"
        assert expected.read_text(encoding="utf-8") == source
        print("Gap examples reproduced exactly")


if __name__ == "__main__":
    main()
