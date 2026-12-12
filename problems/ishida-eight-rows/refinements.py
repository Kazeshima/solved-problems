"""Check the enumeration and interpretation of visible words.

This is a slower oracle built from individual rows. Check every
three-initial low bound, every one-colour collapse used in the
two-initial search, and the complete four-initial maximization.
For every four-name refinement, verify admissibility and uniqueness
and compare its size with a multiset count.

This file reads numerical maxima from the same three cap tables.
The two Rust history searches independently verify those inputs.
"""

import argparse
import sys
from collections import Counter
from functools import cache
from itertools import combinations, permutations, product, takewhile
from math import comb, prod
from pathlib import Path

import cases
from branches import unpack
from verify import Ranks, pair_precompute

# Receiver labels here start at zero. These are the three directions
# of the table read as explicit words.
TYPES = (("0", "01", "02", "012", "021"),
         ("1", "12", "10", "120", "102"),
         ("2", "20", "21", "201", "210"))
TYPES = tuple(tuple(tuple(map(int, s)) for s in group) for group in TYPES)


def letters(text):
    return tuple(sorted(tuple(r + 1 for r in w) for w in text))


def read_key(words):
    counts = [[0] * 5 for _ in range(3)]
    for w in words:
        counts[w[0]][TYPES[w[0]].index(w)] += 1
    return tuple(tuple(a) for a in counts)


def three_low(tables, groups, key):
    rows = [w for g, counts in enumerate(key)
            for w, m in zip(TYPES[g], counts) for _ in range(m)]
    assert read_key(rows) == key and letters(rows) == cases.words3(key)
    value = cases.singles(groups) + tables.data[groups][key][0]
    for i, j in combinations(range(3), 2):
        table = tables.data[groups[i], groups[j], 0]
        selected = [w for w in rows if w[0] in (i, j)]

        def visible(external):
            # External means that the permitted outsider is outside
            # the three initials. If the second letter is unknown,
            # it is external and may be followed by the other initial.
            words = []
            for w in selected:
                opponent = j if w[0] == i else i
                if len(w) < 3:
                    w += (3,)
                if len(w) == 2:
                    w += (opponent,)
                named = (i, j, 3 if external else 3 - i - j)
                words.append(tuple(named.index(r) for r in takewhile(named.__contains__, w)))
            return table[read_key(words)]

        own, own_used = visible(False)
        ext, ext_used = visible(True)
        merged = []
        for w in selected:
            first = (i, j).index(w[0])
            opposite = (i, j)[1 - first]
            merged.append((first, 1 - first, 2) if w[1:2] == (opposite,)
                          else (first, 2, 1 - first))
        unrestricted = table[read_key(merged)][0]
        value += min(own + ext_used, ext + own_used, unrestricted)
    assert value == tables.triple_low(groups, key)
    return value


def check_extensions(key, initial):
    """Recover the old word from a proposed extension and count all
    distinct possibilities, independently of the extension algorithm."""
    if initial == 3:
        expected = 1
        unused = 1
        old = cases.words3(key)
        for word, m in Counter(old).items():
            # Either no 4, or 4 followed by an ordered subset of
            # respectively 2, 1, 0 remaining old names.
            count = {1: 6, 2: 3, 3: 2}[len(word)]
            expected *= comb(count + m - 1, m)
            if len(word) == 3:
                unused *= m + 1
        expected -= unused
        expansions = cases.completions3(key)

        def recover(row):
            return row[:row.index(4)] if 4 in row else row

    else:
        xy = prod((q[k] + 1) for q in key[:2] for k in (0, 1, 3, 4))
        z = prod(comb(q[k] + 2, 2) for q in key[:2] for k in (2, 5))
        expected = xy * (z - int(len(key) == 1))

        def recover(row):
            # A row entering an unnamed colour is truncated at its
            # first outsider. Keep two letters of a named Z, or
            # all three of a named X or Y.
            w = tuple(takewhile(lambda r: r is not None and r <= 4, row))
            if len(w) < 3 or (w[1] > 2 and w[2] > 2):
                return w[:2]
            return w[:3]

        raw = unpack(key)
        old = tuple(sorted(recover(tuple(None if x is None else x + 1 for x in w))
                           for w in raw))
        expansions = cases.completions2(key)

    seen = set()
    for words in expansions:
        assert len(words) == 8 and tuple(sorted(words)) == words
        assert words not in seen
        seen.add(words)
        assert all(w and set(w) <= {1, 2, 3, 4} and len(set(w)) == len(w) for w in words)
        assert any(4 in w[:3] for w in words)
        assert tuple(sorted(map(recover, words))) == old, (initial, key, words)
    assert len(seen) == expected, (key, initial, len(seen), expected)
    return expected


def three(tables, rank):
    total = refined = queries = 0
    for part, table in tables.data.items():
        if sum(part) != 8 or not part[2]:
            continue
        high = rank.run(3, [cases.words3(k) for k in table])
        for key, value in zip(table, high):
            total += 1
            if value + three_low(tables, part, key) >= cases.threshold(part):
                refined += 1
                queries += check_extensions(key, 3)
    print("Three initials, low bounds", total, "refined", refined, "extensions", queries)


def two(tables, rank):
    total = refined = queries = 0
    ranks = pair_precompute(rank)
    for shape in cases.multisets(8):
        rows = unpack(shape)
        a = sum(w[0] == 0 for w in rows)
        groups = a, 8 - a
        if not (4 <= a <= 7) or all(w[1] < 2 for w in rows):
            continue
        if len(shape) == 1 and all(w[2] is not None for w in rows):
            continue
        table = tables.data[groups + (0,)]
        high = []
        low = []
        for r, group in enumerate(shape, 2):
            names = (0, 1, r)
            words = [tuple(names.index(v) for v in takewhile(names.__contains__, w)) for w in rows]
            key = read_key(words)
            assert key == cases.named_key(cases.totals(shape), group)
            high.append(ranks[key])
            low.append(table[key])
            total += 1
        mixed = min(v + sum(delta for j, (_, delta) in enumerate(low) if j != i)
                    for i, (v, _) in enumerate(low))
        assert mixed == tables.colours(shape)
        best = min(high)
        threshold = cases.threshold(groups)
        if cases.singles(groups) + mixed + best < threshold:
            continue
        alone = cases.single_bound(shape)
        if alone + tables.cuts(shape, mixed) + best < threshold:
            continue
        if alone + cases.projected_mixed(shape) + best < threshold:
            continue
        refined += 1
        queries += check_extensions(shape, 2)
    print("Two initials, named collapses", total, "refined", refined, "extensions", queries)


@cache
def four_options(i, n):
    # Enumerate weakly increasing indices by choosing n strictly
    # increasing indices, then subtracting their positions.
    words = [(i,) + w for w in permutations((j for j in range(4) if j != i), 2)]
    return [tuple(words[j - k] for k, j in enumerate(ix))
            for ix in combinations(range(n + 5), n)]


def four(tables):
    @cache
    def pair(a, b, same, other):
        # The number actually deviating can be higher than the
        # minimum. Enumerate only fully extended words as in §8.
        table = tables.data[a, b, 0]
        options = [v for (x, y, _), (v, _) in table.items()
                   if not any(x[:3] + y[:3]) and x[3] <= same and y[4] <= other]
        return max(options)

    @cache
    def component(names, selection):
        if len(names) == 2:
            i, j = names
            x, y = selection
            return pair(len(x), len(y), sum(w[1] == j for w in x),
                        sum(w[1] == i for w in y))
        words = [tuple(names.index(r) for r in takewhile(names.__contains__, w))
                 for block in selection for w in block]
        return tables.data[tuple(map(len, selection))][read_key(words)][0]

    for part in ((2, 2, 2, 2), (3, 2, 2, 1), (3, 3, 1, 1), (4, 2, 1, 1), (5, 1, 1, 1)):
        blocks = [four_options(i, n) for i, n in enumerate(part)]
        groups = [g for k in (2, 3) for g in combinations(range(4), k)]
        highest = 0
        count = 0
        for selection in product(*blocks):
            add = sum(component(g, tuple(selection[i] for i in g)) for g in groups)
            highest = max(add, highest)
            count += 1
        best = cases.singles(part) + highest
        assert (count, best) == tables.four(part)
        print("Four initials", part, "options", count, "low", best)
        component.cache_clear()


def main():
    if not __debug__:
        sys.exit("Use normal Python assertions for verification.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rank", help="Path to the compiled rank executable")
    args = parser.parse_args()
    base = Path(__file__).parent
    tables = cases.Tables(base)
    rank = Ranks(args.rank)
    four(tables)
    three(tables, rank)
    two(tables, rank)


if __name__ == "__main__":
    main()
