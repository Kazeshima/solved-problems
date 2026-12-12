"""Alternative enumerations for the two-initial reductions.

A row is (home, second, third). None in position three denotes a
second outside receiver. The oracle enumerates residual supports by
ternary statuses and counts moves by their possible chronological
orders. The projection check enumerates the additional visitor sets
directly. These alternative counts do not use the main reductions.
The driver repeats the initial filtering to compare the values on
every branch where the main proof calls these functions.
"""

from functools import cache
from itertools import combinations, permutations, product


def unpack(shape):
    rows = []
    for c, group in enumerate(shape, 2):
        for i, count in enumerate(group):
            a = int(i >= 3)
            b = 1 - a
            row = ((a, b, c), (a, c, b), (a, c, None))[i % 3]
            rows.extend([row] * count)
    return tuple(rows)


def subsets(items):
    items = tuple(items)
    for k in range(len(items) + 1):
        yield from combinations(items, k)


@cache
def residual(rows):
    if not rows:
        return 1
    groups = sorted({w[1] for w in rows})
    if len(groups) > 2:
        return 0
    rows_in = {g: tuple(i for i, w in enumerate(rows) if w[1] == g) for g in groups}
    if len(groups) == 1:
        # Only a common second of type X gives known, possibly
        # different third choices. Otherwise allow any third subset.
        fixed = groups[0] < 2
        return max(sum(1 for moved in subsets(range(len(rows))) if p not in moved
                       and (not fixed or len({rows[i][2] for i in moved}) <= 1))
                   for p in range(len(rows)))

    def allowed(w):
        opposite = groups[1 - groups.index(w[1])]
        return w[2] == opposite or (w[2] is None and opposite >= 2)

    willing = [i for i, w in enumerate(rows) if allowed(w)]
    best = 0
    for winners in product(*(rows_in[g] for g in groups)):
        # Once the opposite group has moved, allow even the original
        # winner to advance. No earlier move by that winner is possible.
        states = {frozenset()}
        stack = list(states)
        while stack:
            moved = stack.pop()
            for i in willing:
                if i in moved:
                    continue
                if i in winners and all(rows[j][1] == rows[i][1] for j in moved):
                    continue
                new = moved | {i}
                if new not in states:
                    states.add(new)
                    stack.append(new)
        best = max(best, len(states))
    return best


@cache
def one_side(rows):
    totals = {}
    for pool in subsets(range(len(rows))):
        value = 0
        # 0 absent, 1 first only, 2 also making a second offer.
        for status in product(range(3), repeat=len(pool)):
            active = tuple(rows[i] for i, flag in zip(pool, status) if flag == 2)
            value += residual(active)
        totals[frozenset(pool)] = value
    best = 0
    for order in permutations(range(len(rows))):
        # Go from weakest to strongest, allowing the new row as winner.
        pool = frozenset()
        total = 1
        for p in order:
            total += totals[pool]
            pool = pool | {p}
        best = max(best, total)
    return best


def single_bound(shape):
    rows = unpack(shape)
    return sum(one_side(tuple(w for w in rows if w[0] == side)) for side in (0, 1)) - 1


def projection(shape):
    rows = unpack(shape)
    home = [w[0] for w in rows]
    colour = [next(x for x in w if x is not None and x >= 2) for w in rows]
    cross = {i for i, w in enumerate(rows) if w[1] < 2}
    turn = {i for i, w in enumerate(rows) if i not in cross and w[2] is not None}

    @cache
    def extras(available, required):
        if required is None:
            return sum(1 for moved in subsets(available)
                       if len({colour[i] for i in moved}) <= 1)
        return sum(1 for moved in subsets(available)
                   if moved and all(colour[i] == required for i in moved))

    count = 0
    for subset in subsets(range(8)):
        if len(subset) < 2:
            continue
        fixed = frozenset(subset)
        width = sum(1 for positive in subsets(cross - fixed)
                    if len({home[i] for i in subset + positive}) == 2)
        if not width:
            continue
        for ret in subsets(turn & fixed):
            if len({colour[i] for i in ret}) > 1:
                continue
            required = colour[ret[0]] if ret else None
            optional = fixed.difference(ret)

            def owners(r):
                returning = [i for i in ret if home[i] != r]
                return returning or [i for i in optional if home[i] == r or i in cross]

            upper = max((extras(optional.difference((p, q)), required)
                         for p in owners(0) for q in owners(1) if p != q), default=0)
            count += width * upper
    return count


def multiset_total():
    """Coefficients of the generating series counting colour multisets
    by the two home counts and the number of colours."""
    from math import comb

    totals = {(0, 0, 0): 1}
    for size in range(1, 9):
        for a in range(size + 1):
            b = size - a
            variety = comb(a + 2, 2) * comb(b + 2, 2)
            step = totals.copy()
            for (p, q, j), count in totals.items():
                for m in range(1, min((8 - p - q) // size, 6 - j) + 1):
                    key = p + m * a, q + m * b, j + m
                    step[key] = step.get(key, 0) + count * comb(variety + m - 1, m)
            totals = step
    return {k: v for k, v in totals.items() if k[0] + k[1] == 8}


def check_colours(tables, shape):
    """Build the merged words directly for each choice of colours."""
    types = ("1", "12", "13", "123", "132"), ("2", "23", "21", "231", "213")
    rows = unpack(shape)
    groups = tuple(sum(w[0] == home for w in rows) for home in (0, 1)) + (0,)
    table = tables.data[groups]

    def read(active):
        counts = [[0] * 5 for _ in range(2)]
        for row in rows:
            text = ""
            for r in row:
                if r is None or (r >= 2 and r not in active):
                    break
                text += "3" if r >= 2 else str(r + 1)
            home = row[0]
            counts[home][types[home].index(text)] += 1
        return table[tuple(counts[0]), tuple(counts[1]), (0,) * 5]

    all_colours = set(range(2, 2 + len(shape)))
    basic = min(read({c})[0] + sum(read({d})[1] for d in all_colours if d != c)
                for c in all_colours)
    assert basic == tables.colours(shape)
    best = basic
    for part in subsets(all_colours):
        if 0 < len(part) < len(shape):
            best = min(best, read(part)[0] + read(all_colours.difference(part))[1])
    assert best == tables.cuts(shape, basic)
    return best


def main():
    import argparse
    import sys
    from collections import Counter
    from pathlib import Path

    import cases
    from verify import Ranks, pair_precompute

    if not __debug__:
        sys.exit("Use normal Python assertions for verification.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rank", help="Path to the compiled rank executable")
    args = parser.parse_args()
    base = Path(__file__).parent
    tables = cases.Tables(base)
    ranks = pair_precompute(Ranks(args.rank))
    patterns = cases.multisets(8)
    assert len(set(patterns)) == len(patterns)
    totals = Counter()
    secondary = projected = 0
    for shape in patterns:
        assert all(len(q) == 6 and min(q) >= 0 and sum(q) for q in shape)
        assert tuple(sorted(shape, key=lambda x: (sum(x), x), reverse=True)) == shape
        a = sum(sum(q[:3]) for q in shape)
        b = sum(sum(q[3:]) for q in shape)
        totals[a, b, len(shape)] += 1
        if not (a >= b > 0):
            continue
        p = cases.totals(shape)
        if p[0] + p[3] == 8 or (len(shape) == 1 and p[2] + p[5] == 0):
            continue
        high = min(ranks[cases.named_key(p, q)] for q in shape)
        threshold = cases.threshold((a, b))
        if cases.singles((a, b)) + tables.colours(shape) + high < threshold:
            continue
        secondary += 1
        mixed = check_colours(tables, shape)
        alone = single_bound(shape)
        assert alone == cases.single_bound(shape), shape
        if alone + mixed + high < threshold:
            continue
        projected += 1
        assert projection(shape) == cases.projected_mixed(shape), shape
    assert totals == multiset_total()
    print("Colour patterns", len(patterns), "match the generating series")
    print("Direct single-group and colour-cut checks", secondary)
    print("Direct projection checks", projected)


if __name__ == "__main__":
    main()
