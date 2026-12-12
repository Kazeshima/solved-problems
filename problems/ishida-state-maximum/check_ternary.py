"""Cross-check the three-receiver certificate using capped grids.

Python 3.10+, standard library. The Rust verifier follows all schedules.
Here we fix multiplicities of the six possible lists. We vary first-offer
priority as well as second-offer priority. No schedule is enumerated.
"""

from itertools import permutations, product
from pathlib import Path


def partitions(n, top=None, slots=3):
    """Weakly decreasing positive parts, padded with trailing zeros."""
    if not slots:
        if n == 0:
            yield ()
        return
    for first in range(min(n, top if top is not None else n) + 1):
        for rest in partitions(n - first, first, slots - 1):
            yield (first,) + rest


def orders(groups, reverse):
    """Within each initial group, put identical list types together."""
    return tuple(
        (r, (r + 1 + (j < rev)) % 3, (r + 2 - (j < rev)) % 3)
        for r, (size, rev) in enumerate(zip(groups, reverse))
        for j in range(size)
    )


def priorities(lists, r):
    # All third proposals outrank first and second proposals. List
    # only first and second proposers, best first. For identical lists,
    # choose labels in the order of the initial receiver's preference.
    bidders = tuple(p for p, row in enumerate(lists) if row[2] != r)
    identical = [(i, i + 1) for i in range(len(lists) - 1)
                 if lists[i][0] == r and lists[i] == lists[i + 1]]
    for order in permutations(bidders):
        if all(order.index(i) < order.index(j) for i, j in identical):
            yield tuple((p, lists[p][0] == r) for p in order)


class CappedGrids:
    """One integer bit per sender subset, bit number K for subset K."""

    def __init__(self, lists):
        self.n = n = len(lists)
        self.lists = lists
        self.members = [sum(1 << s for s in range(1 << n) if (s >> p) & 1)
                        for p in range(n)]
        groups = [tuple(p for p, row in enumerate(lists) if row[0] == r)
                  for r in sorted(set(row[0] for row in lists))]
        self.third = [tuple(p for p, row in enumerate(lists) if row[2] == r)
                      for r in range(3)]
        self.cells = []
        for k in range(1 << n):
            factors = []
            for group in groups:
                free = [(p, 1 << (k | (1 << p))) for p in group if not ((k >> p) & 1)]
                if free:
                    factors.append((len(free) == len(group), free))
            self.cells.append(factors)

    def count(self, rankings, caps):
        # For each possible restricted proposer set, compute its stopped
        # run by closing under all currently enabled events. Every cap
        # used in this verifier is at least one.
        n = self.n
        first = self.members
        second = third = [0] * n
        while True:
            new_second = [0] * n
            new_third = [0] * n
            for top, ranking in zip(self.third, rankings):
                better = 0
                for p in top:
                    better |= third[p]
                for p, initial in ranking:
                    if initial:
                        if caps[p] >= 2:
                            new_second[p] = first[p] & better
                        better |= first[p]
                    else:
                        if caps[p] >= 3:
                            new_third[p] = second[p] & better
                        better |= second[p]
            if new_second == second and new_third == third:
                break
            second, third = new_second, new_third

        # A group missing from K must have at least one nonzero free
        # counter. Exclude its all-zero vector. This is the only use
        # of the requirement that every initial group be represented.
        total = 0
        for factors in self.cells:
            contribution = 1
            for absent, free in factors:
                choices = 1
                for p, bit in free:
                    if second[p] & bit:
                        choices *= 3 if third[p] & bit else 2
                contribution *= choices - absent
                if not contribution:
                    break
            total += contribution
        return total

    def single_cut(self, rankings, allowed):
        caps = tuple(3 if (allowed >> p) & 1 else row.index(2)
                     for p, row in enumerate(self.lists))
        return self.count(rankings, caps)


def block(groups):
    n = sum(groups)
    a, b, c = groups
    table = {}
    for reverse in product(*(range(g + 1) for g in groups)):
        lists = orders(groups, reverse)
        cuts = tuple(p for p, row in enumerate(lists) if row[1] == 2)
        x = sum(p < a for p in cuts) if c == 0 else 0
        y = sum(p >= a for p in cuts) if c == 0 else 0
        stats = table.setdefault(groups + (x, y), [0, 0, 0, 0])
        engine = CappedGrids(lists)
        full = (3,) * n
        for ranks in product(*(priorities(lists, r) for r in range(3))):
            total = engine.count(ranks, full)
            stats[0] += 1
            stats[1] = max(stats[1], total)
            # Counts can only fall when rows are shortened. Skip
            # refinements if even the unshortened count cannot improve.
            if n == 6 and c == 0 and total > stats[2]:
                for p in cuts:
                    caps = full[:p] + (2,) + full[p + 1:]
                    stats[2] = max(stats[2], engine.count(ranks, caps))
            if (a, b, x, y) == (3, 3, 1, 1) and total > stats[3]:
                both = engine.single_cut(ranks, 0)
                all_rows = (1 << n) - 1
                for side in range(1, 1 << (n - 1)):
                    accepted = (engine.single_cut(ranks, side)
                                + engine.single_cut(ranks, all_rows ^ side) - both)
                    stats[3] = max(stats[3], accepted)
    return table


def main():
    if not __debug__:
        raise SystemExit("Run without -O so that all checks are active.")
    lines = Path("ternary.tsv").read_text(encoding="utf-8").splitlines()
    expected = {}
    for line in lines[1:]:
        row = tuple(map(int, line.split()))
        assert len(row) == 9 and row[:5] not in expected
        expected[row[:5]] = list(row[5:])
    actual = {}
    for n in range(2, 7):
        for groups in partitions(n):
            if not groups[1]:
                continue
            result = block(groups)
            for key, values in result.items():
                assert values == expected.get(key), (key, values, expected.get(key))
            actual.update(result)
            count = sum(row[0] for row in result.values())
            print(f"{groups} verified {count:,} profiles", flush=True)
    assert actual == expected
    count = sum(row[0] for row in actual.values())
    print(f"Capped grids verified {len(actual)} rows and {count:,} profiles.")


if __name__ == "__main__":
    main()
