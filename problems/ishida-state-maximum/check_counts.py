"""Arithmetic of the upper bounds through seven and witness checks through eight.

Run in this directory with Python 3.10+ and assertions enabled. Both
verify_ternary.rs and check_ternary.py independently regenerate ternary.tsv.
This program checks the subsequent case arithmetic and actual DA profiles.
"""

from collections import Counter
from itertools import combinations, permutations, product
from math import comb, factorial, prod
from pathlib import Path


M = (1, 2, 5, 15, 52, 232, 1091)


def partitions(n, top=None):
    if n == 0:
        yield ()
    for v in range(1, min(n, top or n) + 1):
        for rest in partitions(n - v, v):
            yield (v,) + rest


def series(k):
    return 1 + sum(comb(k, s) * M[s - 1] for s in range(1, k + 1))


def cross(a, b):
    # All positive-support histories when the same initial pair occurs
    # in every row. Each feasible prefix with j eligible rows leaves at
    # most M[j] ways to continue.
    return sum((comb(a + b, j + 2) - comb(a - 1, j + 2) - comb(b - 1, j + 2)) * M[j]
               for j in range(a + b - 1))


def leading_pair(a, b):
    return series(a) + series(b) - 1 + sum(
        comb(a, i) * comb(b, j) * cross(i, j)
        for i in range(1, a + 1) for j in range(1, b + 1)
    )


def five_mixed(a, b, x, y):
    """x and y rows in the groups skip the opposing receiver at step 2."""
    n = a + b
    split = set(range(x)) | set(range(a, a + y))
    terms = [1] + [0] * n
    for k in range(1, n + 1):
        for support in combinations(range(n), k):
            i = sum(p < a for p in support)
            j = k - i
            bad = len(split.intersection(support))
            if not (i and j):
                bound = M[k - 1]
            elif bad == 0:
                bound = cross(i, j)
            elif k == 2:
                bound = 1
            elif k == 3:
                bound = 4
            elif k == 4:
                bound = 16
            elif bad == 1:
                bound = 15 + (4 * 21 + 15) // 2 + 14 + 1
            else:
                bound = 8 + (5 * 21) // 2 + 16 + 1
            terms[k] += bound
    return sum(terms)


def load_table():
    table = {}
    for line in Path("ternary.tsv").read_text(encoding="utf-8").splitlines()[1:]:
        *key, profiles, bound, missing, split = map(int, line.split())
        assert tuple(key) not in table and len(key) == 5 and profiles > 0
        table[tuple(key)] = (bound, missing, split)
    assert len(table) == 99
    return table


def arithmetic():
    assert [series(n) for n in range(1, 8)] == [2, 5, 15, 52, 203, 906, 4557]
    pairs = {n: [leading_pair(n - b, b) for b in range(1, n // 2 + 1)]
             for n in range(2, 8)}
    assert pairs == {2: [4], 3: [13], 4: [52, 52], 5: [224, 232],
                     6: [1017, 1075, 1091], 7: [4948, 5231, 5347]}
    for a in (3, 4):
        b = 5 - a
        worst = max(five_mixed(a, b, x, y)
                    for x in range(a + 1) for y in range(b + 1) if x + y)
        assert worst < 232
        print(f"Size 5, mixed ({a},{b}) at most {worst}")

    table = load_table()
    one = [1, 2, 5, 15, 51, 187]
    # The single-group bound uses the two-occupied maxima below.
    assert one[5] == 1 + sum(comb(5, i + 1) * u
                             for i, u in enumerate([1, 2, 5, 14, 41]))
    high = 267 + 31 + 1
    assert high == 299

    def pair_cap(a, b, x=None, y=None):
        return max(table[a, b, 0, i, j][0]
                   for i in range(a + 1) for j in range(b + 1)
                   if (x is None or x == i) and (y is None or y == j))

    for parts in partitions(6):
        if len(parts) < 3:
            continue
        low = 1 + sum(one[a] - 1 for a in parts)
        low += sum(table[a, b, c, 0, 0][0] for a, b, c in combinations(parts, 3))
        if parts == (4, 1, 1):
            # At most four rows can choose one of the singleton groups
            # second. Each remaining row is counted in both deviations.
            low += 1 + max(pair_cap(4, 1, x) + pair_cap(4, 1, y)
                           for x in range(5) for y in range(5) if x + y >= 4)
        elif parts == (3, 2, 1):
            mix = max(pair_cap(3, 2, x, y) for x in range(4) for y in range(3) if x + y)
            low += max(mix + pair_cap(3, 1) + pair_cap(2, 1),
                       pair_cap(3, 2, 0, 0) + pair_cap(3, 1, 3) + pair_cap(2, 1, 2))
        else:
            low += sum(pair_cap(a, b) for a, b in combinations(parts, 2))
        assert low + high < M[6], (parts, low)
        print(f"Size 6, {parts} at most {low + high}")

    def v(x):
        return (24, 49)[x] if x < 2 else 54

    for a in (3, 4, 5):
        b = 6 - a
        singles = one[a] + one[b] - 1
        worst = 0
        for x in range(a + 1):
            for y in range(b + 1):
                if not x + y:
                    continue
                total, missing, split = table[a, b, 0, x, y]
                assert missing > 0
                worst = max(worst, singles + missing + high)
                # If b=1 one restricted run may contain only group A.
                # A spare 9 suffices in the sum of squares in that run.
                squares = 342 + v(x) + v(y) + 9 * (b == 1)
                last = 25 + int(x > 0) + int(y > 0)
                if (a, b, x, y) == (3, 3, 1, 1):
                    assert split == 762
                    worst = max(worst, singles + split + high)
                    squares -= 6 * (4**2 - 3**2)
                if (a, b, x, y) == (4, 2, 1, 0):
                    # Either a rank bound is missed (cost >= 3), or the
                    # five opposing rank-3 pairs differ by at least one.
                    squares -= min(3, 5)
                bound = singles + total + squares // 2 + last + 1
                worst = max(worst, bound)
        assert worst < M[6], (a, b, worst)
        print(f"Size 6, mixed ({a},{b}) at most {worst}")

    for n in (5, 6):
        a, b = 3, n - 3
        partitions_count = (1 + int(a != b)) * comb(n, a)
        count = (comb(n, 2) * partitions_count * (factorial(a) * factorial(b))**2
                 * factorial(n)**(n - 2) * factorial(n - 2)**2
                 * prod(factorial(j) for j in range(1, n - 1)))
        assert count == {5: 21499084800000, 6: 17332899271409664000000}[n]
        print(f"Size {n} has {count:,} labelled maximizers")


def check_seven(table):
    # At most two occupied receivers. The first term is the empty run.
    def two(parts):
        def one_group(a):
            return (3**a - 1) // 2

        def two_groups(a, b):
            return sum(comb(a, i) * comb(b, j) *
                       (2**(i+j) - 2**(i-1) - 2**(j-1) - 1)
                       for i in range(1, a + 1) for j in range(1, b + 1))

        return (1 + sum(one_group(a) for a in parts)
                + sum(two_groups(a, b) for a, b in combinations(parts, 2)))

    maxima = [max(two(parts) for parts in partitions(n)) for n in range(6)]
    assert maxima == [1, 2, 5, 14, 41, 138]
    single = [1] + [1 + sum(comb(n, k + 1) * maxima[k] for k in range(n))
                    for n in range(1, 7)]
    assert single == [1, 2, 5, 15, 51, 187, 731]

    def high(m):
        # Position-at-most-three guarantee in each restricted run.
        terms = [1]
        for k in range(5, 8):
            exponent = 8 - k
            total = 0
            for s in combinations(range(7), k):
                d = max(0, 3 - sum(p < m for p in s))
                total += d * 3**exponent + (k-1-d)*(k-1)**exponent + k**exponent
            terms.append(total // exponent)
        return sum(terms)

    assert [high(m) for m in range(8)] == [2320, 2556, 2792, 3028, 3200, 3274, 3274, 3274]

    # Maximize the joint pair bound over feasible numbers of second
    # offers towards each of the other two initial receivers.
    def other(a, b, c):
        def options(n):
            return [(i, j) for i in range(n + 1) for j in range(n - i + 1)]

        pair_total = max(
            table[a, b, 0, a-u, b-w][0] + table[a, c, 0, a-v, c-y][0]
            + table[b, c, 0, b-x, c-z][0]
            for (u, v), (w, x), (y, z) in product(options(a), options(b), options(c))
        )
        return single[a] + single[b] + single[c] - 2 + pair_total

    assert [other(*parts) for parts in [(5, 1, 1), (4, 2, 1), (3, 3, 1), (3, 2, 2)]] == [
        1389, 990, 948, 368
    ]

    def any_pair(a, b):
        return max(table[a, b, 0, x, y][0]
                   for x in range(a + 1) for y in range(b + 1))

    for parts in partitions(7):
        if len(parts) < 4:
            continue
        low = 1 + sum(single[a] - 1 for a in parts)
        low += sum(any_pair(a, b) for a, b in combinations(parts, 2))
        low += sum(table[a, b, c, 0, 0][0] for a, b, c in combinations(parts, 3))
        assert low + 3274 < 6037
        print(f"Size 7, {parts} at most {low + 3274}")


def run(ask, keep, caps):
    """One deterministic DA run with arbitrary row caps."""
    n = len(ask)
    q = [0] * n
    held = [None] * n
    pending = list(range(n))
    while pending:
        p = pending.pop()
        if q[p] == caps[p]:
            continue
        r = ask[p][q[p]]
        q[p] += 1
        old = held[r]
        if old is None or keep[r][p] > keep[r][old]:
            held[r] = p
            if old is not None:
                pending.append(old)
        else:
            pending.append(p)
    return tuple(q), tuple(held)


def grids(ask, keep):
    """Count all grids from the restricted trial counts."""
    n = len(ask)
    trials = [run(ask, keep, [n * ((s >> p) & 1) for p in range(n)])[0]
              for s in range(1 << n)]
    return [tuple(1 if (s >> p) & 1 else trials[s | (1 << p)][p] for p in range(n))
            for s in range(1 << n)]


def schedules(ask, keep, active=None):
    """Independent ordinary DA state search. Keys include the held offers."""
    n = len(ask)
    if active is None:
        active = range(n)
    todo = [((0,) * n, (None,) * n)]
    seen = set()
    supports = Counter()
    cells = Counter()
    while todo:
        q, held = todo.pop()
        if (q, held) in seen:
            continue
        seen.add((q, held))
        owner = sum(1 << p for p in held if p is not None)
        supports[sum(v > 0 for v in q)] += 1
        cells[owner] += 1
        for p in active:
            if (owner >> p) & 1:
                continue
            r = ask[p][q[p]]
            q2 = list(q)
            q2[p] += 1
            old = held[r]
            h2 = list(held)
            if old is None or keep[r][p] > keep[r][old]:
                h2[r] = p
            todo.append((tuple(q2), tuple(h2)))
    return supports, cells


def canonical(n):
    ask = [((0, 1) if p < 3 else (1, 0)) + tuple(range(2, n)) for p in range(n)]
    keep = [tuple(p + n * int((r == 0 and p >= 3) or (r == 1 and p < 3))
                  for p in range(n)) for r in range(n)]
    return ask, keep


def verify_profile(ask, keep, target):
    n = len(ask)
    assert len(keep) == n
    for row in ask:
        assert sorted(row) == list(range(n))
    for row in keep:
        assert len(row) == len(set(row)) == n
    sizes = grids(ask, keep)
    supports, cells = schedules(ask, keep)
    assert len(cells) == 1 << n
    assert all(cells[s] == prod(sizes[s]) for s in range(1 << n))
    assert sum(cells.values()) == target
    layer = [sum(count for s, count in cells.items() if s.bit_count() == h)
             for h in range(n + 1)]
    by_support = [supports[i] for i in range(n + 1)]
    print(f"Size {n} witness {target:,} by occupancy {layer}, by support {by_support}")
    return sizes


def check_packed(ask, keep, sizes):
    n = len(ask)
    # Reconstruct the protection certificates used in the four kernel
    # lower bounds. The table stores mu in the first word and caps in
    # the second word. The first occupied pair is crossed when possible.
    import re
    name = {5: "Five", 6: "Six", 7: "Seven", 8: "Eight"}[n]
    text = Path(f"StateMaximum/{name}.lean").read_text(encoding="utf-8")
    rows = [(int(x), int(y)) for x, y in re.findall(r"\((\d+), (\d+)\)", text)]
    assert len(rows) == 1 << n
    if n >= 7:
        matrices = [tuple(map(int, row.split(', ')))
                    for row in re.findall(r'\[([0-9]+(?:, [0-9]+)+)\]', text)]
        assert len(matrices) == 2 * n
        assert matrices[n:] == keep
        for row, rank in zip(ask, matrices[:n]):
            assert all(rank[r] == i for i, r in enumerate(row))
    for s, (u, v) in enumerate(rows):
        mu = [(u >> (3 * i)) & 7 for i in range(n)]
        caps = [(v >> (3 * i)) & 7 for i in range(n)]
        assert all(x < n for x in mu)
        assert tuple(x + 1 for x in caps) == sizes[s]
        owners = {mu[i]: i for i in range(n) if (s >> i) & 1}
        assert len(owners) == s.bit_count()
        for p in range(n):
            length = ask[p].index(mu[p]) + 1 if (s >> p) & 1 else caps[p]
            for r in ask[p][:length]:
                assert r in owners and keep[r][p] <= keep[r][owners[r]]


def all_subsets_condition(ask, keep):
    live = list(range(len(ask)))
    deleted = set()
    while len(live) > 1:
        nexts = {next(r for r in ask[p] if r not in deleted) for p in live}
        if len(nexts) != 1:
            return False
        r = nexts.pop()
        live.remove(max(live, key=lambda p: keep[r][p]))
        deleted.add(r)
    return True


def test_pair_equality():
    # The 2+2 restriction forces every second bidder to beat every first
    # bidder. The common tail simultaneously optimizes all continuations.
    labels = tuple(range(4))
    ask = [(0, 1, 2, 3)] * 2 + [(1, 0, 2, 3)] * 2
    count = 0
    for a, b in product(permutations(labels), repeat=2):
        supports, _ = schedules(ask, [a, b, labels, labels])
        crossed = max(a[:2]) < min(a[2:]) and max(b[2:]) < min(b[:2])
        assert (supports[4] == 19) == crossed
        count += crossed
    assert count == 16
    print("All 576 priority pairs on a 2+2 restriction passed the equality test.")


def test_triple_equality(ask):
    # The normalized optimum has 16 first/second priority patterns.
    # Demote one third bidder below the strongest earlier bidder.
    # Further demotions cannot increase any restricted cap count.
    caps = [[3 * ((s >> p) & 1) for p in range(7)] for s in range(128)]

    def weight(keep):
        table = [run(ask, keep, c)[0] for c in caps]
        return sum(M[max(0, k.bit_count() - 3)]
                   * prod(table[k | (1 << p)][p] for p in range(7) if not ((k >> p) & 1))
                   for k in range(128))

    def scores(priority):
        return [tuple(7 - row.index(p) for p in range(7)) for row in priority]

    optima = demoted = best = 0
    for b in permutations((2, 3)):
        for c in permutations((0, 1, 4, 5)):
            if c[0] not in (4, 5) or c[1] not in (0, 1):
                continue
            priority = [(4, 5, 6, 0, 1, 2, 3), (0, 1) + b + (4, 5, 6), (2, 3, 6) + c]
            assert weight(scores(priority)) == 6037
            all_ranks = scores(priority) + [tuple(range(7))] * 4
            _, cells = schedules(ask, all_ranks)
            assert sum(cells.values()) == 6037
            optima += 1
            for p in range(7):
                r = ask[p][2]
                row = list(priority[r])
                row.remove(p)
                row.insert((2, 2, 3)[r], p)
                altered = priority[:r] + [tuple(row)] + priority[r+1:]
                best = max(best, weight(scores(altered)))
                demoted += 1
    assert (optima, demoted) == (16, 112) and best < 6037
    print(f"Size 7 verified {optima} normalized optima, {demoted} demotions at most {best}.")
    labels = (7 * 6 * 5 * factorial(7) * optima * 2 * 2 * 6 * factorial(7)**4
              * factorial(4)**3 * prod(factorial(i) for i in range(1, 5)))
    print(f"Size 7 has {labels:,} labelled maximizers")


def test_small():
    for n in (1, 2, 3):
        best = checked = universal = 0
        for profile in product(tuple(permutations(range(n))), repeat=2 * n):
            ask, keep = profile[:n], profile[n:]
            size = grids(ask, keep)
            _, cells = schedules(ask, keep)
            assert all(cells[s] == prod(size[s]) for s in range(1 << n))
            optimum = sum(cells.values()) == M[n]
            for pair in combinations(range(n), 2):
                _, smaller = schedules(ask, keep, pair)
                optimum &= sum(smaller.values()) == M[2]
            assert optimum == all_subsets_condition(ask, keep)
            universal += optimum
            best = max(best, sum(cells.values()))
            checked += 1
        assert best == M[n]
        assert universal == factorial(n)**n * prod(factorial(i) for i in range(1, n+1))
        print(f"Size {n} checked {checked:,} profiles, maximum {best}, "
              f"universal residuals {universal:,}")
    # The 4-row case after fixing and removing a common first receiver
    # and its winner leaves precisely the tested 3-row problem.
    assert universal * 4 * factorial(4) * factorial(3) * 4**3 == 95551488


def main():
    if not __debug__:
        raise SystemExit("Run without -O so that all checks are active.")
    arithmetic()
    check_seven(load_table())
    test_small()
    test_pair_equality()
    for n in (5, 6):
        check_packed(*canonical(n), verify_profile(*canonical(n), M[n]))

    # A common leading triple on seven senders and common tail 3,4,5,6.
    ask = [row + (3, 4, 5, 6) for row in
           [(0, 2, 1), (0, 2, 1), (0, 1, 2), (0, 1, 2),
            (1, 2, 0), (1, 2, 0), (1, 0, 2)]]
    keep = [(4, 3, 2, 1, 12, 13, 5), (8, 9, 5, 4, 3, 2, 1),
            (3, 2, 10, 11, 4, 1, 14)] + [tuple(range(7))] * 4
    check_packed(ask, keep, verify_profile(ask, keep, 6037))
    test_triple_equality(ask)

    # The eight-row example has a common triple and identical tails.
    # The last eight strings are receiver scores, a higher score is better.
    rows = ["02134567", "02134567", "01234567", "01234567",
            "12034567", "12034567", "12034567", "10234567",
            "32105674", "67543210", "21564307", "01234567",
            "01234567", "01234567", "01234567", "01234567"]
    profile = [tuple(map(int, row)) for row in rows]
    check_packed(profile[:8], profile[8:], verify_profile(profile[:8], profile[8:], 35764))


if __name__ == "__main__":
    main()
