"""Independent checks for the eight-row computation.

Explore actual histories for the small cap tables and all joint witnesses.
On selected hard inputs compare the full Pareto frontiers against a
direct assignment search, then recompute all five bounds with fractions.
No dependency on the main Python case analysis.
"""

import argparse
import subprocess
import sys
from fractions import Fraction
from functools import cache
from itertools import combinations, permutations, product, takewhile
from math import prod
from pathlib import Path


def explore(words, priority, joint=False, observe=None):
    """Expand every legal next proposal. No grid identity is used."""
    n = len(words)
    initials = {w[0] for w in words}
    empty = (0,) * n
    stack = [(empty, (None,) * len(priority))]
    seen = {empty}
    mixed = coloured = 0
    levels = [0] * (n + 1)
    while stack:
        q, holders = stack.pop()
        if observe is not None:
            observe(q, holders)
        used = sum(p is not None for p in holders)
        levels[used] += 1
        if {w[0] for i, w in enumerate(words) if q[i]} == initials:
            mixed += 1
            if len(initials) == 2 and used == 3:
                coloured += 1
        for p, w in enumerate(words):
            if p in holders or q[p] == len(w):
                continue
            r = w[q[p]]
            x = q[:p] + (q[p] + 1,) + q[p + 1:]
            if x in seen:
                continue
            seen.add(x)
            h = holders
            old = h[r]
            if old is None or priority[r][p] > priority[r][old]:
                h = h[:r] + (p,) + h[r + 1:]
            if joint and sum(i is not None for i in h[2:]) > 1:
                continue
            stack.append((x, h))
    return mixed, coloured, levels


def market_check():
    words = tuple(tuple(map(int, row)) for row in
                  ("02134567", "02134567", "01234567", "01234567",
                   "12034567", "12034567", "12034567", "10234567"))
    priorities = tuple(tuple(map(int, row)) for row in
                       ("32105674", "67543210", "21564307") + ("01234567",) * 5)
    _, _, levels = explore(words, priorities)
    assert levels == [1, 30, 766, 18538, 12127, 3705, 557, 39, 1]
    assert sum(levels) == 35764
    print("Unrestricted witness", sum(levels), levels)


def priorities(words, r, promote):
    rows = [i for i, w in enumerate(words) if r in w]
    finals = [i for i in rows if promote and words[i][-1] == r]
    for order in permutations(i for i in rows if i not in finals):
        scores = [0] * len(words)
        for score, p in enumerate(order + tuple(finals), 1):
            scores[p] = score
        yield scores


def small_check(base):
    profiles = lines = grids = 0
    with (base / "caps-small.tsv").open(encoding="ascii") as f:
        for line in f:
            g, *parts, _, total, active = line.split()
            n = sum(map(int, g))
            if n > 4:
                continue
            words = []
            for a, part in enumerate(parts):
                b, c = (a + 1) % 3, (a + 2) % 3
                for t, w in enumerate(((a,), (a, b), (a, c), (a, b, c), (a, c, b))):
                    words += [w] * int(part[t])
            assert len(words) == n
            high = coloured = 0
            # At sizes two and three even try every order of final bidders
            # interspersed with the others, without using final promotion.
            for orders in product(*(priorities(words, r, n == 4) for r in range(3))):
                by_inactive = {}

                def inspect(q, holders):
                    held = frozenset(x for x in holders if x is not None)
                    occupied = tuple(x is not None for x in holders)
                    at_cap = frozenset(p for p, w in enumerate(words) if q[p] == len(w))
                    record = held, occupied
                    assert by_inactive.setdefault(held | at_cap, record) == record

                m, c, _ = explore(words, orders, observe=inspect)
                grids += len(by_inactive)
                high, coloured = max(m, high), max(coloured, c)
                profiles += 1
            assert (high, coloured) == (int(total), int(active)), line
            lines += 1
    assert lines == 1000
    print("Small capped profiles", profiles, "across", lines, "lines by direct search")
    print("Grids with fixed occupied and holder sets", grids)


def joint_check(base):
    table = (base / "joint.tsv").read_text(encoding="ascii").splitlines()
    witnesses = (base / "witness.tsv").read_text(encoding="ascii").splitlines()
    assert len(table) == len(witnesses) and table
    counts = 0
    for line, witness in zip(table, witnesses):
        assert witness.startswith(line + "\t")
        raw, _, target, *priorities = witness.split("\t")
        words = [tuple(int(c) - 1 for c in w) for w in raw.split()]
        assert max(max(w) for w in words) + 1 == len(priorities)
        assert all(sorted(word) == list("12345678") for word in priorities)
        scores = [[-order.index(str(i + 1)) for i in range(8)] for order in priorities]
        m, _, _ = explore(words, scores, joint=True)
        assert m == int(target), witness
        counts += m
    print("Joint witnesses", len(table), "with", counts, "mixed states by direct search")
    return [tuple(tuple(map(int, w)) for w in line.split()[:8]) for line in table]


def possible_rank(word, used, last, target, d):
    """Try every possible rank using explicit prefix lengths and the
    number of distinct still available intervening receivers."""
    for q in range(len(used), 0, -1):
        before = set(word[:q - 1])
        if not before <= used - {last} or target in before:
            continue
        if q <= len(word):
            if word[q - 1] == target:
                return q
            continue
        if q == len(word) + 1:
            if target > d:
                return q
            continue
        free = used - before - {last, target}
        if len(free) >= q - 1 - len(word) and any(x > d for x in free):
            return q
    return 0


@cache
def frontier(d, rows):
    """Enumerate assignments directly with interchangeable unnamed slots."""
    k = len(rows)
    mandatory = {w[0] for w in rows}
    answers = set()
    for mask in range(1 << d):
        named = {r + 1 for r in range(d) if mask >> r & 1}
        if not mandatory <= named or k - len(named) > 8 - d:
            continue
        blank = set(range(d + 1, d + 1 + k - len(named)))
        used = named | blank
        for last in named | {d + 1}:
            ordinary = blank - {last}
            options = []
            for w in rows:
                choices = {}
                for r in used:
                    rank = possible_rank(w, used, last, r, d)
                    if rank:
                        choices[r] = rank
                options.append(choices)
            options.sort(key=len)

            def dfs(i, remaining, q):
                if not remaining:
                    answers.add(tuple(sorted(q)))
                    return
                used_ordinary = False
                for r in remaining:
                    if r in ordinary:
                        if used_ordinary:
                            continue
                        used_ordinary = True
                    if r in options[i]:
                        dfs(i + 1, remaining - {r}, q + [options[i][r]])

            dfs(0, used, [])
    assert answers
    best = []
    for ranks in sorted(answers, reverse=True):
        if not any(all(a <= b for a, b in zip(ranks, other)) for other in best):
            best.append(ranks)
    return tuple(sorted(best))


@cache
def coefficient(h, b, profile):
    excess = [max(0, min(h, r) - b) for r in profile]
    # Keep every selected set that leaves at most h short rows.
    return sum(prod(excess[i] for i in U) for j in range(len(profile) - h + 1)
               for U in combinations(range(len(profile)), j)
               if sum(r <= h for i, r in enumerate(profile) if i not in U) <= h)


def reference_bound(d, rows):
    assert len(rows) == 8
    sets = {k: list(combinations(range(8), k)) for k in range(4, 9)}
    spectra = {s: frontier(d, tuple(sorted(rows[i] for i in s)))
               for k in range(5, 9) for s in sets[k]}

    def bound(h, b):
        total = Fraction(1)
        for k in range(h + 1, 9):
            t = 9 - k
            for s in sets[k]:
                def score(q):
                    bonus = max(0, coefficient(h, b, q) - 1) * b**(8 - k)
                    return bonus + Fraction(sum(min(b, r)**t for r in q), t)

                total += max(map(score, spectra[s]))
        return int(total)

    return tuple(min(bound(h, b) for b in {3, 4, h}) for h in range(4, 9))


def rank_check(binary, d, joint):
    def as_input(batch):
        return "".join(" ".join("".join(map(str, w)) for w in rows) + "\n"
                       for rows in batch)

    def evaluate(batch, *extra):
        r = subprocess.run([binary, str(d), *extra], check=True, text=True,
                           input=as_input(batch), stdout=subprocess.PIPE)
        results = r.stdout.splitlines()
        assert len(results) == len(batch)
        return results

    # Take the leading named parts of each critical profile. Select
    # a most expensive extension for each profile at d = 4.
    markets = set()
    for words in joint:
        options = []
        for w in words:
            part = tuple(takewhile(lambda r: r <= d, w))
            if d == 3 or len(part) < len(w):
                options.append((part,))
            elif len(part) == 3:
                options.append((part, part + (10 - sum(part),)))
            else:
                x = part + (7 - part[1],)
                options.append((part, x, x + (3 - part[0],)))
        batch = sorted({tuple(sorted(x)) for x in product(*options)})
        worst = max((int(row.split()[0]), profile)
                    for row, profile in zip(evaluate(batch), batch))
        markets.add(worst[1])
    if d == 4:
        markets.add(((1,), (1, 3), (2, 1), (2, 4), (3, 4, 2), (3, 1),
                     (4, 1), (4, 1, 3, 2)))
    else:
        markets.add(((1,), (1, 2), (1, 3), (2, 3), (2, 1, 3), (3, 1),
                     (3, 1, 2), (3, 2, 1)))
    batch = sorted(markets)
    subset = sorted({tuple(sorted(rows)) for m in batch for k in range(5, 9)
                     for rows in combinations(m, k)})
    for rows, line in zip(subset, evaluate(subset, "inspect")):
        actual = tuple(tuple(map(int, word)) for word in line.split())
        assert actual == frontier(d, rows), (rows, actual, frontier(d, rows))
    for rows, line in zip(batch, evaluate(batch)):
        bound = reference_bound(d, rows)
        assert (sum(bound),) + bound == tuple(map(int, line.split())), (rows, bound, line)
    print("Named receivers", d, "frontiers", len(subset), "rank bounds", len(batch))


def main():
    if not __debug__:
        sys.exit("Use normal Python assertions for verification.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rank", type=Path)
    args = parser.parse_args()
    base = Path(__file__).parent
    market_check()
    small_check(base)
    joint = joint_check(base)
    for d in (3, 4):
        rank_check(args.rank.resolve(strict=True), d, joint)


if __name__ == "__main__":
    main()
