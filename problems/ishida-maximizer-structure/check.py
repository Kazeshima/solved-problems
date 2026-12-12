"""Independent schedule checks for the exact insertion law and its consequences.

Run with ordinary Python 3.10+ and assertions enabled. A history is the
bit set of offers. This program follows the scheduler directly, without
the holder-set formula or any dependency on the proof library.
"""

from collections import Counter
from itertools import combinations, permutations, product


def offer(n, p, t):
    return 1 << (p * n + t)


def column(n, t):
    return sum(offer(n, p, t) for p in range(n))


def explore(rows, priorities):
    """Use every scheduler choice. Lists are best-first on both sides."""
    n = len(rows)
    states = {0: ((0,) * n, (-1,) * n)}
    pending = [0]
    terminal = None
    while pending:
        h = pending.pop()
        counts, holders = states[h]
        free = set(range(n)).difference(holders)
        if not free:
            assert terminal is None
            terminal = h
        for p in free:
            t = rows[p][counts[p]]
            g = offer(n, p, t)
            assert not h & g
            c, w = list(counts), list(holders)
            c[p] += 1
            q = w[t]
            if q < 0 or priorities[t].index(p) < priorities[t].index(q):
                w[t] = p
            value = tuple(c), tuple(w)
            if h | g in states:
                assert value == states[h | g]
            else:
                pending.append(h | g)
                states[h | g] = value
    assert terminal is not None and all(not h & ~terminal for h in states)
    return states, terminal


def insert(rows, priorities, p, s, t):
    new_rows, new_priorities = list(rows), list(priorities)
    r = list(rows[p])
    r.remove(t)
    r.insert(r.index(s), t)
    new_rows[p] = tuple(r)
    new_priorities[t] = tuple(q for q in priorities[t] if q != p) + (p,)
    return tuple(new_rows), tuple(new_priorities)


def pair_example(n, a):
    """Rows 0,...,a-1 start 0,1. The rest start 1,0."""
    rows = tuple(((0, 1) if p < a else (1, 0)) + tuple(range(2, n)) for p in range(n))
    priorities = tuple(
        tuple(sorted(range(n), key=lambda p: (rows[p].index(t), p), reverse=True))
        for t in range(n)
    )
    return rows, priorities


def cut_free(rows, priorities, states, terminal):
    """Check all event cuts up to complement and every proper input split."""
    n = len(rows)
    anchor = terminal & -terminal
    subset = (terminal - 1) & terminal
    while subset:
        if subset & anchor:
            left = {h & subset for h in states}
            right = {h & ~subset for h in states}
            assert len(left) * len(right) != len(states)
        subset = (subset - 1) & terminal
    labels = set(range(n))
    for k in range(1, n):
        for pset in combinations(labels, k):
            pset = set(pset)
            rset = set(rows[min(pset)][:k])
            internal = all(set(rows[p][:k]) == rset for p in pset) and all(
                set(priorities[r][:k]) == pset for r in rset
            )
            if internal:
                external = all(
                    set(rows[p][: n - k]) == labels - rset for p in labels - pset
                ) and all(
                    set(priorities[r][: n - k]) == labels - pset for r in labels - rset
                )
                assert not external


def check_optimal(rows, priorities, states, terminal):
    n = len(rows)
    final, winners = states[terminal]
    full = [p for p, r in enumerate(final) if r == n]
    sole = [t for t in range(n) if (terminal & column(n, t)).bit_count() == 1]
    assert len(sole) == len(full) == 1
    assert winners[sole[0]] == full[0]
    f = offer(n, full[0], sole[0])
    assert [h for h in states if h & f] == [terminal]
    cut_free(rows, priorities, states, terminal)

    for t in range(n):
        bidders = {q for q in range(n) if terminal & offer(n, q, t)}
        starting = {q for q in range(n) if rows[q][0] == t}
        assert len(starting) == n or bidders - starting
        partial = max(
            (h for h, (c, _) in states.items() if not any(c[q] for q in starting)),
            key=int.bit_count,
        )
        for s, p in enumerate(winners):
            if p not in bidders:
                assert states[partial][1][s] == p
                assert (partial & column(n, s)).bit_count() >= 2
        p = winners[t]
        overlap = set(range(n)) - {t}
        for q in bidders - {p}:
            overlap.intersection_update(rows[q][: rows[q].index(t)])
        assert overlap.issubset(rows[p][: rows[p].index(t)])


def obstruction(rows, priorities, states, p, s, t):
    """At an early reachable state, can erasing f disable a fresh event?"""
    n = len(rows)
    f, target = offer(n, p, s), column(n, t)
    for h, (counts, winners) in states.items():
        if h & target or not h & f:
            continue
        # The best offer remaining at s is precisely the one whose
        # rejection would lose all witnesses on deleting f.
        q = next(
            (q for q in priorities[s] if q != p and h & offer(n, q, s)), None
        )
        if q is not None and q not in winners and counts[q] < n:
            return True
    return False


def vacant_receivers(states, terminal):
    n = len(states[terminal][0])
    result = []
    for p in range(n):
        partial = max(
            (h for h, (c, _) in states.items() if not c[p]), key=int.bit_count
        )
        empty, = (r for r, q in enumerate(states[partial][1]) if q < 0)
        assert (terminal & column(n, empty)).bit_count() == 1
        result.append(empty)
    return result


def compare(rows, priorities, states, terminal, p, s, t, vacant, optimum, totals):
    n = len(rows)
    f, g = offer(n, p, s), offer(n, p, t)
    target = column(n, t)
    sole = (terminal & column(n, s)) == f
    unsound = obstruction(rows, priorities, states, p, s, t)
    assert not sole or not unsound
    alt, stop = explore(*insert(rows, priorities, p, s, t))
    assert not stop & ~(terminal | g)
    forecast = set()
    bonus = lost = 0
    for x, (counts, _) in states.items():
        minus = x & ~f
        lower = minus | (g if x & f else 0)
        both = bool(x & f and x & target)
        survives = minus in states or any(z & target and not z & ~minus for z in states)
        if survives:
            image = lower | (f if both else 0)
            forecast.add(image)
            if both and minus in states:
                forecast.add(lower)
                bonus += 1
            if sole:
                assert alt[lower][0] == counts
            if not unsound:
                assert all(a <= b for a, b in zip(counts, alt[image][0]))
        else:
            lost += 1
    assert set(alt) == forecast
    assert len(alt) + lost == len(states) + bonus
    assert bool(lost) == unsound
    assert bool(bonus) == (t != vacant)
    if t == vacant:
        assert len(alt) < len(states) and alt[stop][1][t] == p and not stop & f
        assert stop & ~g in states
        assert all(not x & ~stop for x in states if not x & f)
    else:
        assert stop == terminal | g and alt[stop][1] == states[terminal][1]
    if not unsound:
        assert not lost and bonus and stop == terminal | g
        assert alt[stop][1] == states[terminal][1]
    if sole:
        assert len(alt) == len(states) + sum(bool(x & f and x & target) for x in states)
    if len(alt) <= len(states):
        assert lost
    if optimum:
        assert len(alt) <= len(states) and unsound
    totals["moves"] += 1
    totals["sole"] += sole
    totals["changed"] += (t == vacant)
    totals["obstructed"] += unsound
    totals["up" if bonus > lost else "down" if bonus < lost else "equal"] += 1


def census(n, expected):
    orders = tuple(permutations(range(n)))
    totals = Counter()
    size = Counter()
    for profile in product(orders, repeat=2 * n):
        rows, priorities = profile[:n], profile[n:]
        states, terminal = explore(rows, priorities)
        size[len(states)] += 1
        optimal = len(states) == expected
        vacancies = vacant_receivers(states, terminal)
        if optimal:
            assert len(set(vacancies)) == 1
            check_optimal(rows, priorities, states, terminal)
        for s, p in enumerate(states[terminal][1]):
            for t in range(n):
                if not terminal & offer(n, p, t):
                    compare(rows, priorities, states, terminal, p, s, t, vacancies[p], optimal, totals)
    assert sum(size.values()) == len(orders) ** (2 * n)
    assert max(size) == expected
    print(
        f"n={n}  profiles={sum(size.values())}  maximum={expected}"
        f"  maximizers={size[expected]}"
    )
    print("  " + "  ".join(
        f"{k}={totals[k]}" for k in ("moves", "sole", "obstructed", "changed", "up", "equal", "down")
    ))


def four():
    for k, expected in ((2, (1, 6, 33, 11, 1)), (3, (1, 8, 31, 11, 1)),
                        (4, (1, 15, 25, 10, 1))):
        rows, priorities = pair_example(4, k)
        states, terminal = explore(rows, priorities)
        hist = Counter(sum(p >= 0 for p in w) for _, w in states.values())
        assert tuple(hist[i] for i in range(5)) == expected
        assert sum(r[0] == 0 for r in rows) == k and len(states) == 52
        check_optimal(rows, priorities, states, terminal)
        print(f"n=4  starts-at-zero={k}  histogram={expected}")


def three_outcomes():
    rows = ((0, 3, 2, 1), (0, 2, 1, 3), (1, 2, 3, 0), (0, 2, 3, 1))
    priorities = ((0, 1, 3, 2), (1, 2, 3, 0), (3, 2, 0, 1), (3, 0, 2, 1))
    states, terminal = explore(rows, priorities)
    vacancies = vacant_receivers(states, terminal)
    assert len(states) == 32
    for p, s, t, expected in ((0, 0, 1, 32), (0, 0, 2, 28), (3, 2, 1, 35)):
        assert states[terminal][1][s] == p and not terminal & offer(4, p, t)
        compare(rows, priorities, states, terminal, p, s, t, vacancies[p], False, Counter())
        alt, stop = explore(*insert(rows, priorities, p, s, t))
        assert alt[stop][1] == states[terminal][1] and len(alt) == expected
        print(f"n=4  move=({p},{s},{t})  before=32  after={expected}  same matching")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so that all checks execute.")
    for n, expected in enumerate((2, 5, 15), 1):
        census(n, expected)
    four()
    three_outcomes()
