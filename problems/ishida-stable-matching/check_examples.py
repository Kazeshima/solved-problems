"""Independent checks for Ishida A, C and D. Uses only Python's standard library.

The state search runs the serial algorithm with explicit holdings and
pointers. No replay lemma, formula or component assumption guides it.
"""

from collections import Counter
from functools import lru_cache
from random import Random
from itertools import product, permutations


def require(condition, diagnostic):
    if not condition:
        raise AssertionError(diagnostic)


def search(proposers, receivers):
    """Lists on both sides are in decreasing preference, best first."""
    n = len(proposers)
    agents = range(n)
    require(len(receivers) == n, "unbalanced instance")
    require(all(sorted(row) == list(agents) for row in proposers + receivers), "invalid order")
    rank = [[row.index(p) for p in agents] for row in receivers]
    start = (0,) * n
    seen = {start: (-1,) * n}
    todo = [start]
    terminals = []
    while todo:
        q = todo.pop()
        held = seen[q]
        active = False
        for p in agents:
            if p in held or q[p] == n:
                continue
            active = True
            r = proposers[p][q[p]]
            nxt = list(held)
            old = held[r]
            if old == -1 or rank[r][p] < rank[r][old]:
                nxt[r] = p
            q1 = q[:p] + (q[p] + 1,) + q[p + 1:]
            if q1 not in seen:
                todo.append(q1)
                seen[q1] = tuple(nxt)
            require(seen[q1] == tuple(nxt), "pointers do not determine holdings")
        if not active:
            terminals.append(q)
    require(len(terminals) == 1, "terminal pointer vector not unique")
    return seen, terminals[0]


def common_receiver_cut(proposers, terminal, left, right):
    def used(group):
        return {r for p in group for r in proposers[p][:terminal[p]]}
    return used(left).isdisjoint(used(right))


def prime_by_all_cuts(proposers, terminal, states):
    """Compare actual product cuts with cuts detected by receiver sharing."""
    n = len(proposers)
    prime = True
    for bits in range(1, 1 << (n - 1)):
        left = [p for p in range(n) if bits >> p & 1]
        right = [p for p in range(n) if p not in left]
        left_count = len({tuple(q[p] for p in left) for q in states})
        right_count = len({tuple(q[p] for p in right) for q in states})
        split = left_count * right_count == len(states)
        require(split == common_receiver_cut(proposers, terminal, left, right),
                ("component mismatch", proposers, terminal, left))
        prime &= not split
    return prime


def frontier(n, total):
    if total < 2 * n - 1:
        return 3 * (1 << (n - 1)) - (1 << (2 * n - 1 - total))
    return 3 * (1 << (n - 1)) - 1 + total - (2 * n - 1)


def one_collision(proposers, receivers, states, terminal):
    """Run all first proposals, then follow the unique free proposer."""
    n = len(proposers)
    q = [1] * n
    held = [-1] * n
    trace = []
    first = [row[0] for row in proposers]
    for p, r in enumerate(first):
        old = held[r]
        if old != -1:
            trace.append(r)
        if old == -1 or receivers[r].index(p) < receivers[r].index(old):
            held[r] = p
    require(len(trace) == 1, "wrong initial collision count")
    while -1 in held:
        p, = set(range(n)) - set(held)
        r = proposers[p][q[p]]
        q[p] += 1
        trace.append(r)
        old = held[r]
        if old == -1 or receivers[r].index(p) < receivers[r].index(old):
            held[r] = p
    require(tuple(q) == terminal, "trace and search disagree")

    levels = Counter(sum(max(x-1, 0) for x in state) for state in states)
    expected = {0: 2**n}
    seen = set()
    for j, r in enumerate(trace[:-1], 1):
        seen.add(r)
        expected[j] = 2 ** (n - 1 - len(seen))
    require(levels == expected, ("layer formula", proposers, receivers, levels, expected))
    k = min(n - 1, len(trace) - 1)
    return len(set(trace[:k])) == k


def inspect_market(proposers, receivers):
    n = len(proposers)
    states, terminal = search(proposers, receivers)
    total = sum(terminal)
    prime = prime_by_all_cuts(proposers, terminal, states)
    require(n <= total <= n * (n - 1) + 1, ("total", n, total))
    require(len(states) >= frontier(n, total), ("bound", n, total, len(states)))
    distinct = len({row[0] for row in proposers})
    predicted = total == n
    if distinct == n - 1:
        predicted = one_collision(proposers, receivers, states, terminal)
    fixed_min = len(states) == frontier(n, total)
    require(fixed_min == predicted, ("fixed total equality", proposers, receivers, terminal))
    if fixed_min and total >= 2*n - 1:
        require(prime, "equality at high total must imply primeness")
    if prime:
        require(2 * n - 1 <= total <= n * (n - 1) + 1, ("total", n, total))
        if n >= 2:
            optimal = len(states) == frontier(n, 2 * n - 1)
            require(optimal == (total == 2 * n - 1 and distinct == n - 1), "minimizer mismatch")
    return prime, total, len(states)


def sample_profiles():
    generator = Random(20261212)
    total = 0
    stats = Counter()
    for n in range(4, 8):
        def row():
            return generator.sample(range(n), n)
        for i in range(120):
            proposers = [row() for _ in range(n)]
            receivers = [row() for _ in range(n)]
            if i % 2:
                first = row()
                first[0] = first[1]
                for order, r in zip(proposers, first):
                    order.remove(r)
                    order.insert(0, r)
            prime, q, size = inspect_market(proposers, receivers)
            if len({r[0] for r in proposers}) == n-1:
                stats[size == frontier(n, q)] += 1
            total += 1
    require(stats[True] > 0 and stats[False] > 0, "missing trace case")
    print(f"Checked {total} seeded profiles, including {stats[True]} sharp and "
          f"{stats[False]} non-sharp one-collision profiles")


def census():
    for n, expected in ((1, 1), (2, 8), (3, 20736)):
        rows = list(permutations(range(n)))
        count = 0
        minima = {}
        all_minima = {}
        for profile in product(rows, repeat=2 * n):
            prime, q, size = inspect_market(profile[:n], profile[n:])
            all_minima[q] = min(size, all_minima.get(q, size))
            if not prime:
                continue
            if n == 2:
                require(any(len(a) == 1 for a, _ in all_blocks(profile[:n], profile[n:])),
                        "a prime size-two profile must have a singleton block")
            count += 1
            minima[q] = min(size, minima.get(q, size))
        require(all_minima == {q: frontier(n, q) for q in range(n, n * (n - 1) + 2)},
                ("unrestricted", n, all_minima))
        require(count == expected, ("census", n, count))
        require(minima == {q: frontier(n, q) for q in range(2 * n - 1, n * (n - 1) + 2)},
                ("frontier", n, minima))
        print(f"n={n}: {count}/{len(rows) ** (2*n)} prime profiles, minima by total {minima}")


def wheel(n, q):
    """Build lists by chronological priority, then run ordinary deferred acceptance."""
    stop = q - 1
    time = {(i % n, i % (n - 1)): i for i in range(stop)}
    time[stop % n, n - 1] = stop
    require(len(time) == q, "repeated pair")

    def score(p, r):
        return time.get((p, r), q + p + r)

    p_rows = [sorted(range(n), key=lambda r: score(p, r)) for p in range(n)]
    r_rows = [sorted(range(n), key=lambda p: -score(p, r)) for r in range(n)]
    return p_rows, r_rows


def examples():
    cases = 0
    for n in range(2, 9):
        for q in range(n, n * (n - 1) + 2):
            require(inspect_market(*wheel(n, q)) == (q >= 2*n-1, q, frontier(n, q)), ("wheel", n, q))
            cases += 1
        proposers = [sorted(range(n), key=lambda r: (r != 0, r != p, r)) for p in range(n)]
        receivers = [list(range(n)) for _ in range(n)]
        require(inspect_market(proposers, receivers) == (True, 2*n-1, (3**n + 1)//2), ("star", n))
    # The paper's example with one repeat before the first choices are exhausted.
    p = [(0, 1, 2, 3), (0, 1, 2, 3), (1, 0, 2, 3), (2, 3, 0, 1)]
    r = [(1, 0, 2, 3), (0, 2, 1, 3), (2, 3, 0, 1), (0, 1, 2, 3)]
    require(inspect_market(p, r) == (True, 8, 25), "four-agent example")
    print(f"Checked {cases} chronological profiles, 7 common-first examples and the 4-agent example")


@lru_cache(None)
def shapes(n):
    """A shape is its size and a multiset of children with total size at most n."""
    pool = [s for k in range(1, n) for s in shapes(k)]

    def extend(start, remaining, chosen):
        yield (n, chosen)
        for i in range(start, len(pool)):
            child = pool[i]
            if child[0] > remaining:
                break
            yield from extend(i, remaining - child[0], chosen + (child,))

    return tuple(extend(0, n, ()))


def clusters(shape, labels):
    n, children = shape
    result = {frozenset(labels[:n])}
    for child in children:
        result.update(clusters(child, labels[:child[0]]))
        labels = labels[child[0]:]
    return result


def realization(n, family):
    shared = [[sum(i in c and j in c for c in family) for j in range(n)] for i in range(n)]
    proposers = [sorted(range(n), key=lambda j: (-shared[i][j], (j-i) % n)) for i in range(n)]
    receivers = [sorted(range(n), key=lambda j: (-shared[i][j], (j-i-1) % n)) for i in range(n)]
    return proposers, receivers


def all_blocks(proposers, receivers):
    n = len(proposers)
    for k in range(1, n + 1):
        ptop = [frozenset(row[:k]) for row in proposers]
        rtop = [frozenset(row[:k]) for row in receivers]
        for b in set(ptop):
            a = rtop[next(iter(b))]
            if all(ptop[i] == b for i in a) and all(rtop[j] == a for j in b):
                yield a, b


def visiting(n, family, spare):
    """Keep the original profile within proper clusters. One spare proposer visits all."""
    proposers, receivers = realization(n, family)
    for i in range(n):
        if i == spare:
            proposers[i] = sorted(range(n), key=lambda j: (j == spare, j))
        else:
            def priority(j):
                if j == i or any(i in c and j in c and spare not in c for c in family):
                    return (0, proposers[i].index(j))
                return (1, 0) if j == spare else (2, j)
            proposers[i] = sorted(range(n), key=priority)
        receivers[i].remove(spare)
        receivers[i].append(spare)
    return proposers, receivers


def check_shapes():
    for n, expected in enumerate((1, 3, 10, 40, 170, 785, 3770), start=1):
        labels = tuple(range(0, n, 2)) + tuple(range(1, n, 2))
        family_list = shapes(n)
        joint = 0
        require(len(family_list) == len(set(family_list)) == expected, ("shape count", n))
        for tree in family_list:
            family = clusters(tree, labels)
            actual = set(all_blocks(*realization(n, family)))
            require(actual == {(c, c) for c in family}, ("blocks", tree, actual))
            spare = set(labels) - set().union(*(c for c in family if len(c) < n))
            if not spare or (n == 2 and len(family) == 1):
                continue
            profile = visiting(n, family, max(spare))
            require(set(all_blocks(*profile)) == actual, ("joint block realization", tree))
            require(inspect_market(*profile) == (True, 2*n-1, 3 * 2**(n-1) - 1),
                    ("joint minimizer", tree))
            joint += 1
        expected_joint = 1 if n <= 2 else 2 * len(shapes(n - 1))
        require(joint == expected_joint, ("joint shape count", n, joint, expected_joint))
        print(f"n={n}: {len(family_list)} distinct shapes, {joint} compatible with both minima")


if __name__ == "__main__":
    census()
    sample_profiles()
    examples()
    check_shapes()
