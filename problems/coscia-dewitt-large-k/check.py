"""Independent finite checks for the large-k bounds (standard library)."""

from collections import Counter, defaultdict, deque
from itertools import permutations, product
from math import comb, factorial
from random import Random

if not __debug__:
    raise RuntimeError("Enable Python assertions for the checks")


def curvature(p):
    return max(0, max((a + c - 2 * b for a, b, c in zip(p, p[1:], p[2:])), default=0))


def split(p, m):
    bins = [[] for _ in range(len(p) // m + 1)]
    for x in p:
        bins[x // m].append(x)
    return tuple(x // m for x in p), tuple(tuple(b) for b in bins)


def join(w, bins):
    q = [deque(b) for b in bins]
    p = tuple(q[y].popleft() for y in w)
    assert not any(q)
    return p


def check_upper():
    total = estimates = 0
    for n in range(2, 9):
        counts = Counter()
        for p in permutations(range(n)):
            total += 1
            k = curvature(p)
            counts[k] += 1
            for m in (1, 2, 3, 5):
                w, bins = split(p, m)
                assert p == join(w, bins)
                assert tuple(map(len, bins)) == (m,) * (n // m) + (n % m,)
                j = k // m + 2
                deficits = tuple(j + 2 * b - a - c for a, b, c in zip(w, w[1:], w[2:]))
                assert min(deficits, default=0) >= 0
                assert sum(deficits) == j * (n - 2) + w[1] - w[0] + w[-2] - w[-1]
                pos = 0
                bars = []
                for d in (0, 0) + deficits:
                    bars.append(pos + d)
                    pos += d + 1
                assert pos <= (j + 3) * n
                v = list(w[:2])
                for i in range(2, n):
                    d = bars[i] - bars[i - 1] - 1
                    v.append(j + 2 * v[-1] - v[-2] - d)
                assert tuple(v) == w
        f = 0
        for k in range(2 * n + 1):
            f += counts[k]
            for m in range(1, n + 2):
                j = k // m + 2
                bound = n**2 * comb((j + 3) * n, n)
                bound *= factorial(m) ** (n // m) * factorial(n % m)
                assert f <= bound
                estimates += 1
        assert f == factorial(n)
    print(f"Upper coding on {total} permutations, {estimates} finite inequalities")


def check_tables():
    labels = classes = 0
    for s in range(1, 9):
        for c in range(1, 8 // s + 1):
            n = s * c
            for k in range(1, s + 1):
                r = k * c
                images = Counter()
                all_legal = Counter()
                for p in permutations(range(n)):
                    labels += 1
                    t = tuple(j // c for j in p)
                    if all(j <= i // c + k for i, j in enumerate(t)):
                        all_legal[t] += 1
                    if all(j <= i + r for i, j in enumerate(p)):
                        assert t in all_legal
                        images[t] += 1
                choices = (r + 1) ** (n - r) * factorial(r)
                fibers = factorial(c) ** s
                assert sum(images.values()) == choices
                assert choices <= len(images) * fibers
                assert len(all_legal) * fibers == comb((k + 1) * c, c) ** (s - k) * (
                    factorial(c) ** (s - k) * factorial(r)
                )
                assert set(all_legal.values()) == {fibers}
                # Actually insert each new maximum into one of the last r+1 positions.
                made = set(permutations(range(r)))
                for a in range(r, n):
                    made = {
                        p[:i] + (a,) + p[i:]
                        for p in made for i in range(a - r, a + 1)
                    }
                assert len(made) == choices
                assert images == Counter(tuple(j // c for j in p) for p in made)
                classes += 1
    print(f"Bounded-displacement permutations and table fibers: {classes} cases, "
          f"{labels} labeled arrangements")


def neighbors(length, d):
    # Build by enumerating admissible undirected pairs.
    z = [[] for _ in range(length)]
    for y in range(length):
        for delta in range(1, min(length - y, d + 1)):
            if (delta - 1) * d <= y:
                z[y].append(y + delta)
                z[y + delta].append(y)
    s = 2 * d + 1
    for y, row in enumerate(z):
        row.extend([y] * (s - len(row)))
        row.sort()
        assert len(row) == s
        assert all(0 <= b - a <= 1 for a, b in zip(row, row[1:]))
        assert all(a + b <= 2 * y + 1 for a, b in zip(row, reversed(row)))
        below = min(d, (y + d) // (d + 1))
        above = min(d, 1 + y // d, length - 1 - y)
        assert row == [
            y - max(0, below - i) + max(0, above - (2 * d - i))
            for i in range(s)
        ]
        if d * d <= y < length - d:
            assert row == list(range(y - d, y + d + 1))
    return z


class Graph:
    def __init__(self, length, d):
        s = 2 * d + 1
        self.length = length
        self.d, self.s, self.root = d, s, (0, d)
        self.z = z = neighbors(length, d)
        self.states = list(product(range(length), range(s)))
        self.variable = range(d * d, length - d)
        self.send = send = {}
        for y, i in self.states:
            x = z[y][i]
            mate = i if x == y else z[x].index(y)
            send[y, i] = x, s - 1 - mate
            assert z[x][mate] == y
        assert set(send.values()) == set(self.states)
        assert z[0][d] == 0
        incoming = defaultdict(list)
        for y, i in self.states:
            for j in (i, (i + 1) % s):
                incoming[send[y, j]].append((y, i))
        depth = {self.root: 0}
        queue = deque([self.root])
        while queue:
            v = queue.popleft()
            assert len(incoming[v]) == 2
            for u in incoming[v]:
                if u not in depth:
                    queue.append(u)
                    depth[u] = depth[v] + 1
        assert len(depth) == len(self.states)
        self.fixed = {}
        for v in self.states:
            y, i = v
            a, b = send[v], send[y, (i + 1) % s]
            if depth[a] < depth[v]:
                a, b = b, a
            assert v == self.root or depth[b] < depth[v]
            self.fixed[v] = (a, b)

    def encode(self, k, c, choices):
        s, length, z = self.s, self.length, self.z
        assert len(choices) == len(self.variable)
        chosen = dict(zip(self.variable, choices))
        default = tuple(j // c for j in range(s * c))
        exits = {}
        for v in self.states:
            y, i = v
            t = chosen.get(y, default)
            row = t[c * i:c * (i + 1)]
            assert all(j <= i + k for j in row)
            exits[v] = deque(self.send[y, j] for j in row)
            exits[v].extend(self.fixed[v])
            for x, j in exits[v]:
                assert z[x][-1 - j] == y
                assert z[y][-1 - i] + x <= 2 * y + k + 1
        hist = Counter(u for q in exits.values() for u in q)
        assert hist == {v: c + 2 for v in self.states}
        v = self.root
        labels = []
        while exits[v]:
            labels.append(v[0])
            v = exits[v].popleft()
        assert v == self.root and not any(exits.values())
        w = tuple(labels) + tuple(range(length))
        m = s * (c + 2) + 1
        assert Counter(w) == {i: m for i in range(length)}
        assert curvature((0,) + w + (length,)) <= k + 1
        return w

    def decode(self, w, c):
        length = self.length
        assert w[-length:] == tuple(range(length))
        tour = w[:-length]
        used = Counter()
        read = {y: [] for y in self.variable}
        v = self.root
        for y, nxt in zip(tour, tour[1:] + (0,)):
            assert y == v[0]
            i, visits = v[1], used[v]
            used[v] += 1
            if visits >= c:
                v = self.fixed[v][visits - c]
            elif y in read:
                j = self.z[y].index(nxt)
                read[y].append((i, visits, j))
                v = self.send[y, j]
            else:
                v = self.send[v]
        assert v == self.root and used == {u: c + 2 for u in self.states}
        return tuple(tuple(j for _, _, j in sorted(vals)) for vals in read.values())


def check_lift(w, m, length, k, r, rng):
    n = m * length + r
    bins = [list(range(i * m, min(n, (i + 1) * m))) for i in range(length + 1)]
    for b in bins:
        rng.shuffle(b)
    ordered = tuple(tuple(b) for b in bins)
    extended = w + (length,) * r
    p = join(extended, ordered)
    assert sorted(p) == list(range(n))
    assert curvature(p) <= m * (k + 3) - 2
    assert split(p, m) == (extended, ordered)
    return n


def check_graphs():
    rng = Random(606504)
    geometry = exhaustive = sampled = labels = 0
    for d in range(1, 8):
        for length in range(1, d * d + d + 6):
            Graph(length, d)
            geometry += 1
    # (length, radius, coarse curvature K, exits per slot C)
    for length, d, k, c in ((1, 1, 1, 1), (6, 1, 1, 1), (4, 1, 1, 2), (8, 2, 2, 1)):
        g = Graph(length, d)
        m = g.s * (c + 2) + 1
        images = sorted({
            tuple(j // c for j in p)
            for p in permutations(range(g.s * c))
            if all(j <= i + k * c for i, j in enumerate(p))
        })
        words = set()
        for f in product(images, repeat=len(g.variable)):
            w = g.encode(k, c, f)
            assert g.decode(w, c) == f
            assert w not in words
            words.add(w)
            labels += check_lift(w, m, length, k, exhaustive % m, rng)
            exhaustive += 1
        assert len(words) == len(images) ** len(g.variable)
    for d in range(1, 7):
        length = d * d + d + 7
        g = Graph(length, d)
        for k in (1, d + 1, g.s):
            for c in (1, 3, 5):
                m = g.s * (c + 2) + 1
                for r in (0, 1, m - 1):
                    f = []
                    for _ in g.variable:
                        p = []
                        for x in range(g.s * c):
                            p.insert(rng.randrange(max(0, x - k * c), x + 1), x)
                        assert all(j <= i + k * c for i, j in enumerate(p))
                        f.append(tuple(j // c for j in p))
                    w = g.encode(k, c, tuple(f))
                    assert g.decode(w, c) == tuple(f)
                    labels += check_lift(w, m, length, k, r, rng)
                    sampled += 1
    print(f"Slot geometry and paths to the root: {geometry} graphs")
    print(f"Euler tours with table recovery: {exhaustive} exhaustive, {sampled} seeded")
    print(f"Permutation lifts: {labels} entries including incomplete final bins")


if __name__ == "__main__":
    check_upper()
    check_tables()
    check_graphs()
    print("All checks passed.")
