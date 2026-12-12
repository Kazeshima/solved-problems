"""Finite case reductions for eight proposers. All arithmetic is integral."""

from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, factorial, prod
from pathlib import Path

# Exact small maxima from the companion paper, including the empty market.
M = (1, 2, 5, 15, 52, 232, 1091, 6037)
# Uniform bound on occupancies at least four.
HIGH = sum(comb(8, k) * h ** (8 - k) for h in range(4, 9) for k in range(h, 9))
assert HIGH == 30841


def threshold(groups):
    """Test the two leading first-choice splits against the higher threshold."""
    return 35600 if groups in ((4, 4), (5, 3)) else 35400


def partitions(n, top=8):
    if n == 0:
        yield ()
    for i in range(1, min(n, top) + 1):
        for rest in partitions(n - i, i):
            yield (i,) + rest


def one_initial(n):
    return 1 + sum(comb(n, s) * M[s - 1] for s in range(1, n + 1))


def leading_pair(a, b):
    """The bound P(a,b) for a prescribed common first pair."""
    def full(i, j):
        return sum((comb(i + j, t + 2) - comb(i - 1, t + 2) - comb(j - 1, t + 2)) * M[t]
                   for t in range(i + j - 1))

    return one_initial(a) + one_initial(b) - 1 + sum(
        comb(a, i) * comb(b, j) * full(i, j)
        for i in range(1, a + 1) for j in range(1, b + 1))


def at_most_two(groups):
    return 1 + sum((3**a - 1) // 2 for a in groups) + sum(
        comb(a, i) * comb(b, j) * (2**(i + j) - 2**(i - 1) - 2**(j - 1) - 1)
        for a, b in combinations(groups, 2)
        for i in range(1, a + 1) for j in range(1, b + 1))


D = tuple(max(map(at_most_two, partitions(n))) for n in range(7))
C = tuple(1 + sum(comb(n, s) * D[s - 1] for s in range(1, n + 1))
          for n in range(8))
assert D == (1, 2, 5, 14, 41, 138, 472)
assert C == (1, 2, 5, 15, 51, 187, 731, 3014)


def singles(groups):
    return 1 + sum(C[n] - 1 for n in groups)


def flip(x):
    """Reverse the two circular directions in one type vector."""
    return x[0], x[2], x[1], x[4], x[3]


def cap_mass(key):
    a, b, c = key
    incoming = c[3] + b[4], a[3] + c[4], b[3] + a[4]
    return prod(factorial(sum(g) - g[0] + j) // prod(map(factorial, g[1:]))
                for g, j in zip(key, incoming))


def digits(word):
    return tuple(map(int, word))


class Tables:
    """Read the three tables and verify their domains and profile totals."""

    def __init__(self, base):
        self.data = defaultdict(dict)
        self.maximum = {}
        self.counts = {}
        for file in ("small", "pairs", "triples"):
            count = 0
            with (Path(base) / f"caps-{file}.tsv").open(encoding="ascii") as lines:
                for line in lines:
                    g, a, b, c, size, total, active = line.split()
                    groups = digits(g)
                    key = digits(a), digits(b), digits(c)
                    assert all(len(v) == 5 for v in key)
                    assert tuple(map(sum, key)) == groups
                    assert key not in self.data[groups]
                    n = sum(groups)
                    bucket = "small" if n < 8 else "triples" if groups[2] else "pairs"
                    assert file == bucket
                    if file == "triples":
                        assert any(sum(row[:3]) for row in key)
                    assert 0 < int(size) == cap_mass(key)
                    assert 0 <= int(active) <= int(total) <= 4**n
                    if groups[2]:
                        assert int(active) == 0
                    self.data[groups][key] = int(total), int(active)
                    count += int(size)
            self.counts[file] = count
        expected = {p + (0,) * (3 - len(p))
                    for n in range(2, 9) for p in partitions(n) if len(p) in (2, 3)}
        assert set(self.data) == expected
        for g, table in self.data.items():
            nkeys = prod(comb(n + 4, 4) for n in g)
            if sum(g) == 8 and g[2]:
                nkeys -= prod(n + 1 for n in g)
            assert len(table) == nkeys
            self.maximum[g] = max(v for v, _ in table.values())

    def pair(self, r, s):
        # Rows in both arguments use the opposite initial as the
        # positive direction. The table uses cyclic order instead.
        return self.data[sum(r), sum(s), 0][r, flip(s), (0,) * 5]

    @cache
    def fixed_seconds(self, a, b, u, v):
        """u and v rows certainly deviate, possibly more."""
        return max(self.pair((0, 0, 0, a - x, x), (0, 0, 0, b - y, y))[0]
                   for x in range(u, a + 1) for y in range(v, b + 1))

    def loose(self, groups):
        return (singles(groups)
                + sum(self.maximum[a, b, 0] for a, b in combinations(groups, 2))
                + sum(self.maximum[g] for g in combinations(groups, 3)))

    def four(self, groups):
        """Complete the top three entries within the four initials."""
        options = []
        for i, size in enumerate(groups):
            group = []
            choices = tuple(permutations((r for r in range(4) if r != i), 2))
            for rows in combinations_with_replacement(choices, size):
                next_count = Counter(v for v, _ in rows)
                types = {}
                for omit in range(4):
                    if omit == i:
                        continue
                    keep = [r for r in range(4) if r != omit]
                    positive = keep[(keep.index(i) + 1) % 3]
                    key = [0] * 5
                    for v, w in rows:
                        t = 0 if v == omit else (1 if w == omit else 3) + (v != positive)
                        key[t] += 1
                    types[omit] = tuple(key)
                group.append((next_count, types))
            options.append(group)
        best = count = 0
        for arr in product(*options):
            count += 1
            low = singles(groups)
            for i, j in combinations(range(4), 2):
                a, b = groups[i], groups[j]
                u = a - arr[i][0][j]
                v = b - arr[j][0][i]
                low += self.fixed_seconds(a, b, u, v)
            for ids in combinations(range(4), 3):
                omitted = 6 - sum(ids)
                g = tuple(groups[i] for i in ids)
                key = tuple(arr[i][1][omitted] for i in ids)
                low += self.data[g][key][0]
            best = max(low, best)
        assert count == prod(comb(n + 5, 5) for n in groups)
        return count, best

    @cache
    def triple_pair(self, r, s):
        def other(x):
            # Use only colours outside all three initials. If the
            # second offer already leaves them, permit the opposite
            # initial in position three.
            a, b, c, d, e = x
            return c + e, d, 0, b, a

        v, w = self.pair(r, s)
        u, z = self.pair(other(r), other(s))
        merged = self.pair((0, 0, 0, r[1] + r[3], r[0] + r[2] + r[4]),
                           (0, 0, 0, s[1] + s[3], s[0] + s[2] + s[4]))[0]
        return min(v + z, u + w, merged)

    def triple_low(self, groups, key):
        total = singles(groups) + self.data[groups][key][0]
        for i, j in combinations(range(3), 2):
            r = key[i] if j == i + 1 else flip(key[i])
            s = flip(key[j]) if j == i + 1 else key[j]
            total += self.triple_pair(r, s)
        return total

    def split(self, all_rows, chosen):
        return self.pair(pair_types(all_rows[:3], chosen[:3]),
                         pair_types(all_rows[3:], chosen[3:]))

    def colours(self, shape):
        """Single-colour decomposition of the low mixed count."""
        p = totals(shape)
        bounds = [self.split(p, q) for q in shape]
        return sum(d for _, d in bounds) + min(v - d for v, d in bounds)

    def cuts(self, shape, bound):
        p = totals(shape)
        for mask in range(1, 1 << (len(shape) - 1)):
            a = totals(tuple(row for j, row in enumerate(shape) if mask >> j & 1))
            b = tuple(x - y for x, y in zip(p, a))
            v, w = self.split(p, a)
            u, z = self.split(p, b)
            bound = min(bound, v + z, u + w)
        return bound


@cache
def compositions(n, length):
    if length == 1:
        return ((n,),)
    return tuple((j,) + tail for j in range(n + 1)
                 for tail in compositions(n - j, length - 1))


@cache
def multisets(n, max_parts=6):
    """Colour classes in decreasing order of size, then lexicographic."""
    if n == 0:
        return ((),)
    if max_parts == 0:
        return ()
    out = []
    for k in range(n, 0, -1):
        for tail in multisets(n - k, max_parts - 1):
            if tail and sum(tail[0]) > k:
                continue
            for v in compositions(k, 6):
                if tail and sum(tail[0]) == k and v < tail[0]:
                    continue
                out.append((v,) + tail)
    return tuple(out)


def totals(shape):
    return tuple(map(sum, zip(*shape)))


def pair_types(p, q):
    # q counts the X,Y,Z rows of this initial in the selected colours.
    return p[1] + p[2] - q[1] - q[2], p[0] - q[0], q[2], q[0], q[1]


def named_key(p, q):
    return pair_types(p[:3], q[:3]), flip(pair_types(p[3:], q[3:])), (0,) * 5


def canonical(side):
    return tuple(sorted((x for x in side if sum(x)), reverse=True))


@cache
def support_two(side):
    """Fixed positive support after removing the initial winner."""
    n = sum(map(sum, side))
    if n == 0:
        return 1
    b = sum(x for x, _, _ in side)
    colours = [row for row in side if row[1] + row[2]]
    groups = len(colours) + (b > 0)
    if groups >= 3:
        return 0
    if groups == 1:
        if b == 0:
            return 2**(n - 1)
        # One X winner must be removed. Removing from the smallest
        # colour class maximizes the remaining one-colour weight.
        return (1 + sum(2**x - 1 for x, _, _ in side)
                - 2**(min(row[0] for row in side) - 1))
    if b:
        x, y, z = colours[0]
        willing_1, stopped_1, willing_2, stopped_2 = x, b - x, y, z
    else:
        (_, stopped_1, willing_1), (_, stopped_2, willing_2) = colours
    result = 2**(willing_1 + willing_2)
    if stopped_1 == 0:
        result -= 2**(willing_1 - 1)
    if stopped_2 == 0:
        result -= 2**(willing_2 - 1)
    return result - int(stopped_1 == stopped_2 == 0)


@cache
def weaker_rows(side):
    """Sum over all possible weaker rows and residual supports."""
    counts = sum(side, ())
    total = 0
    for v in product(*(range(1 + x) for x in counts)):
        weight = prod(comb(x, j) * 2**(x - j) for x, j in zip(counts, v))
        selected = canonical(v[i:i + 3] for i in range(0, len(v), 3))
        total += weight * support_two(selected)
    return total


@cache
def single(side):
    """Maximize over the first receiver's priority, best bidder first."""
    if not side:
        return 1
    best = 0
    for i, row in enumerate(side):
        for j, count in enumerate(row):
            if count:
                after = row[:j] + (count - 1,) + row[j + 1:]
                rest = canonical(side[:i] + (after,) + side[i + 1:])
                best = max(best, single(rest) + weaker_rows(rest))
    return best


def single_bound(shape):
    return (single(canonical(q[:3] for q in shape))
            + single(canonical(q[3:] for q in shape)) - 1)


def capped_words(shape):
    """Word on two initials and up to six colours. A short word is Z."""
    rows = []
    for j, counts in enumerate(shape):
        for i, count in enumerate(counts):
            a, b = (1, 2) if i < 3 else (2, 1)
            c = 3 + j
            word = ((a, b, c), (a, c, b), (a, c))[i % 3]
            rows += [word] * count
    return tuple(sorted(rows))


def projected_mixed(shape):
    """Project to the two initials and condition on returning Y rows."""
    words = capped_words(shape)
    a = sum(row[0] == 1 for row in words)
    left = (1 << a) - 1
    right = 255 ^ left
    x = sum(1 << i for i, row in enumerate(words) if row[1] <= 2)
    y = sum(1 << i for i, row in enumerate(words) if row[1] > 2 and len(row) == 3)
    colours = [sum(1 << i for i, row in enumerate(words) if max(row) == c)
               for c in range(3, len(shape) + 3)]
    result = 0
    for k in range(256):
        if k.bit_count() < 2:
            continue
        width = ((2**((255 ^ k) & x & left).bit_count() - (k & left == 0))
                 * (2**((255 ^ k) & x & right).bit_count() - (k & right == 0)))
        if not width:
            continue
        # No returning rows. Each possible holder pair leaves the
        # remaining members of k free to visit a single colour.
        best = 0
        h1 = (k & left) | (k & x & right)
        h2 = (k & right) | (k & x & left)
        for i in range(8):
            if not (h1 >> i & 1):
                continue
            options = h2 & ~(1 << i)
            while options:
                j = options & -options
                options ^= j
                rest = k ^ (1 << i) ^ j
                best = max(best, 1 + sum(2**(rest & c).bit_count() - 1 for c in colours))
        # Nonempty subset of returning Y rows in one colour. They
        # have final priority at the opposite initial. Some other
        # row of this colour must still hold the colour.
        for c in colours:
            pool = k & c & y
            ret = pool
            while ret:
                u = (ret & right) or (h1 & ~ret)
                v = (ret & left) or (h2 & ~ret)
                ways = 0
                while u:
                    first = u & -u
                    u ^= first
                    second = v & ~first
                    if second:
                        eligible = c & k & ~ret & ~first
                        number = eligible.bit_count() - int(second & ~eligible == 0)
                        ways = max(ways, 2**number - 1)
                best += ways
                ret = (ret - 1) & pool
        result += width * best
    return result


def joint_mass(shape):
    p = totals(shape)
    a = sum(p[:3])
    return (factorial(a + p[3]) * factorial(8 - a + p[0])
            * prod(factorial(q[1] + q[4]) for q in shape)
            // prod(map(factorial, sum(shape, ()))))


def words3(key):
    words = []
    for i, counts in enumerate(key):
        for t, n in enumerate(counts):
            j = (i + 1 + (t + 1) % 2) % 3
            word = (i + 1, j + 1, 4 - i - j)[:1 + (t + 1) // 2]
            words += [word] * n
    return tuple(sorted(words))


def completions3(key):
    """Name one outside receiver as label 4. It must occur immediately
    after the word on at least one row of length less than three."""
    chunks = []
    for w, count in Counter(words3(key)).items():
        unused = tuple(x for x in (1, 2, 3) if x not in w)
        choices = [w] + [w + (4,) + tail for j in range(len(unused) + 1)
                         for tail in permutations(unused, j)]
        chunks.append(tuple(combinations_with_replacement(choices, count)))
    for parts in product(*chunks):
        words = tuple(sorted(sum(parts, ())))
        if any(4 in w[:3] for w in words):
            yield words


def completions2(shape):
    """Name the first two colours, or the sole colour and an outsider
    visited in third position by at least one Z row."""
    chunks = []
    for w, count in Counter(capped_words(shape)).items():
        if max(w) > 4:
            choices = (w[:2] if w[1] <= 2 else w[:1],)
        elif len(w) == 3:
            choices = w, w + (10 - sum(w),)
        else:
            a, c = w
            choices = w, w + (7 - c,), w + (7 - c, 3 - a)
        chunks.append(tuple(combinations_with_replacement(choices, count)))
    for parts in product(*chunks):
        words = tuple(sorted(sum(parts, ())))
        if len(shape) > 1 or any(4 in w[:3] for w in words):
            yield words


def encode(words):
    return " ".join("".join(map(str, w)) for w in words)
