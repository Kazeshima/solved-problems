"""Cross-check Jeffery's four rhombus arrays. Python 3.10+, standard library.

The default run is offline. To compare against freshly downloaded OEIS b-files,
pass --bfiles DIR with bNNNNNN.txt for the six IDs below. Source fingerprints
use "index value\\n" with decimal integers, LF endings and no comment lines.
"""

import argparse
from collections import Counter
from functools import cache
from hashlib import sha256
from itertools import product
from math import comb, prod
from pathlib import Path


def exact(a, b):
    q, r = divmod(a, b)
    if r:
        raise ArithmeticError((a, b, q, r))
    return q


def tri(j):
    return comb(j - 1, 2)


def core_counts(n, k):
    m, j = n - 1, n - k
    b, c = tri(j), tri(k)
    total = (m*m - b)**2 + (m*m - c)**2 - m**4
    h = m*m - b - c
    s = ((n+k)//2)**2 - c
    t = ((n+j)//2)**2 - b
    fixed = (total, s, h, t)
    if k == j:
        fixed = total, s, m, m, h, t, m, m
    return fixed, exact(sum(fixed), len(fixed))


def penalty(t, u):
    return exact(t*(t-1)*(t**3 + 21*t*t + 76*t - 4
                          + 10*(t*t + 16*t + 42)*u + 10*(t+4)*u*u), 120)


def total_coronas(n, k):
    j, m = n-k, n-1
    w = lambda t: m*m - tri(t) + t-1
    primary = w(k)**2 + w(j)**2 - m**4
    correction = penalty(k, j) + penalty(j, k)
    return exact(4**n * primary - 2**(n+1)*correction, 16) + n-2


def reflected(n, j):
    p, h = (n+j)//2, j//2
    d = p*p - tri(j) + j-1
    e = h*(p-j+2) + h*(h+1)//2
    num = 4**p*d - 2**(1+p+h)*e + (2*4**h if j%2 == 0 else 0)
    return exact(num, 2**(j+1)) - ((n+j)%2 == 0)


def corona_counts(n, k):
    j, m = n-k, n-1
    a = total_coronas(n, k)
    h = 2**(n-2) * (m*m - tri(j) - tri(k) + n-2) - (n-2)
    s, t = reflected(n, k), reflected(n, j)
    fixed = (a, s, h, t)
    if k == j:
        q, e = m*2**(k-1), m*2**(n-2)
        fixed = a, s, q, e, h, t, q, e
    return fixed, exact(sum(fixed), len(fixed))


# The other implementation enumerates tile indices and all ordered compositions.
# Sector i sits at the *initial* vertex of edge i, so reflection acts on vertices
# by i -> -i, on oriented edge indices by i -> -i-1, and reverses each list.
def cores(n, k):
    for z in product(range(1, n), repeat=4):
        gaps = tuple((k if i%2 == 0 else n-k) + z[i-1] - z[i] for i in range(4))
        if min(gaps) >= 0:
            yield z, gaps


def images(n, k, z, lists):
    for j in range(0, 4, 1 if n == 2*k else 2):
        a = z[j:] + z[:j]
        w = lists[j:] + lists[:j]
        yield a, w
        yield tuple(n-i for i in a[::-1]), tuple(w[-i][::-1] for i in range(4))


@cache
def words(n, g):
    if g == 0:
        return ((),)
    return tuple((i,) + x for i in range(1, min(n, g+1)) for x in words(n, g-i))


def by_enumeration(n, k, decorated):
    reps, fixed = set(), Counter()
    size = 8 if n == 2*k else 4
    for z, gaps in cores(n, k):
        fillings = product(*(words(n, g) for g in gaps)) if decorated else [((),)*4]
        for w in fillings:
            variants = tuple(images(n, k, z, w))
            for i, image in enumerate(variants):
                if image == (z, w):
                    fixed[i] += 1
            reps.add(min(variants))
    return tuple(fixed[i] for i in range(size)), len(reps)


def by_compositions(n, k):
    c = [1]
    for g in range(1, 2*n):
        c.append(sum(c[max(g-n+1, 0):]))
    return sum(prod(c[g] for g in gaps) for _, gaps in cores(n, k))


def check_finite(last):
    for n in range(2, 13):
        for k in range(1, n//2 + 1):
            assert core_counts(n, k) == by_enumeration(n, k, False), (n, k)
            assert total_coronas(n, k) == by_compositions(n, k), (n, k)
            if n <= last:
                observed = by_enumeration(n, k, True)
                assert observed == corona_counts(n, k), (n, k, observed)
                print(f"n={n} k={k}: {observed[0]} -> {observed[1]} orbits")
    print(f"Core orbits and corona sums through n=12, full decorations through n={last}: OK")


def apply_factors(values, factors):
    for r in factors:
        values = [b - r*a for a, b in zip(values, values[1:])]
    return values


def check_recurrences():
    d = (1, -3, 1, 5, -5, -1, 3, -1)
    for k in range(1, 26):
        rows = range(2*k, 2*k + 81)
        labelled = [core_counts(n, k)[0][0] for n in rows]
        reduced = [core_counts(n, k)[1] for n in rows]
        corona = [total_coronas(n, k) for n in rows]
        assert not any(apply_factors(labelled, [1]*5))
        assert not any(apply_factors(reduced[1:], [1]*5 + [-1]*2))
        numerator = [sum(b*reduced[i-j] for j, b in enumerate(d) if i >= j)
                     for i in range(len(reduced))]
        assert not any(numerator[8:])
        assert sum(numerator) == 6
        assert sum((-1)**i*a for i, a in enumerate(numerator)) == 2*(-1)**k
        assert not any(apply_factors(corona, [1]*2 + [2]*6 + [4]*5))
        orbits = [corona_counts(n, k)[1] for n in rows[1:]]
        tail = apply_factors(orbits, [4]*5 + [2]*6 + [-2]*3)
        for _ in range(3):
            tail = [b - 2*a for a, b in zip(tail, tail[2:])]
        assert not any(tail)
        for n, value in zip(rows, corona):
            if n >= 3:
                assert (value-n+2) % 2**(n-3) == 0
    first = [core_counts(n, 1)[1] for n in range(2, 202)]
    numerator = [sum(b*first[i-j] for j, b in enumerate(d) if i >= j)
                 for i in range(len(first))]
    assert numerator == [1, 4, 1] + [0]*197
    for m in range(1, 21):
        # Every unique value lies below 2m(m+1), from the fundamental box.
        limit = 2*m*(m+1)
        reps = Counter(a*m + b*(m+1) for a in range(limit//m + 1)
                       for b in range(limit//(m+1) + 1))
        assert core_counts(2*m, 1)[1] == sum(z for z in range(limit) if reps[z] == 1)
    print("Recurrences, both poles, congruence, first column and unique representations: OK")


# Fingerprints of public b-files retrieved on 2026-12-12.
# The flattened arrays A233330 through A233333 begin at index 2.
SOURCES = {
    "076454": (1, 1000, "0438531d3c5a26832fcf77c07d0cbf00027dd2b2d009cbd54e785e5e65452553"),
    "233329": (0, 40, "3ccce09a0cf6547c21416df5e3ca6c76c4c4a3d019f01c244494b50dbb0dcd92"),
    "233330": (2, 46, "8ed9d067ebd82ea070335093b995462623735123f15196c341991b61c7041986"),
    "233331": (2, 50, "f023a66c76e1ef54ec21f3adf4e71ac06f570f687a0aa44ed2057e99b0f8bfa3"),
    "233332": (2, 26, "1984d35a88c804d7a7185913c8d9df90707db929d94202bfb46197b58f61b422"),
    "233333": (2, 5, "acd6bd7cb054bf0499a3def8db29030755af4ab9b885965ebdfb274f78f4c8f7"),
}


def predicted(seq, index):
    if seq == "076454":
        return core_counts(2*index, 1)[1]
    if seq == "233329":
        return core_counts(index+2, 1)[1]
    n, k = 2, index-1
    while k > n//2:
        k -= n//2
        n += 1
    if seq == "233330":
        return core_counts(n, k)[0][0]
    if seq == "233331":
        return core_counts(n, k)[1]
    if seq == "233332":
        return total_coronas(n, k)
    return corona_counts(n, k)[1]


def digest(table):
    data = "".join(f"{i} {v}\n" for i, v in sorted(table.items()))
    return sha256(data.encode("ascii")).hexdigest()


def check_tables(bfiles):
    for seq, (lo, hi, checksum) in SOURCES.items():
        values = {i: predicted(seq, i) for i in range(lo, hi+1)}
        expected = values.copy()
        if seq == "233333":
            assert values[4] == 385
            expected[4] = 414  # Recorded source discrepancy at (n,k) = (4,1).
        assert digest(expected) == checksum, seq
        if bfiles:
            src = (bfiles / f"b{seq}.txt").read_text(encoding="utf-8")
            table = dict(tuple(map(int, row.split())) for row in src.splitlines()
                         if row.strip() and not row.startswith("#"))
            assert digest(table) == checksum, f"A{seq}: snapshot has changed"
            assert table == expected
        diffs = [(i, expected[i], v) for i, v in values.items() if v != expected[i]]
        print(f"A{seq}: {len(values)-len(diffs)}/{len(values)} agree"
              + (f", differences (index, table, model) {diffs}" if diffs else ""))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so that the checks are active.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true", help="enumerate decorated row 6 as well")
    parser.add_argument("--bfiles", type=Path, help="directory containing the six OEIS b-files")
    args = parser.parse_args()
    check_tables(args.bfiles)
    check_finite(6 if args.full else 5)
    check_recurrences()
