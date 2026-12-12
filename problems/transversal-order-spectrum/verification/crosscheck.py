"""Independent high-order checks using spin rows and local matrix units.

No imports from the determinant, rational-elimination or Pauli checkers.
The census is the common input. The output is compared with the catalogue.
"""

import itertools
import json
import math
from collections import Counter, defaultdict
from fractions import Fraction
from pathlib import Path

DATA = Path(__file__).resolve().parents[1] / "data"


def check(ok, *message):
    if not ok:
        raise ArithmeticError(message)


def rank(rows):
    """Integer row elimination, cancelling the gcd after each pivot."""
    pivots = {}
    for row in rows:
        v = list(row)
        for j in sorted(pivots):
            if v[j]:
                u = pivots[j]
                v = [u[j]*a - v[j]*b for a, b in zip(v, u)]
                d = math.gcd(*v)
                if d > 1:
                    v = [z // d for z in v]
        if any(v):
            pivots[next(j for j, a in enumerate(v) if a)] = v
    return len(pivots)


def eigenwords(angles, m):
    # Rebuild all fibres. Work in the {-1,1} basis instead of the bit basis.
    bins = defaultdict(list)
    for bits in itertools.product((0, 1), repeat=len(angles)):
        value = sum(a*b for a, b in zip(angles, bits)) % m
        mask = sum(b << i for i, b in enumerate(bits))
        bins[value].append(mask)
    return {r: sorted(xs) for r, xs in bins.items()}


def spins(x, n):
    return [(-1)**((x >> j) & 1) for j in range(n)]


def second(x, n):
    v = spins(x, n)
    return [1, *v, *(a*b for a, b in itertools.combinations(v, 2))]


def cells(left, right, sites):
    """All coefficients of the two-site matrix units in a compressed operator."""
    entries = defaultdict(list)
    for i, x in enumerate(left):
        for j, y in enumerate(right):
            if (x & ~sites) == (y & ~sites):
                entries[x & sites, y & sites].append((i, j))
    return entries


def inspect_pairs(n, xs, ys, weights):
    """Recover phase constraints and the local axes directly by partial traces."""
    same, opposite = set(), set()
    total = sum(weights)
    labels = [[] for _ in range(n)]
    for j, k in itertools.combinations(range(n), 2):
        mask = (1 << j) | (1 << k)
        U = cells(xs, xs, mask)
        V = cells(ys, ys, mask)
        check(U.keys() == V.keys(), "different local support", j, k)
        coh = []
        for (r, s), pairs in U.items():
            reverse = V[r, s]
            if r == s:
                check(sum(weights[i] for i, _ in pairs) == sum(weights[i] for i, _ in reverse),
                      "diagonal mismatch")
            else:
                check((r ^ s) == mask and len(pairs) == 1, "unexpected coherence")
                i, l = pairs[0]
                check(reverse == [(l, i)], "reversed coefficient")
                coh.append((i, l))
                same.add(tuple(sorted((i, l))))
        check(len(coh) in (0, 2), "multiple coherences")
        for (r, s), pairs in cells(xs, ys, mask).items():
            if len(pairs) == 1:
                return None  # An isolated nonzero off-diagonal logical entry.
            i, l = pairs[0]
            check((r ^ s) == mask and pairs == [(i, l), (l, i)], "cross interference")
            opposite.add((i, l))

        # Squared singular values of the real two-qubit correlation matrix.
        zz = Fraction(sum(w * (-1)**((x & mask).bit_count()) for x, w in zip(xs, weights)),
                      total)
        transverse = Fraction()
        if coh:
            i, l = coh[0]
            transverse = Fraction(4 * weights[i] * weights[l], total**2)
        profile = tuple(sorted((zz**2, transverse, transverse)))
        labels[j].append(profile)
        labels[k].append(profile)
    # A nonzero rank-one pair forces the computational axis at both ends.
    check(all(any(p[1] == 0 < p[2] for p in incident) for incident in labels),
          "site without an intrinsic axis", xs)
    return same, opposite, [tuple(sorted(v)) for v in labels]


def automorphisms(xs, weights, same, labels):
    """Enumerate all weighted cube symmetries after undoing any global swap."""
    classes = defaultdict(list)
    for j, label in enumerate(labels):
        classes[label].append(j)
    # Groups outside these blocks cannot preserve the incident singular values.
    choices = [itertools.permutations(block) for block in classes.values()]
    n = len(labels)
    lookup = {x: i for i, x in enumerate(xs)}
    found = 0
    for blocks in itertools.product(*choices):
        permutation = list(range(n))
        for domain, target in zip(classes.values(), blocks):
            for j, k in zip(domain, target):
                permutation[j] = k
        images = [sum(((x >> j) & 1) << k for j, k in enumerate(permutation)) for x in xs]
        # The image of one word determines the flip string.
        for first in xs:
            flips = first ^ images[0]
            indices = [lookup.get(y ^ flips) for y in images]
            if None in indices or [weights[i] for i in indices] != weights:
                continue
            found += 1
            if permutation == list(range(n)):
                check(flips == 0, "undetected product translation", xs)
            for i, k in enumerate(indices):
                check(i == k or tuple(sorted((i, k))) in same, "phase quotient", xs, indices)
    # The columns of the augmented word matrix form a basis, so an affine
    # cube map is determined by the images of these rows. There are at most
    # product_w (multiplicity of w)! such weight-preserving permutations.
    maximum = math.prod(math.factorial(k) for k in Counter(weights).values())
    check(found == maximum, "weighted row count", found, maximum)
    return found


def run():
    catalogue = json.loads((DATA / "extremes.json").read_text(encoding="utf-8"))
    by_angle = {(r["modulus"], tuple(r["angles"])): r for r in catalogue}
    profiles = set()
    symmetries = Counter()
    rejected = 0
    seen = 0
    for line in (DATA / "census.txt").read_text(encoding="utf-8").splitlines():
        if not line.startswith("  angle "):
            continue
        _, word, vector = line.split(maxsplit=2)
        m, angles = int(word), json.loads(vector)
        n = len(angles)
        r = by_angle.pop((m, tuple(angles)))
        seen += 1
        bins = eigenwords(angles, m)
        full = sorted(k for k, xs in bins.items()
                      if len(xs) > n and rank([1, *spins(x, n)] for x in xs) == n+1)
        # This test concerns ALL eigenvalues simultaneously. No distinguished
        # pair is assumed to realize the projective order of a larger code.
        check(len(full) == 2 and r["full"] == full, "extra logical eigenvalue", angles)
        check(all(len(bins[k]) == n+1 for k in full), "possible multiplicity", angles)
        i, j = full
        if math.gcd(m, j-i) != 1:
            check("dimension" not in r, "nonprimitive pair")
            continue
        xs = bins[i]
        ys = [((1 << n)-1) ^ x for x in xs]
        check(xs == r["masks"] and sorted(ys) == bins[j], "complementary support")
        w = r["weights"]
        moment = [second(x, n) for x in xs + ys]
        check(rank(moment) == 2*n+1, "quadratic rank")
        check(sum(w) == 2*m and all(sum(v*z for v, z in zip(column, w+[-v for v in w])) == 0
                                   for column in zip(*moment)), "moment weights")
        if min(w) <= 0:
            check(r["rejected"] == "nonpositive", "inadmissible weight")
            continue
        pair_data = inspect_pairs(n, xs, ys, w)
        if pair_data is None:
            rejected += 1
            check(r["rejected"] == "one-site cross term", "isolated term")
            continue
        same, opposite, labels = pair_data
        check(sorted(same) == list(map(tuple, r["equal"])), "equal phase graph")
        check(sorted(opposite) == list(map(tuple, r["opposite"])), "opposite phase graph")
        invariant = tuple(sorted(labels))
        check(invariant not in profiles, "colliding singular-value profiles")
        profiles.add(invariant)
        symmetries[automorphisms(xs, w, same, labels)] += 1
    check(not by_angle and seen == len(catalogue) and len(profiles) == 57 and rejected == 1,
          "coverage")
    print(f"Spin-rank cross-check: {seen} angle lists, exactly two full simplices in every case.")
    check(symmetries == {1: 51, 2: 4, 4: 2}, "symmetry counts", symmetries)
    print(f"Matrix units: {len(profiles)} distinct correlation profiles, "
          "all weighted symmetries fix the phase ratios.")
    print("After a global swap is factored out, group size to number of types:",
          dict(sorted(symmetries.items())))


if __name__ == "__main__":
    run()
