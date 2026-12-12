"""Replay both determinant searches and certify the extremal fibres in exact arithmetic."""

import argparse
import itertools
import json
import math
import os
import re
import subprocess
import tempfile
from collections import Counter
from fractions import Fraction
from pathlib import Path

from catalogue import ROOT, SPECTRA, entry, errors, require, verify
from crosscheck import run as crosscheck

CUTOFF = {7: 17, 8: 37, 9: 99}
N_ANGLES = {
    (7, 17): 4, (7, 18): 4,
    (8, 37): 9, (8, 38): 44, (8, 39): 6, (8, 40): 26, (8, 42): 6,
    (9, 100): 36, (9, 101): 5, (9, 102): 68, (9, 104): 15,
    (9, 105): 20, (9, 108): 8, (9, 110): 10, (9, 120): 5,
}
TARGET = {
    (7, 17): 2, (7, 18): 1,
    (8, 37): 3, (8, 38): 14, (8, 39): 1, (8, 40): 5, (8, 42): 1,
    (9, 100): 6, (9, 101): 2, (9, 102): 9, (9, 104): 2,
    (9, 105): 7, (9, 108): 1, (9, 110): 3,
}


def replay(source):
    with tempfile.TemporaryDirectory() as work:
        exe = Path(work) / ("upper.exe" if os.name == "nt" else "upper")
        subprocess.run(["rustc", "--edition", "2021", "-O", "-C", "overflow-checks=yes",
                        ROOT / "verification" / source, "-o", exe], cwd=work, check=True)
        return subprocess.check_output([exe], cwd=work, text=True)


def canonical(m, angles):
    candidates = []
    for u in range(1, m):
        if math.gcd(u, m) == 1:
            candidates.append(sorted(min(u*a % m, -u*a % m) for a in angles))
    return min(candidates)


def parse(text):
    blocks = {}
    angles = {}
    for line in text.splitlines():
        if match := re.fullmatch(r"n=(\d+) cutoff=(\d+)", line):
            n, cutoff = map(int, match.groups())
            require(n not in blocks and cutoff == CUTOFF[n], line)
            # Rank at most n-1, or two rows at distance one up to sign.
            require(n**n < (cutoff * 2**(n-1))**2, line)
            require(set(range(1, cutoff)) <= SPECTRA[n], line)
            blocks[n] = {}
        elif match := re.fullmatch(r"  (even prefixes|suffix nodes|projection nodes) (\[.*\])", line):
            counts = json.loads(match[2])
            require(len(counts) == n+1, line)
            if match[1] in ("suffix nodes", "projection nodes"):
                blocks[n]["total"] = counts[-1]
        elif match := re.fullmatch(r"  delta=(\d+) denominator=(\d+) leaves=(\d+)", line):
            delta, q, count = map(int, match.groups())
            require(cutoff <= delta and q > 0 and delta % q == 0 and count > 0, line)
            require((delta, q) not in blocks[n], line)
            blocks[n][delta, q] = count
            for m in range(1, q + 1):
                if q % m == 0:
                    require(m in SPECTRA[n] or (n, m) == (9, 120), (n, delta, q, m))
            if q >= CUTOFF[n]:
                require(delta == q and (n, q) in N_ANGLES, line)
        elif match := re.fullmatch(r"  angle (\d+) (\[.*\])", line):
            m, a = int(match[1]), json.loads(match[2])
            require((m, m) in blocks[n] and (n, m) in N_ANGLES, line)
            require(len(a) == n and math.gcd(m, *a) == 1 and canonical(m, a) == a, line)
            group = angles.setdefault((n, m), [])
            require(a not in group, line)
            group.append(a)
        else:
            raise ValueError(f"Unrecognized census record {line!r}")
    require(set(blocks) == set(CUTOFF), "missing section")
    for n, block in blocks.items():
        total = block.pop("total")
        require(sum(block.values()) == total, (n, "inconsistent leaf count"))
        print(f"n={n}  determinant pairs={len(block)}  leaves={total}  "
              f"largest denominator={max(q for _, q in block)}")
    require({k: len(v) for k, v in angles.items()} == N_ANGLES, "angle tally")
    return angles, {n: set(block) for n, block in blocks.items()}


def elimination(rows):
    """Return rank and signed pivot product (determinant for full-rank square input)."""
    a = [list(map(Fraction, row)) for row in rows]
    rank = 0
    product = Fraction(1)
    for j in range(len(a[0])):
        pivot = next((i for i in range(rank, len(a)) if a[i][j]), None)
        if pivot is None:
            continue
        if pivot != rank:
            a[pivot], a[rank] = a[rank], a[pivot]
            product = -product
        v = a[rank]
        product *= v[j]
        for i in range(rank+1, len(a)):
            if a[i][j]:
                q = a[i][j] / v[j]
                a[i] = [x - q*y for x, y in zip(a[i], v)]
        rank += 1
    return rank, product


def det(square):
    rank, product = elimination(square)
    return product if rank == len(square) else Fraction(0)


def balanced_weights(affine, m):
    """Cramer's rule for [1,x]^t w = (2m,m,...,m)."""
    d = det(affine)
    require(abs(d) == m, ("lattice index", d, m))
    weights = []
    for j in range(len(affine)):
        replaced = affine.copy()
        replaced[j] = [2*m] + [m] * (len(affine)-1)
        w = det(replaced) / d
        require(w.denominator == 1, ("invalid weight", w))
        weights.append(int(w))
    return weights


def parity_sum(words, weights, sites):
    mask = sum(1 << j for j in sites)
    return sum(w * (-1)**((x & mask).bit_count()) for x, w in zip(words, weights))


def classify(n, m, xs, ys):
    all_bits = 2**n - 1
    comp = [all_bits ^ x for x in xs]
    require(len(xs) == n+1 and sorted(comp) == ys, ("complementary simplices", xs, ys))

    def features(x):
        return [1] + [(x >> j) & 1 for j in range(n)]

    def quadratic(x):
        bits = features(x)
        return bits + [a*b for a, b in itertools.combinations(bits[1:], 2)]

    w = balanced_weights([features(x) for x in xs], m)
    columns = [quadratic(x) for x in xs] + [[-a for a in quadratic(x)] for x in comp]
    require(elimination(columns)[0] == 2*n+1, ("quadratic rank", xs))
    require(sum(w) == 2*m and all(sum(z*p for z, p in zip(row, w+w)) == 0
                                  for row in zip(*columns)), ("quadratic kernel", xs, w))
    data = {"masks": xs, "weights": w}
    if min(w) <= 0:
        return dict(data, rejected="nonpositive")

    distances = {(i, j): (xs[i] ^ xs[j]).bit_count()
                 for i, j in itertools.combinations(range(n+1), 2)}
    require(min(distances.values()) >= 2 and max(distances.values()) < n, ("distance", xs))
    near = [pair for pair, d in distances.items() if d == n-1]
    if near:
        # A local matrix unit can isolate one orientation by conditioning on
        # a second bit, which differs between the two possible bra words.
        require(len(near) == 1, ("single-site interference", xs))
        return dict(data, rejected="one-site cross term", pair=near[0])

    same = [pair for pair, d in distances.items() if d == 2]
    opposite = [pair for pair, d in distances.items() if d == n-2]
    changes = {xs[i] ^ xs[j] for i, j in same}
    require(len(changes) == len(same), ("repeated within-support flip", xs))
    require(len({xs[i] ^ xs[j] for i, j in opposite}) == len(opposite),
            ("repeated cross-support flip", xs))
    require(all(w[i] != w[j] or (i, j) in same for i, j in distances), ("permutable phases", w))
    require(any(w.count(value) == 1 for value in w), ("no fixed row", w))

    # Propagate the required signs and prove consistency on every cycle.
    graph = [[] for _ in xs]
    for edges, s in ((same, 1), (opposite, -1)):
        for i, j in edges:
            graph[i].append((j, s))
            graph[j].append((i, s))
    signs = [0 for _ in xs]
    components = 0
    for root in range(n+1):
        if signs[root]:
            continue
        signs[root] = 1
        components += 1
        stack = [root]
        while stack:
            i = stack.pop()
            for j, s in graph[i]:
                if not signs[j]:
                    signs[j] = s * signs[i]
                    stack.append(j)
                require(signs[j] == s * signs[i], ("inconsistent cycle", xs, i, j))

    correlations = {(i, j): Fraction(parity_sum(xs, w, (i, j)), 2*m)
                    for i, j in itertools.combinations(range(n), 2)}
    touched = {i for sites, c in correlations.items()
               if c and sum(1 << j for j in sites) not in changes for i in sites}
    require(touched == set(range(n)), ("isolated qubit", xs))
    signature_sq = sum(c*c for c in correlations.values())
    signature_sq += sum(Fraction(8*w[i]*w[j], (2*m)**2) for i, j in same)
    triple = next(sites for sites in itertools.combinations(range(n), 3)
                  if parity_sum(xs, w, sites) != 0)
    return dict(data, equal=same, opposite=opposite, signs=signs, dimension=components-1,
                signature_squared=str(signature_sq), undetected_Z=triple)


def analyse(n, m, a):
    bins = [[] for _ in range(m)]
    for x in range(1 << n):
        r = sum(b for j, b in enumerate(a) if (x >> j) & 1) % m
        bins[r].append(x)
    heavy = [r for r, xs in enumerate(bins) if len(xs) >= n+1]
    full = [r for r in heavy if elimination([[1] + [(x >> j) & 1 for j in range(n)]
                                             for x in bins[r]])[0] == n+1]
    require(len(full) == 2, ("full affine rank fibres", n, m, a, heavy, full))
    i, j = full
    order = m // math.gcd(m, i-j)
    result = {
        "n": n, "modulus": m, "angles": a, "heavy": [[r, len(bins[r])] for r in heavy],
        "full": full, "order": order,
    }
    if m == 120:
        require(full == heavy and order < m, ("order-120 obstruction", a, result))
    if order == m:
        result.update(classify(n, m, bins[i], bins[j]))
    return result


def check_lean_classes(results):
    rows = [(r["angles"], r["order"], r["full"][0] * r["order"] % 120)
            for r in results if r["modulus"] == 120]
    source = (ROOT / "Transversal" / "Fibres.lean").read_text(encoding="utf-8")
    literals = "[" + ",".join(f"({a},{k},{b})" for a, k, b in rows) + "]"
    part = source.split("def classes", 1)[1].split(":=", 1)[1].split("/-", 1)[0]
    require("".join(part.split()) == "".join(literals.split()), "Lean angle table differs")


def representative(row):
    """Move the first word to zero and normalize the logical order to residue one."""
    n, m = row["n"], row["modulus"]
    x0 = row["masks"][0]
    u = pow(row["full"][1] - row["full"][0], -1, m)
    angles = [(1 - 2*((x0 >> j) & 1)) * u * a % m for j, a in enumerate(row["angles"])]
    phases = sum(1 << i for i, s in enumerate(row["signs"]) if s == -1)
    result = [m, [x ^ x0 for x in row["masks"]], row["weights"], phases, angles]
    verify(n, result)
    # Independent Pauli-basis signature calculation on this representative.
    u0 = {x: (w, (phases >> i) & 1)
          for i, (x, w) in enumerate(zip(result[1], result[2]))}
    signature = Fraction()
    for weight in (1, 2):
        for x, z in errors(n, weight):
            value = entry(u0, u0, x, z)
            require(len(value) <= 1, (n, m, "multiple radicals", value))
            for (radical, imaginary), coeff in value.items():
                require(not imaginary, (n, m, "nonreal Pauli expectation"))
                signature += Fraction(radical * coeff**2, (2*m)**2)
    require(str(signature) == row["signature_squared"], (n, m, "Pauli signature"))
    return result


def lean_types(survivors):
    head = """import Transversal.Families

/- Generated by verification/extremes.py from the surviving angle lists.
The kernel checks each representative. Each also admits all componentwise
phase variations via Valid.twists. -/

namespace Transversal.High

set_option maxHeartbeats 1600000

"""
    defs, members, proofs = [], [], []
    for i, row in enumerate(survivors):
        n = row["n"]
        m, xs, w, phases, angles = representative(row)
        name = f"type{i+1:02}"
        defs.append(f"""def {name} : Certificate :=
  ⟨{m}, {xs},
   {w}, {phases}, {angles}⟩

theorem {name}_good : {name}.Good {n} := by
  constructor <;> decide +kernel
""")
        members.append(f"({n},{name})")
        proofs.append(f"{name}_good")
    tail = ("def types : List (ℕ × Certificate) :=\n  [" +
            ",\n   ".join(members) + "]\n\n" +
            """theorem types_good : ∀ t ∈ types, t.2.Good t.1 := by
  simp only [types, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true]
  exact ⟨""" + ",\n    ".join(proofs) + """⟩

theorem all_twists : ∀ t ∈ types, t.2.Family t.1 := by
  intro t ht
  exact Valid.twists (types_good t ht)

end Transversal.High
""")
    return head + "\n".join(defs) + "\n" + tail


def family_table(survivors, source):
    """Human-readable index of the surviving tori and their Lean representatives."""
    lines = [
        "# High-order code families", "",
        "Each row describes one connected component up to local unitaries and permutations. "
        "Its code spaces form a torus of the given dimension. The type number links to "
        "a normalized representative with the first word moved to zero. "
        "The table uses the original canonical angles and residues.", "",
        "For a row with order $m$ and angles $a$, form the binary words with "
        "$a\\cdot x\\equiv r\\pmod m$ and their complements at residue $s$. "
        "Bit 0 of each mask corresponds to the first angle. The weights and signed "
        "phase graph are in [extremes.json](extremes.json). "
        "See [Sections 6–9](../output/pdf/paper.pdf#page=7) for the construction, "
        "equivalence relation and squared signature.", "",
    ]
    previous = None
    for i, row in enumerate(survivors):
        n = row["n"]
        if previous != n:
            lines += [
                f"## {n} qubits", "",
                "| Type | Order | Angles | $r,s$ | Dimension | Squared signature |",
                "| --- | ---: | --- | --- | ---: | ---: |",
            ]
            previous = n
        label = f"{i+1:02}"
        line = source[:source.index(f"def type{label} :")].count("\n") + 1
        angles = ", ".join(map(str, row["angles"]))
        residues = ", ".join(map(str, row["full"]))
        lines.append(f"| [{label}](../Transversal/High.lean#L{line}) | {row['modulus']} | "
                     f"{angles} | {residues} | {row['dimension']} | {row['signature_squared']} |")
        if i+1 == len(survivors) or survivors[i+1]["n"] != n:
            lines.append("")
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cached", action="store_true", help="skip both Rust searches, using data/census.txt")
    parser.add_argument("--write", action="store_true", help="write the classification table and Lean representatives")
    args = parser.parse_args()
    saved = (ROOT / "data" / "census.txt").read_text(encoding="utf-8")
    if not args.cached:
        require(replay("upper.rs").splitlines() == saved.splitlines(),
                "Rust output differs from data/census.txt")
        print("Signed-matrix enumeration matches the recorded census.")
    candidates, pairs = parse(saved)
    if not args.cached:
        print("Cross-check with the affine column fixed throughout:")
        other, direct = parse(replay("projection.rs"))
        require(pairs == direct, "determinant and denominator pairs differ")
        require(candidates == other, "canonical character lists differ")
        print("Both searches recover the same determinant pairs and characters.")
    results = [analyse(n, m, a) for (n, m), group in candidates.items() for a in group]
    check_lean_classes(results)
    survivors = [r for r in results if "dimension" in r]
    observed = Counter((r["n"], r["modulus"]) for r in survivors)
    require(observed == TARGET, ("high-order families", observed))
    # Weight sets distinguish different types at the same n and m.
    require(len({(r["n"], r["modulus"], tuple(sorted(r["weights"]))) for r in survivors})
            == len(survivors), "ambiguous types")
    require(len({r["signature_squared"] for r in survivors}) == len(survivors),
            "squared signatures must distinguish all 57 types")
    require(all(r["undetected_Z"] == (0, 1, 2) for r in survivors),
            "a canonical triple must witness distance three")
    maxima = [r for r in survivors if r["modulus"] == max(SPECTRA[r["n"]])]
    require([(r["n"], r["dimension"]) for r in maxima] ==
            [(7, 1), (8, 7), (9, 9), (9, 9), (9, 9)], "extremal tori")
    for n, m in N_ANGLES:
        group = [r for r in results if r["n"] == n and r["modulus"] == m]
        primitive = sum(r["order"] == m for r in group)
        positive = sum("weights" in r and min(r["weights"]) > 0 for r in group)
        dims = Counter(r["dimension"] for r in group if "dimension" in r)
        print(f"n={n}  m={m:3}  angles={len(group):2}  primitive={primitive:2}  "
              f"positive={positive:2}  tori={sum(dims.values()):2}  "
              f"dimension counts={dict(sorted(dims.items()))}")
    for r in maxima:
        print(f"n={r['n']}  m={r['order']}  residues={r['full']}  torus dimension={r['dimension']}  "
              f"signature squared={r['signature_squared']}")
    families = ROOT / "Transversal" / "High.lean"
    source = lean_types(survivors)
    index = ROOT / "data" / "FAMILIES.md"
    readable = family_table(survivors, source)
    if args.write:
        index.write_text(readable, encoding="utf-8", newline="\n")
    require(index.read_text(encoding="utf-8") == readable, "family index differs")
    if args.write and (not families.exists() or families.read_text(encoding="utf-8") != source):
        families.write_text(source, encoding="utf-8", newline="\n")
    require(families.read_text(encoding="utf-8") == source, "Lean family table differs")
    print(f"Checked Pauli matrix elements and Lean data for all {len(survivors)} high-order types.")
    recorded = ROOT / "data" / "extremes.json"
    generated = "[\n" + ",\n".join("  " + json.dumps(r) for r in results) + "\n]\n"
    if args.write:
        recorded.write_text(generated, encoding="utf-8", newline="\n")
    require(recorded.read_text(encoding="utf-8") == generated, "extremal data differ")
    print(f"Checked {len(results)} angle lists, including all five Lean obstructions at modulus 120.")
    crosscheck()


if __name__ == "__main__":
    main()
