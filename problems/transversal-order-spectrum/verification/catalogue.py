"""Recheck the sparse witnesses exactly. Generate or compare the Lean literals."""

import argparse
import itertools
import json
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LABELS = {7: "Seven", 8: "Eight", 9: "Nine"}
SPECTRA = {
    7: set(range(1, 19)),
    8: set(range(1, 41)) | {42},
    9: set(range(1, 99)) | {100, 101, 102, 104, 105, 108, 110},
}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def square_part(w):
    """Write sqrt(w) as k sqrt(r) with r squarefree."""
    k, i = 1, 2
    while i * i <= w:
        while w % (i * i) == 0:
            w //= i * i
            k *= i
        i += 1
    return k, w


def errors(n, weight):
    # X^x Z^z multiplied by i^popcount(x & z) gives Hermitian Paulis.
    for sites in itertools.combinations(range(n), weight):
        for choices in itertools.product((1, 2, 3), repeat=weight):
            x = sum((p & 1) << j for p, j in zip(choices, sites))
            z = sum((p >> 1) << j for p, j in zip(choices, sites))
            yield x, z


def entry(left, right, x, z):
    """Numerator of a matrix element in the Q(i)-span of square roots."""
    value = Counter()
    for b, (w, phase) in right.items():
        target = b ^ x
        if target not in left:
            continue
        v, bra_phase = left[target]
        exponent = (phase - bra_phase + (x & z).bit_count() + 2 * (b & z).bit_count()) % 4
        coeff, radical = square_part(v * w)
        value[radical, exponent % 2] += coeff if exponent < 2 else -coeff
    return {key: k for key, k in value.items() if k}


def detects(u, v, x, z):
    return (entry(u, u, x, z) == entry(v, v, x, z)
            and not entry(u, v, x, z) and not entry(v, u, x, z))


def verify(n, record):
    m, words, weights, phases, angles = record
    require(len(words) == len(weights) == n + 1 and len(angles) == n, (n, m, "shape"))
    require(all(type(v) is int for v in [m, *words, *weights, phases, *angles]), (n, m, "type"))
    require(len(set(words)) == n + 1 and all(0 <= x < 2**n for x in words), (n, m, "words"))
    require(m > 1 and all(w > 0 for w in weights) and sum(weights) == 2*m, (n, m, "weights"))
    require(0 <= phases < 2**(n+1) and all(0 <= a < m for a in angles), (n, m, "phases"))
    all_bits = 2**n - 1
    u = {x: (w, (phases >> i) & 1) for i, (x, w) in enumerate(zip(words, weights))}
    v = {x ^ all_bits: b for x, b in u.items()}
    for target, vector in enumerate((u, v)):
        for x in vector:
            residue = sum(a for j, a in enumerate(angles) if (x >> j) & 1) % m
            require(residue == target, (n, m, "rotation", x, residue))
    require(entry(u, u, 0, 0) == entry(v, v, 0, 0) == {(1, 0): 2*m},
            (n, m, "normalization"))
    for weight in range(3):
        for x, z in errors(n, weight):
            require(detects(u, v, x, z), (n, m, "undetected", x, z))
    require(any(not detects(u, v, x, z) for x, z in errors(n, 3)), (n, m, "distance exceeds three"))


def lean_source(n, rows):
    label = LABELS[n]
    modules = []
    definitions = []
    for m, words, weights, phases, angles in rows:
        key = f"w{n}_{m}"
        modules.append(key)
        definitions.append(f"""def {key} : Certificate :=
  ⟨{m}, {words},
   {weights}, {phases}, {angles}⟩

theorem {key}_good : {key}.Good {n} := by
  constructor <;> decide +kernel
""")
    header = f"""import Transversal.Certificates

/- Generated from data/{label.lower()}.json by verification/catalogue.py.
The Lean kernel checks each sufficient condition. -/

namespace Transversal

set_option maxHeartbeats 1600000

"""
    cat = f"all{label}"
    members = ",\n   ".join(modules)
    proofs = ",\n    ".join(f"{key}_good" for key in modules)
    cap = max(SPECTRA[n]) + 1
    tail = f"""def {cat} : List Certificate :=
  [{members}]

theorem {cat}_good : ∀ c ∈ {cat}, c.Good {n} := by
  simp only [{cat}, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true]
  exact ⟨{proofs}⟩

theorem {cat}_cover : ∀ k : Fin {cap}, Spectrum {n} k.val →
    {cat}.any (fun c => decide (k.val ∣ c.modulus)) = true := by
  decide +kernel

theorem realized{label} (m : ℕ) (hm : Spectrum {n} m) : Realized {n} m := by
  have bound : m < {cap} := by
    simp [Spectrum] at hm
    omega
  exact certificate_cover {cat} {cat}_good ({cat}_cover ⟨m, bound⟩ hm)

end Transversal
"""
    return header + "\n".join(definitions) + "\n" + tail


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-lean", action="store_true", help="regenerate the three Lean catalogues")
    args = parser.parse_args()
    for n, label in LABELS.items():
        records = json.loads((ROOT / "data" / f"{label.lower()}.json").read_text(encoding="utf-8"))
        expected = SPECTRA[n]
        maxima = sorted(m for m in expected if not any(d > m and d % m == 0 for d in expected))
        require([r[0] for r in records] == maxima, (n, "maximal moduli"))
        for row in records:
            verify(n, row)
        actual = {k for m in maxima for k in range(1, m + 1) if m % k == 0}
        require(actual == expected, (n, "coverage"))
        generated = lean_source(n, records)
        path = ROOT / "Transversal" / f"{label}.lean"
        if args.write_lean:
            path.write_text(generated, encoding="utf-8", newline="\n")
        require(path.read_text(encoding="utf-8") == generated, (path, "Lean literals differ"))
        count = sum(1 for w in range(3) for _ in errors(n, w))
        print(f"n={n}  witnesses={len(records)}  projective orders={len(actual)}  "
              f"Paulis per witness={count}  distance=3  Lean data match")


if __name__ == "__main__":
    main()
