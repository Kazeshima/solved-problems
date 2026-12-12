import StateMaximum.Binary
import StateMaximum.BandUpper
import StateMaximum.BandLower

/-!
The uniform two-sided theorem. Its lower hypothesis on population
size holds exactly for n ≥ 2^(2^24). Maximizing over the same markets
in both statements gives the logarithmic correction in Theorem 2.
-/

open StableMatching
noncomputable section

namespace StateMaximum

theorem two_sided {n : ℕ} (hbig : 24 ≤ Nat.log 2 (Nat.log 2 n)) :
    (∀ I : Market n, n^correction n * I.states.card ≤ n^260 * pointed n) ∧
    (∃ J : Market n, pointed n ≤ n^(correction n + lowerConstant) * J.states.card) := by
  have B := in_band hbig
  exact ⟨B.upper, B.lower⟩

/-- The version with both floors unshifted and all constants expanded. -/
theorem logarithmic_correction {n : ℕ} (hbig : 24 ≤ Nat.log 2 (Nat.log 2 n)) :
    (∀ I : Market n, n^(Nat.log 2 (Nat.log 2 n)) * I.states.card ≤ n^268 * pointed n) ∧
    (∃ J : Market n, pointed n ≤ n^(Nat.log 2 (Nat.log 2 n) + 20000080015) * J.states.card) := by
  obtain ⟨hu,J,hl⟩ := two_sided hbig
  constructor
  · intro I
    rw [show Nat.log 2 (Nat.log 2 n) = 8 + correction n by unfold correction; omega,
      pow_add, mul_assoc]
    have hm := Nat.mul_le_mul_left (n^8) (hu I)
    rw [show n^268 = n^8*n^260 by rw [← pow_add],mul_assoc (n^8) (n^260)]
    exact hm
  · refine ⟨J,?_⟩
    rwa [show Nat.log 2 (Nat.log 2 n) + 20000080015 = correction n + lowerConstant by
      unfold lowerConstant lossConstant correction
      omega]

end StateMaximum
