import Rhombus.OrbitRecurrence
import Mathlib.Data.Nat.ModEq

/-!
# Consequences stated directly for the finite sets and their quotients

The four arrays are connected to theorems about their concrete cardinalities.
The two first-corona formulas below contain no sum over cores.
-/

namespace Rhombus.Corona
noncomputable section

def labelledValue (n k : ℕ) : ℚ := 4^n * quartic k n - 2^n * quintic k n + ((n:ℚ)-2)

def reducedValue (n k : ℕ) : ℚ :=
  let fixedSum := labelledValue n k + half n k + axis n k + axis n (n-k)
  if n = 2*k then (fixedSum + ((n:ℚ)-1)*(2^k + 2*halfUnit n))/8 else fixedSum/4

theorem closed_counts (n k : ℕ) (hk : 1 ≤ k) (hn : 2*k ≤ n) :
    ((patches n k).card : ℚ) = labelledValue n k ∧ (orbits n k : ℚ) = reducedValue n k := by
  have hc : total n k = labelledValue n k := total_formula n k hk hn
  refine ⟨(patch_count n k (by omega)).trans hc, ?_⟩
  rw [orbit_formula n k hk hn,smallValue,hc]
  unfold reducedValue
  split <;> ring

/-- The arithmetic congruence with both sides and the modulus in ℕ. -/
theorem patch_congruence (n k : ℕ) (hk : 1 ≤ k) (hn : 2*k ≤ n) (h3 : 3 ≤ n) :
    (patches n k).card ≡ n-2 [MOD 2^(n-3)] := by
  obtain ⟨z,hz⟩ := congruence n k hk hn h3
  rw [← patch_count n k (by omega)] at hz
  rw [Nat.modEq_iff_dvd]
  refine ⟨-z, ?_⟩
  apply (show Function.Injective (Int.cast : ℤ → ℚ) from Int.cast_injective)
  push_cast [Nat.cast_sub (by omega : 2 ≤ n)]
  rw [hz]
  ring

/-- The recurrence for A233332, applied directly to cardinalities of decorated cores. -/
theorem patch_recurrence (n k : ℕ) (hk : 1 ≤ k) (hn : 2*k ≤ n) :
    annihilator (fun m => ((patches m k).card : ℚ)) n = 0 := by
  rw [← column_recurrence n k hk hn]
  apply tail_congr
  intro i hi
  apply tail_congr
  intro j hj
  apply tail_congr
  intro m hm
  exact patch_count m k (by omega)

/-- The four fixed-point counts at the nonsquare (4,1), in geometric order. -/
theorem four_one_fixed :
    (patches 4 1).card = 1452 ∧ rotations 4 1 2 = 38 ∧
    reflections 4 1 0 = 16 ∧ reflections 4 1 2 = 34 := by
  have h₁ := (closed_counts 4 1 (by decide) (by decide)).1
  have h₂ := half_count 4 1 (by decide) (by decide)
  have h₃ := axis_horizontal 4 1 (by decide) (by decide)
  have h₄ := axis_vertical 4 1 (by decide) (by decide)
  rw [axis_formula 4 1 (by decide) (by decide)] at h₃
  rw [axis_formula 4 (4-1) (by decide) (by decide)] at h₄
  norm_num [labelledValue,quartic,quintic,mainTerm,W,tri,allPenalty,penalty,half,
    halfUnit,axis,numerator,D,E] at h₁ h₂ h₃ h₄
  exact ⟨by exact_mod_cast h₁,by exact_mod_cast h₂,by exact_mod_cast h₃,by exact_mod_cast h₄⟩

end
end Rhombus.Corona
