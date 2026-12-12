import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.NormNum

open Finset
open scoped Classical
noncomputable section

namespace EightRows

theorem nat_mean {α : Type*} (s : Finset α) (x : α → ℕ) :
    s.card * ∏ i ∈ s, x i ≤ ∑ i ∈ s, (x i)^s.card := by
  by_cases hs : s.card = 0
  · simp [card_eq_zero.mp hs]
  have hp : (0 : ℝ) < s.card := by exact_mod_cast Nat.pos_of_ne_zero hs
  have hw : (∑ _i ∈ s, (s.card : ℝ)⁻¹) = 1 := by
    simp [nsmul_eq_mul,hp.ne']
  have he := Real.geom_mean_le_arith_mean_weighted s (fun _ => (s.card : ℝ)⁻¹)
    (fun i => (x i : ℝ) ^ s.card) (fun _ _ => (inv_pos.mpr hp).le) hw
    (fun i _ => by positivity)
  have heq : ∀ i, ((x i : ℝ)^s.card)^((s.card : ℝ)⁻¹) = (x i : ℝ) := by
    intro i
    rw [← Real.rpow_natCast_mul (by positivity), mul_inv_cancel₀ hp.ne', Real.rpow_one]
  simp_rw [heq] at he
  rw [← mul_sum, ← div_eq_inv_mul, le_div_iff₀ hp, mul_comm] at he
  exact_mod_cast he

end EightRows
