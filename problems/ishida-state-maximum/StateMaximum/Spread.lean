import Mathlib.Data.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
A finite centered exponential estimate. The mean-zero hypothesis
converts the signed difference on the left of the first lemma into
a one-point potential after summing over the other argument.
-/

open Finset Real
open scoped Classical
noncomputable section

namespace StateMaximum.Allocation

def energy (x : ℝ) : ℝ := exp x + exp (-x)
def variation (x y : ℝ) : ℝ := |exp x - exp y| + |exp (-x) - exp (-y)|

theorem variation_nonneg (x y : ℝ) : 0 ≤ variation x y :=
  add_nonneg (abs_nonneg _) (abs_nonneg _)

theorem variation_neg (x y : ℝ) : variation (-x) (-y) = variation x y := by
  simp only [variation,neg_neg,add_comm]

private theorem tangent (x y : ℝ) : (x-y)*exp y ≤ exp x - exp y := by
  have hm := mul_le_mul_of_nonneg_right (add_one_le_exp (x-y)) (exp_nonneg y)
  rw [← exp_add,sub_add_cancel] at hm
  linarith

theorem signed_spread {x : ℝ} (hx : 1 ≤ x) (y : ℝ) :
    (x-y) * exp x ≤ 3*x * variation x y := by
  have hp : 0 ≤ 3*x := by linarith
  by_cases h : y ≤ x
  · have hm := exp_le_exp_of_le h
    have hu : (x-y-2*x) * (exp x - exp y) ≤ |exp (-x) - exp (-y)| := by
      by_cases hg : 0 ≤ x-y-2*x
      · calc
          _ ≤ (x-y-2*x)*exp x := mul_le_mul_of_nonneg_left
              (sub_le_self _ (exp_nonneg _)) hg
          _ = (-y-x)*exp x := by ring
          _ ≤ exp (-y) - exp x := tangent _ _
          _ ≤ exp (-y) - exp (-x) := sub_le_sub_left (exp_le_exp_of_le (by linarith)) _
          _ ≤ _ := by rw [abs_sub_comm]; exact le_abs_self _
      · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hg)
          (sub_nonneg.mpr hm)) (abs_nonneg _)
    have hv := mul_le_mul_of_nonneg_right (show 1+2*x ≤ 3*x by linarith)
      (sub_nonneg.mpr hm)
    have hw := mul_le_mul_of_nonneg_right (show 1 ≤ 3*x by linarith)
      (abs_nonneg (exp (-x) - exp (-y)))
    rw [variation,abs_of_nonneg (sub_nonneg.mpr hm)]
    linarith [tangent x y]
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_ge h))
      (exp_nonneg x)) (mul_nonneg hp (variation_nonneg x y))

variable {ι : Type} [Fintype ι]

private theorem upper_point {x : ℝ} (hx : 1 ≤ x) (z : ι → ℝ)
    (hz : ∑ j, z j = 0) :
    (Fintype.card ι : ℝ) * energy x ≤
      3 * (∑ j, variation x (z j)) + 4 * (Fintype.card ι : ℝ) := by
  have hm := sum_le_sum (s := univ) (fun j _ => signed_spread hx (z j))
  rw [← sum_mul,← mul_sum,sum_sub_distrib,hz,sub_zero,sum_const,card_univ,nsmul_eq_mul] at hm
  have hu : (Fintype.card ι : ℝ) * exp x ≤ 3 * (∑ j, variation x (z j)) := by
    apply le_of_mul_le_mul_left _ (show 0 < x by linarith)
    linarith
  have hn := mul_le_mul_of_nonneg_left (exp_le_one_iff.mpr (show -x ≤ 0 by linarith))
    (Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ _)
  unfold energy
  linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]

theorem spread_point (x : ℝ) (z : ι → ℝ) (hz : ∑ j, z j = 0) :
    (Fintype.card ι : ℝ) * energy x ≤
      3 * (∑ j, variation x (z j)) + 4 * (Fintype.card ι : ℝ) := by
  by_cases hp : 1 ≤ x
  · exact upper_point hp z hz
  by_cases hn : 1 ≤ -x
  · have hu := upper_point hn (fun i => -z i) (by simp [hz])
    simpa only [variation_neg,show energy (-x) = energy x by simp [energy,add_comm]] using hu
  have he : exp 1 ≤ 3 := by
    have hu := abs_exp_sub_one_le (x := 1) (by simp)
    rw [abs_one] at hu
    linarith [le_abs_self (exp 1 - 1)]
  have hs : energy x ≤ 4 := by
    unfold energy
    rcases le_total x 0 with h | h
    · linarith [exp_le_one_iff.mpr h,exp_le_exp_of_le (le_of_not_ge hn)]
    · linarith [exp_le_one_iff.mpr (neg_nonpos.mpr h),exp_le_exp_of_le (le_of_not_ge hp)]
  have hu := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (Fintype.card ι))
  have hv : 0 ≤ ∑ j, variation x (z j) := sum_nonneg (fun _ _ => variation_nonneg _ _)
  linarith

/-- Equation (29) with both averages cleared. -/
theorem spread_bound (z : ι → ℝ) (hz : ∑ j, z j = 0) :
    (Fintype.card ι : ℝ) * (∑ i, energy (z i)) ≤
      3 * (∑ i, ∑ j, variation (z i) (z j)) + 4 * (Fintype.card ι : ℝ)^2 := by
  have hm := sum_le_sum (s := univ) (fun i _ => spread_point (z i) z hz)
  rw [← mul_sum,sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul] at hm
  linarith

end StateMaximum.Allocation
