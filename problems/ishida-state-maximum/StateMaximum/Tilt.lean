import StateMaximum.Spread

/-!
Scalar inequalities for the two-sided exponential potential. The
positive and negative tails are handled together so signed samples
will require just one common shift before applying the sampling bound.
-/

open Finset Real
open scoped Classical
noncomputable section

namespace StateMaximum.Allocation

def slope (x : ℝ) : ℝ := exp x - exp (-x)
def jump (a x : ℝ) : ℝ := energy (x+a) - energy x

theorem energy_pos (x : ℝ) : 0 < energy x := add_pos (exp_pos _) (exp_pos _)
theorem slope_upper (x : ℝ) : slope x ≤ energy x := by
  unfold slope energy
  linarith [exp_nonneg (-x)]

theorem slope_mono : Monotone slope := by
  intro x y h
  exact sub_le_sub (exp_monotone h) (exp_monotone (neg_le_neg h))

theorem jump_mono {a : ℝ} (ha : 0 ≤ a) : Monotone (jump a) := by
  intro x y h
  have hp := mul_le_mul_of_nonneg_right (exp_le_exp_of_le h)
    (sub_nonneg.mpr (one_le_exp ha))
  have hn := mul_le_mul_of_nonpos_right (exp_le_exp_of_le (neg_le_neg h))
    (sub_nonpos.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr ha)))
  unfold jump energy
  rw [exp_add,exp_add,neg_add,neg_add,exp_add,exp_add]
  linarith

theorem exp_linear {x : ℝ} (h : |x| ≤ 1) : exp x ≤ 1+x+x^2 :=
  by linarith [le_abs_self (exp x - 1 - x),abs_exp_sub_one_sub_id_le h]

theorem own_shift {u : ℝ} (hu : 0 ≤ u) (hv : u ≤ 1) (x : ℝ) :
    energy (x-u) ≤ energy x - u * slope x + u^2 * energy x := by
  have hu' : |u| ≤ 1 := (abs_of_nonneg hu).trans_le hv
  have hn := mul_le_mul_of_nonneg_left (exp_linear (x := -u) (by rwa [abs_neg]))
    (exp_nonneg x)
  have hp := mul_le_mul_of_nonneg_left (exp_linear hu') (exp_nonneg (-x))
  unfold energy slope
  rw [sub_eq_add_neg,neg_add,neg_neg,exp_add,exp_add]
  linarith

theorem slope_shift {u : ℝ} (hu : 0 ≤ u) (hv : u ≤ 1) (x : ℝ) :
    slope x - 2*u * energy x ≤ slope (x-u) := by
  have hp := mul_le_mul_of_nonneg_left (add_one_le_exp (-u)) (exp_nonneg x)
  have he : exp u ≤ 1+2*u := by
    have := exp_linear ((abs_of_nonneg hu).trans_le hv)
    nlinarith
  have hn := mul_le_mul_of_nonneg_left he (exp_nonneg (-x))
  unfold slope energy
  rw [sub_eq_add_neg x u,neg_add,neg_neg,exp_add,exp_add]
  linarith [mul_nonneg hu (exp_nonneg x)]

theorem energy_shift {u : ℝ} (hu : 0 ≤ u) (hv : u ≤ 1/2) (x : ℝ) :
    energy (x-u) ≤ 2 * energy x := by
  have hp := mul_le_mul_of_nonneg_left (exp_le_one_iff.mpr (neg_nonpos.mpr hu))
    (exp_nonneg x)
  have he : exp u ≤ 2 := by
    have := exp_linear ((abs_of_nonneg hu).trans_le (show u ≤ 1 by linarith))
    nlinarith
  have hn := mul_le_mul_of_nonneg_left he (exp_nonneg (-x))
  unfold energy
  rw [sub_eq_add_neg,neg_add,neg_neg,exp_add,exp_add]
  linarith [exp_nonneg x]

theorem jump_simple {a u : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1/2) (hu : 0 ≤ u) (x : ℝ) :
    jump a (x-u) ≤ energy x := by
  have hp : exp a ≤ 2 := by
    have := exp_linear ((abs_of_nonneg ha).trans_le (show a ≤ 1 by linarith))
    nlinarith
  have he := mul_le_mul_of_nonneg_left hp (exp_nonneg (x-u))
  have hm := exp_le_exp_of_le (show x-u ≤ x by linarith)
  have hn := exp_le_exp_of_le (show -(x-u+a) ≤ -(x-u) by linarith)
  unfold jump energy
  rw [exp_add (x-u) a]
  linarith [exp_nonneg (-x)]

theorem jump_shift {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1/2) (x : ℝ) :
    jump a (x+a) ≤ a * slope x + 4*a^2 * energy x := by
  have hv : |2*a| ≤ 1 := by rw [abs_of_nonneg (by linarith : 0 ≤ 2*a)]; linarith
  have hp := mul_le_mul_of_nonneg_left
    (sub_le_sub (exp_linear hv) (add_one_le_exp a)) (exp_nonneg x)
  have hn := mul_le_mul_of_nonneg_left
    (sub_le_sub (exp_linear (x := -(2*a)) (by rwa [abs_neg])) (add_one_le_exp (-a)))
    (exp_nonneg (-x))
  unfold jump energy slope
  rw [show x+a+a = x + 2*a by ring,neg_add,neg_add,exp_add,exp_add,exp_add,exp_add]
  linarith

theorem slope_pair (x y : ℝ) :
    2 * slope (min x y) = slope x + slope y - variation x y := by
  unfold slope variation
  rcases le_total x y with h | h
  · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr (exp_monotone h)),
      abs_of_nonneg (sub_nonneg.mpr (exp_monotone (neg_le_neg h)))]
    ring
  · rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr (exp_monotone h)),
      abs_of_nonpos (sub_nonpos.mpr (exp_monotone (neg_le_neg h)))]
    ring

end StateMaximum.Allocation
