import StateMaximum.Scales
import StateMaximum.CouponAlgebra
import StateMaximum.CouponCriterion

/-!
Coupon coverage between h(m-8) and h(m+8). These are deterministic
power inequalities used in the two applications of the sampling law.
-/

open Real StateMaximum.Allocation
noncomputable section

namespace StateMaximum.RandomBlock.Window
variable {h m K : ℕ} (W : Window h m K)
include W

private theorem early_time :
    (before h m:ℝ) / (cut h m K - 1 : ℝ) ≤ (m:ℝ) - 8 + 1/100 := by
  have hc : (1:ℝ) < cut h m K := by exact_mod_cast W.cut_pos
  rw [div_le_iff₀ (by linarith : 0 < (cut h m K:ℝ)-1),W.first_horizon]
  have hm : 0 ≤ (m:ℝ)-8 := by linarith [W.m_real]
  have he := mul_le_mul_of_nonneg_right W.gap_real hm
  have hf : (h:ℝ) ≤ 2*cut h m K := by exact_mod_cast W.cut_half
  linarith only [he,hf,W.h_big,W.m_real]

private theorem late_time :
    8 * (((h:ℝ)-1)^(after h m) * h) ≤ (h:ℝ)^after h m := by
  have hh : (1:ℝ) < h := by linarith [W.m_real,W.h_real]
  have he := coupon_power (x := (h:ℝ)) (c := 1) (by norm_num) (.inl hh) (after h m)
  have ht : -(1*(after h m:ℝ))/(h:ℝ) = -((m:ℝ)+8) := by
    unfold after
    rw [div_eq_iff W.h_pos.ne']
    push_cast
    ring
  rw [ht] at he
  have hs : (h:ℝ) * exp (-((m:ℝ)+8)) ≤ 1/8 := by
    refine (mul_le_mul_of_nonneg_right W.hi (exp_nonneg _)).trans ?_
    rw [← exp_add,show (m:ℝ)+1 + -(m+8) = -(7:ℝ) by ring]
    have hu := exp_neg_bound 7
    norm_num at hu
    linarith
  linarith only [mul_le_mul_of_nonneg_right he W.h_pos.le,
    mul_le_mul_of_nonneg_left hs (pow_nonneg W.h_pos.le (after h m))]

theorem coupon : CouponOK h (cut h m K) (before h m) (after h m) := by
  have hh : 2 ≤ h := by have := W.linear; have := W.large; omega
  have hb : 1 < cut h m K := W.cut_pos
  constructor
  · have hh1 : 0 < h-1 := by omega
    have hh2 : 0 < h := W.positive
    have hb' : 0 < cut h m K := by omega
    unfold couponDen
    positivity
  · have hz : (64:ℝ) ≤ h * exp (8-(m:ℝ)) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right W.lo (exp_nonneg _))
      rw [← exp_add,show (m:ℝ)+(8-m) = 8 by ring]
      have hu := exp_ge_two 8
      norm_num at hu
      linarith
    have hu := coupon_early_algebra (h := (h:ℝ)) (b := (cut h m K:ℝ))
      (by exact_mod_cast hh) (by exact_mod_cast hb) W.first_horizon W.early_time hz
    unfold couponDen couponNum
    apply (Nat.cast_le (α := ℝ)).mp
    push_cast [Nat.cast_sub (show 1 ≤ h by omega),Nat.cast_sub hh,
      Nat.cast_sub (show 1 ≤ cut h m K by omega)]
    exact hu
  · apply (Nat.cast_le (α := ℝ)).mp
    push_cast [Nat.cast_sub (show 1 ≤ h by omega)]
    exact W.late_time

end StateMaximum.RandomBlock.Window
