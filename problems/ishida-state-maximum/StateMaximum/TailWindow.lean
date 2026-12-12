import StateMaximum.Scales
import StateMaximum.Geometric
import StateMaximum.Thresholds
import StateMaximum.OverflowCriterion

/-!
Numerical hypotheses for the initial high-rank fraction, the remaining
integer thresholds, and the total outside loss. Constants are chosen
for simple verification, without attempting to optimize them.
-/

open Finset Real StateMaximum.Allocation
noncomputable section

namespace StateMaximum.RandomBlock.Window
variable {h m K : ℕ} (W : Window h m K)
include W

theorem cost :
    LossOK (den (Fin h)) h (before h m) m 10000000000 rate (shift h) := by
  have he := loss_sum_bound (a := rate) (by unfold rate; norm_num) (shift h) (before h m) m
  have hh : exp (rate*((m:ℝ)+2) - shift h*((before h m:ℝ)+1)) ≤ 2 := by
    refine le_trans (exp_le_exp_of_le (y := 11/1000) ?_) ?_
    · have ht := W.shift_before
      unfold rate at *
      linarith
    · have hu := exp_linear (x := 11/1000) (by rw [abs_of_nonneg (by positivity)]; norm_num)
      linarith
  have hu : lossScale (before h m) m rate (shift h) ≤ 2000000 := by
    have := he.trans hh
    unfold rate at *
    linarith
  unfold LossOK
  rw [denom]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right hu (show (0:ℝ) ≤ h+1 by positivity),
    W.m_real,W.h_real]

omit W in
private theorem initial_sum :
    (∑ t ∈ range (after h m), exp (shift h*((t:ℝ)+1) - rate*((m:ℝ)+40000))) ≤
      1000*((h:ℝ)+1) / 2^39 := by
  have he := exp_sum_bound (shift h) (rate*((m:ℝ)+40000)) (after h m)
  have ht : shift h * ((after h m:ℝ)+1) - rate*((m:ℝ)+40000) ≤ -(39:ℝ) := by
    have hs := shift_after h m
    unfold rate at *
    linarith
  have hu := he.trans (exp_le_exp_of_le ht)
  have hv := exp_neg_bound 39
  norm_num only [Nat.cast_ofNat] at hv
  have hs := hu.trans hv
  have hn := mul_le_mul_of_nonneg_left hs (show (0:ℝ) ≤ h+1 by positivity)
  rw [← mul_assoc,shift_scale] at hn
  unfold rate at hn ⊢
  linarith only [hn]

theorem overflow : OverflowOK (den (Fin h)) (cut h m K) (after h m)
    (m+40000) K (limits h) rate (shift h) := by
  refine ⟨?_,fun j _ => limit_decay W.cut_half j,limit_zero W⟩
  rw [denom,Nat.cast_add,Nat.cast_ofNat]
  have hb : (h:ℝ) ≤ 2*cut h m K := by exact_mod_cast W.cut_half
  have hc : (cut h m K:ℝ) ≤ h := by exact_mod_cast (Nat.sub_le h (m+40000+K))
  have hl : (h:ℝ) ≤ 1024 * ((limits h 0:ℝ)+1) := by
    have hu := (limit_upper h 0).le
    rw [show divisor 0 = 1024 by decide] at hu
    exact_mod_cast hu
  have hu := mul_le_mul_of_nonneg_right (initial_sum (h := h) (m := m))
    (show (0:ℝ) ≤ 96*((h:ℝ)+1) by positivity)
  have hv := mul_le_mul hb hl W.h_pos.le (by positivity)
  have hh : (65536:ℝ) ≤ h := by linarith [W.m_real,W.h_real]
  linarith only [hu,hv,hc,hh,mul_le_mul_of_nonneg_left hh W.h_pos.le]

end StateMaximum.RandomBlock.Window
