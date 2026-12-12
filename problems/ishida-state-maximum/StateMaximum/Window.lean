import StateMaximum.Tilt

/-!
Numerical choices for the finite lower bound. Let m be a lower
integer approximation to log h, and choose K with m+1 <= 2^K <=
2(m+1). Only the lower inequality and K<=m are needed.
-/

open Finset Real
open scoped Classical
noncomputable section

namespace StateMaximum.RandomBlock

structure Window (h m K : ℕ) : Prop where
  large : 100000 ≤ m
  lo : exp m ≤ h
  hi : (h:ℝ) ≤ exp ((m:ℝ)+1)
  log2_lo : m+1 ≤ 2^K
  log2_hi : K ≤ m

def cut (h m K : ℕ) := h - (m + 40000 + K)
def before (h m : ℕ) := h * (m-8)
def after (h m : ℕ) := h * (m+8)
def rate : ℝ := 1/1000
def shift (h : ℕ) : ℝ := rate / ((h:ℝ)+1)

theorem exp_ge_two (s : ℕ) : (2:ℝ)^s ≤ exp s := by
  have he : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1:ℝ)]
  have hs := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) he s
  simpa [← exp_nat_mul] using hs

theorem exp_le_three (s : ℕ) : exp s ≤ (3:ℝ)^s := by
  have he : exp 1 ≤ 3 := by
    have hu := abs_exp_sub_one_le (x := 1) (by simp)
    rw [abs_one] at hu
    linarith [le_abs_self (exp 1 - 1)]
  have hs := pow_le_pow_left₀ (exp_nonneg _) he s
  simpa [← exp_nat_mul] using hs

theorem exp_neg_bound (s : ℕ) : exp (-(s:ℝ)) ≤ 1 / 2^s := by
  rw [exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by positivity) (exp_ge_two s)

theorem shift_pos (h : ℕ) : 0 < shift h := by unfold shift rate; positivity

theorem shift_scale (h : ℕ) : ((h:ℝ)+1) * shift h = rate := by
  unfold shift
  exact mul_div_cancel₀ _ (by positivity)

namespace Window
variable {h m K : ℕ} (W : Window h m K)

include W

theorem size : 10000*m^2 ≤ h := by
  have hl : (60000:ℝ) ≤ m := by exact_mod_cast (show 60000 ≤ m by have := W.large; omega)
  have he := sum_le_exp_of_nonneg (Nat.cast_nonneg m) 4
  have hf := single_le_sum (f := fun i : ℕ => (m:ℝ)^i / ↑(Nat.factorial i))
    (fun _ _ => by positivity) (show 3 ∈ range 4 by decide)
  have hg := hf.trans he
  norm_num [Nat.factorial] at hg
  have hu : 10000*(m:ℝ)^2 ≤ h := by
    linarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg (m:ℝ)),hg,W.lo]
  exact_mod_cast hu

theorem linear : 10000*m ≤ h :=
  le_trans (Nat.mul_le_mul_left _ (by
    have hm : 1 ≤ m := by have := W.large; omega
    nlinarith : m ≤ m^2)) W.size

theorem positive : 0 < h := by have := W.large; have := W.linear; omega

omit W in
theorem cut_hi : cut h m K ≤ h := by exact Nat.sub_le _ _

theorem cut_lo : h+1 ≤ cut h m K + 4*m := by
  have := W.large
  have := W.log2_hi
  unfold cut
  omega

theorem cut_half : h ≤ 2 * cut h m K := by
  have := W.linear
  have := W.cut_lo
  omega

theorem cut_pos : 1 < cut h m K := by
  have := W.cut_half
  have := W.large
  have := W.linear
  omega

theorem cut_end : cut h m K + (m+40000+K) = h := by
  unfold cut
  apply Nat.sub_add_cancel
  have := W.linear
  have := W.large
  have := W.log2_hi
  omega

theorem gap : h - (cut h m K + m) = 40000 + K := by
  have := W.cut_end
  omega

theorem first_horizon : (before h m : ℝ) = (h:ℝ)*((m:ℝ)-8) := by
  have hm : 8 ≤ m := by have := W.large; omega
  unfold before
  rw [Nat.cast_mul,Nat.cast_sub hm]
  norm_num

end Window
end StateMaximum.RandomBlock
