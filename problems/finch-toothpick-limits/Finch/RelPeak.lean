import Finch.Variance

namespace Finch

noncomputable section

theorem scale_tail {k u r : ℕ} (hk : k ≤ u) (hu : u ≤ r) :
    (tail A r (2^(u-k)):ℝ) = ((3:ℝ)/4)^k * tail A r (2^u) := by
  rw [standard.tail_dyadic (le_trans (Nat.sub_le _ _) hu), standard.tail_dyadic hu,
    show r-(u-k) = r-u+k by omega,pow_add]
  push_cast
  norm_num
  have he : (4:ℝ)^u = 4^k * 4^(u-k) := by rw [←pow_add,Nat.add_sub_of_le hk]
  rw [he,div_pow]
  field_simp
  ring

theorem peak_relative {k r : ℕ} (hr : 3*2^(2*k+3) ≤ r) :
    |(peak r:ℝ)/(tail A r (r/3):ℝ)-1| ≤ 3*((3:ℝ)/4)^k := by
  let t := r/3
  let u := Nat.log 2 t
  have ht₀ : 2^(2*k+3) ≤ t := by unfold t; omega
  have ht₁ : 0 < t := lt_of_lt_of_le (by positivity) ht₀
  have hu₀ : 2*k+3 ≤ u := Nat.le_log_of_pow_le (by decide : 1 < 2) ht₀
  have hu₁ : 2^u ≤ t := Nat.pow_log_le_self _ ht₁.ne'
  have hu₂ : t < 2^(u+1) := Nat.lt_pow_succ_log_self (by decide) t
  have hu₃ : (u+1)^2 ≤ r := by
    have := scale_square u
    unfold t at hu₁
    omega
  have hu₄ : u ≤ r := by nlinarith
  have hh : r ≤ (2^(u-k))^2 := by
    rw [←pow_mul]
    refine le_trans (b := 2^(u+3)) ?_ (pow_le_pow_right₀ (by decide) (by omega))
    rw [pow_add,show (2:ℕ)^3 = 8 by decide]
    rw [pow_succ] at hu₂
    unfold t at hu₂
    omega
  have hh' := peak_error hu₂ hu₃ (by unfold t at ht₁; omega) hh
  rw [scale_tail (by omega : k ≤ u) hu₄] at hh'
  have hu : (tail A r (2^u):ℝ) ≤ tail A r t := by
    exact_mod_cast standard.tail_mono (r:=r) hu₁
  have hp : (0:ℝ) < tail A r t := by
    apply lt_of_lt_of_le _ hu
    rw [standard.tail_dyadic hu₄]
    positivity
  change |(peak r:ℝ)/(tail A r t:ℝ)-1| ≤ _
  rw [div_sub_one hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp,mul_assoc]
  exact le_trans hh' (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu
    (by positivity)) (by norm_num))

end
end Finch
