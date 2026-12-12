import ConvexLarge.Capacity
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Round the continuous scale to an integer, losing a factor at
most two. -/
namespace ConvexLarge
open Real

variable {a : ℝ} {k d : ℕ}

theorem one_log (hk : 4 ≤ k) : 1 ≤ log k := by
  have hh : ((2:ℕ):ℝ)^2 ≤ k := by exact_mod_cast hk
  have h := log_le_log (by positivity) hh
  rw [log_pow] at h
  have hl := half_log (by decide : 2 ≤ 2)
  norm_num at h hl
  linarith

theorem integer_scale (hd : 1 ≤ d) (ha : 1 ≤ a) (hk : 4 ≤ k)
    (hb : a*2^d*log k ≤ k) :
    ∃ t : ℕ, 2 ≤ t ∧ a*(t:ℝ)^d*log t ≤ k ∧
      1/(t:ℝ) ≤ 2*(a*log k/k)^((d:ℝ)⁻¹) := by
  let x := ((k:ℝ)/(a*log k))^((d:ℝ)⁻¹)
  have hc : 1 ≤ a*log k := by
    simpa using mul_le_mul ha (one_log hk) zero_le_one (zero_le_one.trans ha)
  have hp := zero_lt_one.trans_le hc
  have hk' : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hx : 0 < x := Real.rpow_pos_of_pos (div_pos hk' hp) _
  have hx' : x^d=k/(a*log k) :=
    rpow_inv_natCast_pow (div_pos hk' hp).le (by omega)
  have h₂ : (2:ℝ) ≤ x := by
    rw [← pow_le_pow_iff_left₀ (by norm_num) hx.le (show d ≠ 0 by omega),hx',le_div_iff₀ hp]
    linarith only [hb]
  let t := ⌊x⌋₊
  have ht : 2 ≤ t := Nat.le_floor (by norm_num; exact h₂)
  have hu : (t:ℝ) ≤ x := Nat.floor_le hx.le
  have ht' : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have hs : (t:ℝ)^d ≤ k/(a*log k) := hx' ▸ pow_le_pow_left₀ ht'.le hu d
  have hl : (t:ℝ) ≤ k := by
    have hh := pow_le_pow_right₀ (show (1:ℝ) ≤ t by exact_mod_cast (show 1 ≤ t by omega)) hd
    rw [pow_one] at hh
    exact hh.trans (hs.trans (div_le_self hk'.le hc))
  refine ⟨t,ht,?_,?_⟩
  · have hh := (le_div_iff₀ hp).mp hs
    have hv := mul_le_mul_of_nonneg_left (log_le_log ht' hl)
      (by positivity : 0 ≤ a*(t:ℝ)^d)
    linarith only [hh,hv]
  have hi : (a*log k/k)^((d:ℝ)⁻¹)=x⁻¹ := by
    unfold x
    rw [← inv_rpow (div_pos hk' hp).le,inv_div]
  rw [hi,← div_eq_mul_inv,div_le_div_iff₀ ht' hx,one_mul]
  have ht'' : (2:ℝ) ≤ t := by exact_mod_cast ht
  have hu' : x < t+1 := Nat.lt_floor_add_one _
  linarith

end ConvexLarge
