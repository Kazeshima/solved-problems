import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Sqrt

/-! The boundary cost is subexponential. -/
namespace ConvexPatterns
open Filter Topology

theorem six_power {t : ℝ} (ht : 1 < t) :
    ∀ᶠ m : ℕ in atTop, ((m:ℝ)+1)^6 ≤ t^m := by
  have hh := (tendsto_pow_const_div_const_pow_of_one_lt 6 ht).eventually
    (gt_mem_nhds (show (0:ℝ) < 1 / 64 by norm_num))
  filter_upwards [hh,eventually_ge_atTop 1] with m hm hm'
  change (m:ℝ)^6 / t^m < 1 / 64 at hm
  have hpos : 0 < t^m := pow_pos (by linarith) _
  have := (div_lt_div_iff₀ hpos (by norm_num : (0:ℝ) < 64)).mp hm
  have hmℝ : (1:ℝ) ≤ m := by exact_mod_cast hm'
  apply le_trans (pow_le_pow_left₀ (by positivity) (show (m:ℝ)+1 ≤ 2*m by linarith) 6)
  rw [mul_pow]
  linarith

theorem subexponential {t : ℝ} (ht : 1 < t) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^(2*n.sqrt+1) ≤ t^n := by
  obtain ⟨m,hm⟩ := eventually_atTop.1 (six_power ht)
  filter_upwards [eventually_ge_atTop (m*m),eventually_ge_atTop (1:ℕ)] with n hn hn'
  have hb : (n:ℝ) ≤ ((n.sqrt:ℝ)+1)^2 := by exact_mod_cast (Nat.lt_succ_sqrt' n).le
  have hh := hm n.sqrt (Nat.le_sqrt.mpr hn)
  have hl : 1 ≤ n.sqrt := Nat.le_sqrt.mpr hn'
  calc
    _ ≤ (((n.sqrt:ℝ)+1)^2)^(2*n.sqrt+1) := pow_le_pow_left₀ (by positivity) hb _
    _ ≤ (((n.sqrt:ℝ)+1)^6)^n.sqrt := by
      rw [← pow_mul,← pow_mul]
      exact pow_le_pow_right₀ (by simp) (by omega)
    _ ≤ (t^n.sqrt)^n.sqrt := pow_le_pow_left₀ (by positivity) hh _
    _ ≤ t^n := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ ht.le (Nat.sqrt_le _)

end ConvexPatterns
