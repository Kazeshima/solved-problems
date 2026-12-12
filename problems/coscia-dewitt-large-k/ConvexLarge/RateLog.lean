import ConvexLarge.FlatLower
import ConvexLarge.LogUpper
import ConvexLarge.Scales

/-! Logarithmic estimates for the lift and the choice of bin size. -/
namespace ConvexLarge
open ConvexGrowth Real

variable {m k K C F : ℕ}

theorem Flat.log_lift (hm : 0 < m) (hf : 0 < F)
    (h : (F:ℝ) * m.factorial ≤ rate k ^ m) :
    log F + (m:ℝ)*(log m-1) ≤ m*log (rate k) := by
  have hp : (0:ℝ) < F := by exact_mod_cast hf
  have hh := log_le_log (mul_pos hp (fact_pos m)) h
  rw [log_mul (by positivity) (fact_pos m).ne',log_pow] at hh
  exact (add_le_add_left (log_factorial m hm).1 _).trans hh

theorem log_scale (hm : 0 < m) (hk : 3 ≤ k)
    (hs : k ≤ (m+4*(C+2))*(K+3)) :
    (m:ℝ)*(log k-log m-log ((K:ℝ)+3)) ≤ 4*((C:ℝ)+2) := by
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  have hq : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hh : (k:ℝ) ≤ ((m:ℝ)+4*((C:ℝ)+2))*((K:ℝ)+3) := by exact_mod_cast hs
  have hl := log_step (show (0:ℝ) < m*((K:ℝ)+3) by positivity) hq
  rw [log_mul hp.ne' (by positivity)] at hl
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < K+3 by positivity)
  linarith only [hl,hh]

end ConvexLarge
