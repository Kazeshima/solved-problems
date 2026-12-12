import ConvexLarge.Integer
import ConvexLarge.Floor

/-! Explicit bounds on both normalized rates. -/
namespace ConvexLarge
open ConvexGrowth Real

variable {k : ℕ}

theorem lower_uniform_log (hk : 4 ≤ k) (hb : 768*log k ≤ k) :
    -(46*(48*log k/k)^((1:ℝ)/4)) ≤ log (rate k/k) := by
  obtain ⟨t,ht,hu,hv⟩ := integer_scale (d:=4) (a:=48)
    (by decide) (by norm_num) hk (by norm_num; exact hb)
  apply le_trans _ (lower_scale ht (by omega) hu)
  norm_num [one_div] at hv ⊢
  rw [div_eq_mul_inv]
  linarith only [hv]

theorem lower_uniform (hk : 4 ≤ k) (hb : 768*log k ≤ k) :
    1-46*(48*log k/k)^((1:ℝ)/4) ≤ rate k/k := by
  have hp := rate_pos (show 3 ≤ k by omega)
  have hq : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  linarith only [lower_uniform_log hk hb,log_le_sub_one_of_pos (div_pos hp hq)]

theorem upper_uniform_log (hk : 4 ≤ k) (hb : 4*log k ≤ k) :
    log (upper k/k) ≤ 28*√(log k/k) := by
  obtain ⟨t,ht,hu,hv⟩ := integer_scale (d:=2) (a:=1)
    (by decide) (by norm_num) hk (by norm_num; exact hb)
  rw [one_mul] at hu
  apply le_trans (upper_scale ht (by omega) hu)
  rw [sqrt_eq_rpow]
  norm_num [one_div] at hv ⊢
  rw [div_eq_mul_inv]
  linarith only [hv]

theorem upper_uniform (hk : 4 ≤ k) (hb : 4*log k ≤ k) :
    upper k/k ≤ exp (28*√(log k/k)) := by
  have hp := upper_pos (show 3 ≤ k by omega)
  have hq : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  exact (log_le_iff_le_exp (div_pos hp hq)).mp (upper_uniform_log hk hb)

end ConvexLarge
