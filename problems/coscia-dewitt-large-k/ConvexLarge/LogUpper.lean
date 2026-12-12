import ConvexLarge.Ceiling
import ConvexGrowth.Replicate

/-! Uniform upper estimate with both normalization and rounding
cost explicit. -/
namespace ConvexLarge
open Filter ConvexPatterns ConvexGrowth Real

variable {m k : ℕ}

theorem rate_le_upper (hk : 0 < k) : rate k ≤ upper k :=
  liminf_le_limsup (root_upper_bdd hk) (root_lower_bdd k)

theorem rate_pos (hk : 3 ≤ k) : 0 < rate k :=
  zero_lt_one.trans (one_lt_rate hk)

theorem upper_pos (hk : 3 ≤ k) : 0 < upper k :=
  (rate_pos hk).trans_le (rate_le_upper (by omega))

theorem log_cost (hk : 0 < k) :
    log (ceilingRate k) ≤ log ((k:ℝ)+1)+1 := by
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  rw [ceilingRate,log_div (by positivity) (by positivity),log_pow,log_pow,Nat.cast_succ]
  linarith [log_step hp (show (0:ℝ) < k+1 by positivity)]

theorem log_bin (hm : 0 < m) :
    log (binRoot m) ≤ log m-1 + (1+log m)/m := by
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  rw [binRoot,log_rpow (fact_pos m),← div_eq_inv_mul,div_le_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne']
  linarith [(log_factorial m hm).2]

theorem log_upper (hk : 3 ≤ k) (hm : 0 < m) :
    log (upper k/k) ≤ 5*(m:ℝ)/k + (1+log m)/m := by
  let r := k/m+4
  have hr : 1 ≤ r := Nat.succ_pos _
  have kp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have mp : (0:ℝ) < m := by exact_mod_cast hm
  have h := log_le_log (upper_pos hk) (upper_rate (by omega) hm)
  change log (upper k) ≤ log (ceilingRate r * binRoot m) at h
  have hb : 0 < binRoot m := zero_lt_one.trans_le (one_le_binRoot m)
  rw [log_mul (ceiling_pos hr).ne' hb.ne'] at h
  have hu : (r+1:ℝ)*m ≤ k+5*(m:ℝ) := by
    have hh : (r+1)*m ≤ k+5*m := by
      unfold r
      rw [Nat.add_assoc,Nat.add_mul,Nat.mul_comm (k/m)]
      exact Nat.add_le_add_right (Nat.mul_div_le k m) _
    exact_mod_cast hh
  have hl := log_step kp (show (0:ℝ) < (r+1:ℝ)*m by positivity)
  rw [log_mul (by positivity) mp.ne'] at hl
  have hh : log ((r:ℝ)+1)+log m-log k ≤ 5*(m:ℝ)/k := by
    rw [le_div_iff₀ kp,mul_comm]
    exact hl.trans (by linarith)
  rw [log_div (upper_pos hk).ne' kp.ne']
  linarith [log_bin hm,log_cost hr]

end ConvexLarge
