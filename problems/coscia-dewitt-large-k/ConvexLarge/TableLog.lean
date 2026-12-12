import ConvexLarge.FlatWords
import ConvexLarge.Factorial

/-! The factorial for the last KC unrestricted positions cancels
the logarithmic part of the end loss. -/
namespace ConvexLarge.Flat
open Real

variable {K C D S : ℕ}

theorem log_tables (hK : 0 < K) (hC : 0 < C) (hS : K ≤ S) :
    (S:ℝ)*C*(1+log K) - K*C - S*(1+log C) ≤ log (Fintype.card (Table K C S)) := by
  let A := Fintype.card (Table K C S)
  have hc : (0:ℝ) < C := by exact_mod_cast hC
  have hk : (0:ℝ) < K := by exact_mod_cast hK
  have hp : (0:ℝ) < K*C := mul_pos hk hc
  have hl : (K*C)^((S-K)*C)*(K*C).factorial ≤ A*C.factorial^S :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ _) _)).trans (tables_count hC hS)
  have hh : ((K:ℝ)*C)^((S-K)*C) * (K*C).factorial ≤ A*(C.factorial:ℝ)^S := by
    exact_mod_cast hl
  have ha : 0 < (A:ℝ) :=
    pos_of_mul_pos_left ((mul_pos (pow_pos hp _) (fact_pos _)).trans_le hh)
      (pow_nonneg (fact_pos _).le _)
  have hv := log_le_log (mul_pos (pow_pos hp _) (fact_pos _)) hh
  rw [log_mul (by positivity) (fact_pos _).ne',
    log_mul ha.ne' (pow_pos (fact_pos C) S).ne',log_pow,log_pow,log_mul hk.ne' hc.ne',
    Nat.cast_mul,Nat.cast_sub hS] at hv
  have hm := (log_factorial (K*C) (Nat.mul_pos hK hC)).1
  rw [Nat.cast_mul,log_mul hk.ne' hc.ne'] at hm
  have hn := mul_le_mul_of_nonneg_left (log_factorial C hC).2 (Nat.cast_nonneg S)
  change _ ≤ log (A:ℝ)
  linarith only [hv,hm,hn]

end ConvexLarge.Flat
