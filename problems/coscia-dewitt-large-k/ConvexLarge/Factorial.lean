import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Elementary two-sided estimates for the logarithm of a factorial. -/
namespace ConvexLarge
open Real

variable {x y : ℝ}

theorem log_step (hx : 0 < x) (hy : 0 < y) : x*(log y-log x) ≤ y-x := by
  have hh := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hy hx)) hx.le
  rwa [log_div hy.ne' hx.ne',mul_sub x (y/x) 1,mul_div_cancel₀ _ hx.ne',mul_one] at hh

theorem fact_pos (n : ℕ) : 0 < (n.factorial:ℝ) := by
  exact_mod_cast Nat.factorial_pos n

theorem log_factorial (n : ℕ) (hn : 0 < n) :
    (n:ℝ)*(log n-1) ≤ log n.factorial ∧
    log n.factorial ≤ (n:ℝ)*(log n-1)+1+log n := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hp : (0:ℝ) < n := by exact_mod_cast hn
    have hh : (0:ℝ) < n+1 := by positivity
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,log_mul hh.ne' (fact_pos n).ne']
    exact ⟨by linarith [log_step hp hh],by linarith [log_step hh hp]⟩

end ConvexLarge
