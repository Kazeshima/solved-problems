import ConvexLarge.Scales
import ConvexLarge.Factorial
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.GCongr

/-! A single integer scale t controls all three sources of loss. -/
namespace ConvexLarge
open Real

noncomputable def capacity (t : ℕ) := ⌊(t:ℝ)*log t⌋₊+1

variable {t k : ℕ}

theorem capacity_pos (t : ℕ) : 0 < capacity t := Nat.succ_pos _

theorem half_log (ht : 2 ≤ t) : (1:ℝ)/2 ≤ log t := by
  have hh : (2:ℝ) ≤ t := by exact_mod_cast ht
  have h := log_step (by norm_num : (0:ℝ) < 2) (by norm_num : (0:ℝ) < 1)
  rw [log_one] at h
  linarith [log_le_log (by norm_num : (0:ℝ) < 2) hh]

theorem capacity_bounds (ht : 2 ≤ t) :
    (t:ℝ)*log t ≤ capacity t ∧ (capacity t:ℝ) ≤ t*log t+1 ∧
    log (capacity t) ≤ 2*log t := by
  have hp : (2:ℝ) ≤ t := by exact_mod_cast ht
  have hq : (0:ℝ) < t := by linarith
  have hh : 0 < (capacity t:ℝ) := by exact_mod_cast capacity_pos t
  have hu : (capacity t:ℝ) ≤ t*log t+1 := by
    rw [capacity,Nat.cast_succ]
    exact add_le_add_right (Nat.floor_le (mul_nonneg hq.le (log_natCast_nonneg t))) _
  refine ⟨?_,hu,?_⟩
  · rw [capacity,Nat.cast_succ]
    exact (Nat.lt_floor_add_one _).le
  have hs : (capacity t:ℝ) ≤ (t:ℝ)^2 := by
    linarith [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hq) hq.le]
  have hl := log_le_log hh hs
  rwa [log_pow,Nat.cast_ofNat] at hl

theorem scale_budget (ht : 2 ≤ t) (hk : 48*(t:ℝ)^4*log t ≤ k) :
    (t^2+1)*quantum t (capacity t) ≤ k := by
  have hp : (2:ℝ) ≤ t := by exact_mod_cast ht
  have hh := half_log ht
  have hq : 1 ≤ (t:ℝ)*log t :=
    le_trans (by norm_num : (1:ℝ) ≤ 2*(1/2)) (mul_le_mul hp hh (by norm_num) (by positivity))
  have hs : (capacity t:ℝ)+2 ≤ 4*((t:ℝ)*log t) := by linarith [(capacity_bounds ht).2.1]
  have hd : (t:ℝ)^2+1 ≤ 2*(t:ℝ)^2 := by nlinarith
  have hu : (t:ℝ)+3 ≤ 3*t := by linarith
  have h : ((t:ℝ)^2+1)*(2*((capacity t:ℝ)+2)*(t+3)) ≤ k := by
    calc
      _ ≤ 2*(t:ℝ)^2*(2*(4*(t*log t))*(3*t)) := by gcongr
      _ = 48*(t:ℝ)^4*log t := by ring
      _ ≤ _ := hk
  unfold quantum
  exact_mod_cast h

end ConvexLarge
