import StateMaximum.Window
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log

/-! No numerical search or existence assumptions enter the choice
of scales. The site count h only needs log h >= 100000. -/

open Real
noncomputable section

namespace StateMaximum.RandomBlock

def magnitude (h : ℕ) := ⌊Real.log h⌋₊
def levels (h : ℕ) := Nat.log 2 (magnitude h) + 1

theorem log_window {h : ℕ} (hh : exp 100000 ≤ h) :
    Window h (magnitude h) (levels h) := by
  have hp := lt_of_lt_of_le (exp_pos _) hh
  have he : (100000:ℝ) ≤ Real.log h := by rwa [← exp_le_exp,exp_log hp]
  have hm : 100000 ≤ magnitude h := Nat.le_floor (by norm_num; exact he)
  refine ⟨hm,?_,?_,Nat.lt_pow_succ_log_self (by decide : (1:ℕ)<2) _,
    Nat.log_lt_self 2 (by omega)⟩
  · have hu := exp_le_exp_of_le (Nat.floor_le (show 0 ≤ Real.log h by linarith))
    rwa [exp_log hp] at hu
  · have hu := exp_le_exp_of_le (Nat.lt_floor_add_one (Real.log h)).le
    rwa [exp_log hp] at hu

end StateMaximum.RandomBlock
