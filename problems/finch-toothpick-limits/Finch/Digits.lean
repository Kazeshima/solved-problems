import Finch.Bounds

namespace Finch

open Filter

/- The search in check.py supplies two integers and a depth. The kernel
recomputes the entire cover and witness inequalities from scratch. -/

def m101 : ℕ :=
  45130582845312213589640134228040012351020413832995830397591293369833107625221692638319166566321348141

def p101 : ℕ :=
  29488281269776826639230433809397010834524125109722548633246838246543415342870100735823375652626674666563408025247191772589

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 20000 in
theorem lowerCheck : cut m101 (10^101) 337 1 1 3 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 20000 in
theorem upperCheck : 0 < p101 ∧ p101 < 2^404 ∧
    2*10^101*(sample 404 p101).1 < 3*(m101+1)*p101^2 := by decide +kernel

theorem digits :
    liminf (scaled T) atTop ∈ Set.Ico ((m101:ℝ)/10^101) (((m101:ℝ)+1)/10^101) := by
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using interval_of_certificate lowerCheck upperCheck (by positivity)

def u100 : ℕ :=
  9026116569062442717928026845608002470204082766599166079518258673966621525044338527663833313264269628

theorem digits_U :
    liminf (scaled U) atTop ∈ Set.Ico ((u100:ℝ)/10^100) (((u100:ℝ)+1)/10^100) := by
  rw [finch]
  obtain ⟨hl,hu⟩ := digits
  constructor
  · exact le_trans (by norm_num [m101,u100]) (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 2))
  · exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hu (by norm_num : (0:ℝ) < 2)) (by norm_num [m101,u100])

end Finch
