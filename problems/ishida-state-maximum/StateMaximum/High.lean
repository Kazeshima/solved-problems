import StateMaximum.Moment
import Mathlib.Tactic.NormNum

/-!
Numerical consequences of the moment inequality. Only histories with
at most three occupied receivers need the separate reduction at n=6.
-/

open Finset
open StableMatching
namespace StateMaximum

theorem six_high (I : Market 6) :
    (I.occupancy 4).card ≤ 267 ∧ (I.occupancy 5).card ≤ 31 ∧
      (I.occupancy 6).card ≤ 1 := by
  have h4 : 2 * (I.occupancy 4).card ≤ 534 := I.occupancy_moment 4
  have h5 : 1 * (I.occupancy 5).card ≤ 31 := I.occupancy_moment 5
  have h6 : (I.occupancy 6).card ≤ 1 := I.occupancy_upper 6
  omega

theorem seven_high (I : Market 7) :
    (I.occupancy 4).card ≤ 2667 ∧ (I.occupancy 5).card ≤ 563 ∧
      (I.occupancy 6).card ≤ 43 ∧ (I.occupancy 7).card ≤ 1 := by
  have h4 : 3 * (I.occupancy 4).card ≤ 8001 := I.occupancy_moment 4
  have h5 : 2 * (I.occupancy 5).card ≤ 1127 := I.occupancy_moment 5
  have h6 : 1 * (I.occupancy 6).card ≤ 43 := I.occupancy_moment 6
  have h7 : (I.occupancy 7).card ≤ 1 := I.occupancy_upper 7
  omega

theorem six_reduction (I : Market 6) :
    I.states.card ≤ (∑ h ∈ range 4, (I.occupancy h).card) + 299 := by
  obtain ⟨h4,h5,h6⟩ := six_high I
  rw [I.occupancy_sum,show 6+1 = 4+1+1+1 by rfl]
  rw [sum_range_succ,sum_range_succ,sum_range_succ]
  norm_num
  omega

theorem seven_reduction (I : Market 7) :
    I.states.card ≤ (∑ h ∈ range 4, (I.occupancy h).card) + 3274 := by
  obtain ⟨h4,h5,h6,h7⟩ := seven_high I
  rw [I.occupancy_sum,show 7+1 = 4+1+1+1+1 by rfl]
  rw [sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ]
  norm_num
  omega

end StateMaximum
