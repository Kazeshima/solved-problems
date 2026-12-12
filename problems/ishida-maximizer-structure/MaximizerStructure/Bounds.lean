import StateMaximum.Canonical
import StateMaximum.Moment
import StateMaximum.Collisions
import Mathlib.Tactic.NormNum

/-!
Small inequalities for the sharp threshold and shift. The four-row
certificate uses the identical list on all rows, with larger row labels
preferred everywhere. Digit p counts members of the holder set with
label strictly greater than p.
-/

open Finset StableMatching
open scoped Classical
noncomputable section

namespace StableMatching.Market
variable {n : ℕ} (I : Market n)

theorem binary_states : 2^n ≤ I.states.card := by
  have hs : I.first.powerset ⊆ I.states :=
    fun _ h => mem_states.mpr (first_reach (mem_powerset.mp h))
  simpa using card_le_card hs

theorem at_most_one :
    (I.occupancy 0).card + (I.occupancy 1).card ≤ 2^n := by
  have hd : Disjoint (I.occupancy 0) (I.occupancy 1) := by
    refine disjoint_left.mpr ?_
    intro X hx hy
    exact Nat.zero_ne_one ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
  have hs : I.occupancy 0 ∪ I.occupancy 1 ⊆ I.first.powerset := by
    intro X hx
    have hu : I.Reach X ∧ (I.holders X).card ≤ 1 := by
      rcases mem_union.mp hx with hx | hx <;>
        exact ⟨mem_states.mp (mem_filter.mp hx).1,by simp [(mem_filter.mp hx).2]⟩
    apply mem_powerset.mpr
    intro e he
    rw [mem_first]
    rintro ⟨a,ha⟩
    have hpos := I.position_pos a
    have hl := I.position_strict ha
    have hm := hu.1.position_le he
    have hp := hu.1.pointers_le e.1
    omega
  rw [← card_union_of_disjoint hd]
  simpa using card_le_card hs

theorem one_upper (A : Market 1) : A.states.card ≤ 2 := A.state_upper

theorem two_upper (A : Market 2) : A.states.card ≤ 5 := by
  have hl := A.at_most_one
  have h2 : (A.occupancy 2).card ≤ 1 := A.occupancy_upper 2
  rw [A.occupancy_sum]
  norm_num [sum_range_succ]
  omega

theorem three_upper (A : Market 3) : A.states.card ≤ 16 := by
  have hl := A.at_most_one
  have h2 : 1 * (A.occupancy 2).card ≤ 7 := A.occupancy_moment 2
  have h3 : (A.occupancy 3).card ≤ 1 := A.occupancy_upper 3
  rw [A.occupancy_sum]
  norm_num [sum_range_succ]
  omega

theorem four_upper (A : Market 4) : A.states.card ≤ 64 := by
  have hl := A.at_most_one
  have h2 : 2 * (A.occupancy 2).card ≤ 68 := A.occupancy_moment 2
  have h3 : 1 * (A.occupancy 3).card ≤ 13 := A.occupancy_moment 3
  have h4 : (A.occupancy 4).card ≤ 1 := A.occupancy_upper 4
  rw [A.occupancy_sum]
  norm_num [sum_range_succ]
  omega

end StableMatching.Market

namespace StateMaximum

private def table4 : Table :=
  fun i =>
    let word := ([0,0,1,1,9,9,10,10,73,73,74,74,82,82,83,83] : List ℕ).getD i 0
    (word,word)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem identical4_lower : 52 ≤ (pair 4 4).states.card := by
  apply certificate_bound (pair 4 4) table4 52
  · decide +kernel
  · decide +kernel
  · decide +kernel

end StateMaximum
