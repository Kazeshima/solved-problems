import EightRows.Objective

/-!
Split off the low histories in the original state space. Bound the
remaining states both by a uniform constant and by the words of the
market at any named set of receivers.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market
variable (I : Market 8)

def lowStates := I.states.filter (fun X => (I.holders X).card ≤ 3)

theorem lowStates_sum :
    I.lowStates.card = ∑ h ∈ range 4, (I.occupancy h).card := by
  have hm : Set.MapsTo (fun X => (I.holders X).card) (↑I.lowStates) (↑(range 4)) :=
    fun _ hx => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hx).2)
  rw [card_eq_sum_card_fiberwise hm]
  apply sum_congr rfl
  intro h hh
  congr 1
  ext X
  rw [lowStates,occupancy,mem_filter,mem_filter,mem_filter]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.symm ▸ Nat.le_of_lt_succ (mem_range.mp hh)⟩,h.2⟩⟩

theorem eight_layers :
    I.states.card = I.lowStates.card + ∑ h ∈ Icc 4 8, (I.occupancy h).card := by
  have hu : range 4 ∪ Icc 4 8 = range (8+1) := by
    ext h
    simp only [mem_union,mem_range,mem_Icc]
    omega
  have hd : Disjoint (range 4) (Icc 4 8) :=
    disjoint_left.mpr fun _ hl hr => not_le_of_gt (mem_range.mp hl) (mem_Icc.mp hr).1
  rw [I.occupancy_sum,I.lowStates_sum,← sum_union hd,hu]

set_option maxHeartbeats 0 in
theorem eight_high : (∑ h ∈ Icc 4 8, (I.occupancy h).card) ≤ 30841 := by
  refine le_trans (sum_le_sum (s:=Icc 4 8) (fun h _ => I.occupancy_factorial h)) ?_
  decide +kernel

variable {I}

/-- The two branches of the high estimate bound the original state
count, including the initial and final states. -/
theorem Words.Reads.total_bound {V : Words 8} (hv : V.Reads I) :
    I.states.card ≤ I.lowStates.card + min 30841 V.high := by
  rw [I.eight_layers]
  exact Nat.add_le_add le_rfl (le_min I.eight_high hv.high_bound)

end StableMatching.Market
