import StateMaximum.Multiplicity
import StateMaximum.FiveGap

/-!
Grouping prefixes by their exact remaining row set. The final theorem
proves strictness in the five-row comparison under explicit upper bounds
for smaller markets and the existence of four cross-group pairs.
-/

open Finset
open scoped Classical
open StateMaximum
noncomputable section

namespace StableMatching.Market
variable {n : ℕ} (I : Market n) (W : Finset (Agent n))

def tailCount (E : Finset (Agent n)) := ((I.defer W).limited E 0).card

theorem suffix_weight (f : Finset (Agent n) → ℕ) :
    (∑ P ∈ I.prefixes (fun _ => W.card), f (I.eligible W P)) =
    ∑ E ∈ (I.remainder W).powerset, (I.suffixClass W E).card * f E := by
  have hh : Set.MapsTo (I.eligible W) (↑(I.prefixes (fun _ => W.card)))
      (↑(I.remainder W).powerset) :=
    fun _ hp => mem_powerset.mpr (I.mem_prefixes.mp hp).eligible_subset
  rw [← sum_fiberwise_of_maps_to hh]
  apply sum_congr rfl
  intro E _
  calc
    _ = ∑ _P ∈ I.suffixClass W E, f E := by
      exact sum_congr rfl fun P hp => congrArg f (mem_filter.mp hp).2
    _ = _ := by simp

variable {I W}

theorem Initial.count_by_suffix (hw : I.Initial W) :
    I.states.card = ∑ E ∈ (I.remainder W).powerset,
      (I.suffixClass W E).card * I.tailCount W E := by
  rw [hw.decomposition,← I.suffix_weight]
  exact sum_congr rfl fun P _ => (I.defer W).trim_states _

theorem Initial.weight_by_suffix (hw : I.Initial W) (M : ℕ → ℕ) :
    I.weighted W.card M = ∑ E ∈ (I.remainder W).powerset,
      (I.suffixClass W E).card * M E.card := by
  rw [I.weighted_eq,← I.suffix_weight W (fun E => M E.card)]
  exact sum_congr rfl fun P hp => congrArg M (hw.eligible_card (I.mem_prefixes.mp hp)).symm

theorem Initial.five_strict (hw : I.Initial W) (hd : 2 ≤ W.card)
    (size : n = W.card + 5)
    (small : ∀ S ∈ (I.remainder W).powerset.erase (I.remainder W),
      I.tailCount W S ≤ bellTail S.card)
    (large : I.tailCount W (I.remainder W) ≤ 232)
    (X : Finset (Finset (Agent n))) (count : 4 ≤ X.card)
    (cross : ∀ S ∈ X, S ⊆ I.remainder W ∧ S.card = 2 ∧ I.tailCount W S ≤ 4) :
    I.states.card < I.weighted W.card bellTail := by
  have hr : (I.remainder W).card = 5 := by rw [hw.remainder_card]; omega
  have hpos : 0 < (I.suffixClass W (I.remainder W)).card :=
    card_pos.mpr ⟨I.completePrefix W,mem_filter.mpr
      ⟨I.mem_prefixes.mpr (I.complete_prefix_run W),rfl⟩⟩
  rw [hw.count_by_suffix,hw.weight_by_suffix]
  apply crossing_gap (I.remainder W) (fun E => (I.suffixClass W E).card)
    (I.tailCount W) X hr hpos small large _ count
  intro S hs
  obtain ⟨sub,hs',hb⟩ := cross S hs
  refine ⟨sub,hs',hb,?_⟩
  have hm := I.suffix_multiplicity W (I.remainder W) S sub
  rw [card_sdiff sub,hr,hs',Nat.mul_comm] at hm
  exact le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hd 3)) hm

end StableMatching.Market
