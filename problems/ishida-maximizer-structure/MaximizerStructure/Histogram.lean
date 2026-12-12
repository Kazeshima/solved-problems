import MaximizerStructure.Four

/-!
Sharp occupancy histograms at four rows. Choose any receiver
named first by at least two rows.
-/

open Finset StableMatching StableMatching.Market
open scoped Classical
noncomputable section

namespace StableMatching.Market
variable (A : Market 4)

def histogram (a b c : ℕ) : Prop :=
  (A.occupancy 0).card = 1 ∧ (A.occupancy 1).card = a ∧
  (A.occupancy 2).card = b ∧ (A.occupancy 3).card = c ∧ (A.occupancy 4).card = 1

theorem zero_layer : (A.occupancy 0).card = 1 := by
  have hh : (A.occupancy 0).card ≤ 1 := A.occupancy_upper 0
  have hm : (∅ : History 4) ∈ A.occupancy 0 := by
    refine mem_filter.mpr ⟨mem_states.mpr .start,?_⟩
    rw [Reach.holders_card (I := A) .start]
    simp
  exact le_antisymm hh (card_pos.mpr ⟨_,hm⟩)

end StableMatching.Market

namespace StateMaximum
variable {A : Market 4} {t : Agent 4}

theorem four_histogram (ha : A.states.card = maximum 4) (hk : 2 ≤ (A.starters t).card) :
    ((A.starters t).card = 2 ∧ A.histogram 6 33 11) ∨
    ((A.starters t).card = 3 ∧ A.histogram 8 31 11) ∨
    ((A.starters t).card = 4 ∧ A.histogram 15 25 10) := by
  obtain ⟨T,ht⟩ := A.terminal_exists
  have h := optimal_protected ha ht
  have hku : (A.starters t).card ≤ 4 := by simpa using card_le_univ (A.starters t)
  have hsum : A.states.card = (A.occupancy 0).card + (A.occupancy 1).card +
      (A.occupancy 2).card + (A.occupancy 3).card + (A.occupancy 4).card := by
    rw [A.occupancy_sum]
    norm_num [sum_range_succ]
  have h0 := A.zero_layer
  have hlast : (A.occupancy 4).card ≤ 1 := A.occupancy_upper 4
  have hbig := ha.trans exact_four
  unfold histogram
  by_cases hall : (A.starters t).card = 4
  · have hc := all_starters hall
    have h1 := A.at_most_one
    have h2 := common_cap hc
    have h3 := common_third hc
    have hu : 24 ≤ (A.occupancy 2).card := by omega
    have h3' := exact_penultimate hc hu
    exact .inr (.inr (by omega))
  have hl := A.split_low t
  have h3 : 1 * (A.occupancy 3).card ≤ 13 := A.occupancy_moment 3
  have hor : (A.starters t).card = 2 ∨ (A.starters t).card = 3 := by omega
  rcases hor with h2 | h3'
  · have hcap := duplicate_entries h ht
    rw [h2] at hl
    have hh := A.many_two (by omega)
    exact .inl (by omega)
  · have hcap := triple_starters h3'
    rw [h3'] at hl
    have hm := medium_two (I := A) (by omega)
    have hh := A.many_two (by omega)
    exact .inr (.inl (by omega))

end StateMaximum
