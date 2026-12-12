import MaximizerStructure.Shared

/-!
One rich triple by itself forces at least one of its members
to finish at rank at most two in the full market.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market
variable {I : Market 4} {i : Agent 4}

theorem some_rich (h : 29 ≤ (I.occupancy 2).card) : ∃ i, I.Rich i := by
  by_contra hn
  have hh : (∑ i, I.energy i) ≤ ∑ _ : Agent 4, 14 :=
    sum_le_sum fun i _ => I.energy_weak (fun h => hn ⟨i,h⟩)
  simp at hh
  have := I.energy_bound
  omega

theorem Rich.low_rank (h : I.Rich i) : ∃ q, I.trials univ q ≤ 2 := by
  obtain ⟨W,hw⟩ := h.common
  obtain ⟨p,hp⟩ := (show (tri i).Nonempty from card_pos.mp (by simp))
  have hall : ((I.run univ).image Prod.snd) = univ := eq_of_subset_of_card_le
    (subset_univ _) (I.addressed_card univ).ge
  have hold : ∀ t, ∃ e ∈ I.held (I.run univ), e.2 = t := by
    intro t
    obtain ⟨a,ha,hat⟩ := mem_image.mp (show t ∈ (I.run univ).image Prod.snd by rw [hall];simp)
    obtain ⟨e,he,het⟩ := I.best_at ha
    exact ⟨e,he,het.trans hat⟩
  have hs : ∃ e ∈ I.held (I.run univ), e.1 ≠ i ∧ e.2 ∈ W := by
    obtain ⟨e,he,hec⟩ := hold (I.target 0 p)
    obtain ⟨g,hg,hgc⟩ := hold (I.target 1 p)
    by_cases hne : e.1 = i
    · have hgne : g.1 ≠ i := by
        intro hgi
        have eq := (I.run_stopped _).reach.held_row he hg (hne.trans hgi.symm)
        exact I.first_ne_second p (hec.symm.trans ((congrArg Prod.snd eq).trans hgc))
      exact ⟨g,hg,hgne,by rw [hgc,← hw _ hp]; exact I.second_pairTop _⟩
    · exact ⟨e,he,hne,by rw [hec,← hw _ hp]; exact I.first_pairTop _⟩
  obtain ⟨e,he,hne,hm⟩ := hs
  rw [← hw _ (mem_tri.mpr hne)] at hm
  exact ⟨e.1,((I.run_stopped univ).reach.held_position he).trans_le (I.pairTop_position hm)⟩

theorem medium_two (h : 29 ≤ (I.occupancy 2).card) : (I.occupancy 3).card ≤ 12 := by
  obtain ⟨_,hi⟩ := some_rich h
  obtain ⟨q,hq⟩ := hi.low_rank
  have hv := I.trials_cap_four (tri q)
  rw [card_tri] at hv
  have hh : (I.occupancy 3).card = ∑ p, I.trials univ p := I.penultimate (by decide)
  rw [hh,← add_sum_erase _ _ (mem_univ q)]
  unfold tri at hv
  omega

end StableMatching.Market
