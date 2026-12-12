import MaximizerStructure.Energy
import MaximizerStructure.Columns
import MaximizerStructure.Mixed

/-!
Two distinct rows of the array having energy above fourteen force
a common unordered top pair on all four proposers' lists. This
reduces the bound on the penultimate occupancy layer to eleven.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market
variable {I : Market 4} {i j p q t : Agent 4} {S W : Finset (Agent 4)}

theorem Rich.common (h : I.Rich i) :
    ∃ W, ∀ q ∈ tri i, I.pairTop q = W := by
  obtain ⟨p,_,hp⟩ := h.1
  obtain ⟨W,hw⟩ := I.pairTop_exit hp
  exact ⟨W,fun q hq => hw q (h.2 q hq)⟩

theorem Rich.shared (hi : I.Rich i) (hj : I.Rich j) (hn : i ≠ j) :
    ∃ W, ∀ q, I.pairTop q = W := by
  obtain ⟨W,hw⟩ := hi.common
  obtain ⟨V,hv⟩ := hj.common
  obtain ⟨p,_,hip,hjp,_⟩ := large_omit (S := (univ : Finset (Agent 4))) (by simp) i j j
  have he := (hv _ (mem_tri.mpr hjp.symm)).symm.trans (hw _ (mem_tri.mpr hip.symm))
  refine ⟨W,fun q => ?_⟩
  by_cases h : q = i
  · subst q
    exact (hv _ (mem_tri.mpr hn)).trans he
  · exact hw _ (mem_tri.mpr h)

variable (I)

theorem trials_cap_four (S : Finset (Agent 4)) :
    (∑ p ∈ S, I.trials univ p) ≤ (S.card-1)*3+4 := by
  apply single_exception S _ (by decide : 3 ≤ (4 : ℕ))
  · intro p _
    simpa using I.trials_le univ p
  · intro p _ q _ hp hq
    have hu := I.trials_le univ p
    have hv := I.trials_le univ q
    apply I.trials_unique (S := univ) (by simp) <;> simp at * <;> omega

theorem two_low (S : Finset (Agent 4)) (hs : S.card = 2)
    (hl : ∀ p ∈ S, I.trials univ p ≤ 2) :
    (I.occupancy 3).card ≤ 11 := by
  have hu : (∑ p ∈ S, I.trials univ p) ≤ ∑ _ ∈ S, 2 := sum_le_sum hl
  have hv := I.trials_cap_four (univ \ S)
  rw [card_sdiff (subset_univ _),hs,card_univ,Fintype.card_fin] at hv
  have hh : (I.occupancy 3).card = ∑ p, I.trials univ p := I.penultimate (by decide)
  rw [hh,← sum_sdiff (subset_univ S)]
  simp [hs] at hu
  omega

theorem shared_cap (hw : ∀ q, I.pairTop q = W) :
    (I.occupancy 3).card ≤ 11 := by
  have hc : W.card = 2 := by rw [← hw 0,I.card_pairTop]
  have hs := (I.pairTop_initial hw).spill_count univ
  let S := univ ∩ I.frontier W.card univ
  have he : S.card = 2 := by simpa [S,hc] using hs
  refine I.two_low (univ \ S) (by rw [card_sdiff (subset_univ _),he]; simp) ?_
  intro p hp
  have hn := (mem_sdiff.mp hp).2
  refine le_of_not_gt fun h => hn ?_
  refine mem_inter.mpr ⟨mem_univ _,I.mem_frontier.mpr ?_⟩
  rw [hc,insert_eq_of_mem (mem_univ _)]
  exact h

variable {I}

/-- In a mixed triple of type (3,2,2), the bidder whose first
choice differs from both others is held at the common choice. -/
theorem Rich.singleton (hi : I.Rich i)
    (ht : ∀ q ≠ p, I.target 0 q = t) :
    I.cell i p = 2 := by
  obtain ⟨q,_,hiq,hpq,_⟩ := large_omit (S := (univ : Finset (Agent 4))) (by simp) i p p
  have hq := mem_tri.mpr hiq.symm
  obtain ⟨e,he,het⟩ := I.best_at (I.run_first hq)
  have heq : e.2 = t := het.trans (ht _ hpq.symm)
  have he' : e.1 ∈ tri i := by
    rw [← I.run_holders (tri i)]
    exact mem_image_of_mem _ he
  have hpos : I.cell i e.1 = I.position e :=
    (I.run_stopped (tri i)).reach.held_position he
  have hlow := hi.2 e.1 he'
  have hep : e.1 = p := by
    by_contra hn
    have h := I.target_position e.1 (by decide : 0 < 4)
    rw [(ht _ hn).trans heq.symm,Prod.mk.eta] at h
    omega
  obtain ⟨W,hw⟩ := hi.common
  have hm : e.2 ∈ I.pairTop e.1 := by
    rw [hw _ he',← hw _ hq,heq,← ht _ hpq.symm]
    exact I.first_pairTop q
  have hup := I.pairTop_position hm
  rw [← hep]
  omega

end StableMatching.Market
