import MaximizerStructure.UniformRows
import MaximizerStructure.TwoLayer

/-!
When all four first choices coincide and the two-holder layer
has size at least 24, all three losing bidders have the same second choice.
This forces another low terminal rank.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market
variable {I : Market 4} {w i p q t : Agent 4} {S : Finset (Agent 4)}

theorem first_held_of_one (hp : p ∈ S) (h : I.trials S p = 1) :
    (p,I.target 0 p) ∈ I.held (I.run S) := by
  rw [← I.run_holders S] at hp
  obtain ⟨e,he,rfl⟩ := mem_image.mp hp
  have hpos := ((I.run_stopped S).reach.held_position he).symm.trans h
  rw [I.target_of_position (r := 0) hpos,Prod.mk.eta]
  exact he

theorem second_of_loser (h : I.trials S w = 1) (hw : w ∈ S) (hp : p ∈ S) (hne : p ≠ w)
    (ht : I.target 0 p = I.target 0 w) : 2 ≤ I.trials S p := by
  have hp' := I.trials_pos hp
  refine le_of_not_gt fun hlt => ?_
  have h1 := first_held_of_one hw h
  have h2 := first_held_of_one hp (by omega : I.trials S p = 1)
  exact hne (congrArg Prod.fst (held_col h2 h1 ht))

theorem common_second (hc : ∀ p, I.target 0 p = t) (hbig : 24 ≤ (I.occupancy 2).card)
    (hw : ∀ i ∈ tri w, I.cell i w = 1) (hp : p ≠ w) (hq : q ≠ w) :
    I.target 1 p = I.target 1 q := by
  obtain ⟨i,_,hwi,hpi,hqi⟩ := large_omit (S := (univ : Finset (Agent 4)))
    (by simp) w p q
  have hw' := hw i (mem_tri.mpr hwi.symm)
  obtain ⟨j,hj⟩ := common_close hc hbig hw (mem_tri.mpr hwi.symm)
  obtain ⟨_,hh⟩ := I.pairTop_exit hj
  have hlow : ∀ a ≠ w, a ≠ i → 2 ≤ I.cell i a := fun a ha hai =>
    second_of_loser hw' (mem_tri.mpr hwi) (mem_tri.mpr hai) ha ((hc a).trans (hc w).symm)
  exact second_same ((hh p (hlow p hp hpi)).trans (hh q (hlow q hq hqi)).symm)
    ((hc p).trans (hc q).symm)

theorem second_held (hc : ∀ p, I.target 0 p = t) (hbig : 24 ≤ (I.occupancy 2).card)
    (hw : ∀ i ∈ tri w, I.cell i w = 1) (h : I.trials univ w = 1) :
    ∃ q ≠ w, I.trials univ q = 2 := by
  obtain ⟨p,hp⟩ := (show (tri w).Nonempty from card_pos.mp (by simp))
  have hp' := mem_tri.mp hp
  have hl := second_of_loser h (mem_univ w) (mem_univ p) hp' ((hc p).trans (hc w).symm)
  obtain ⟨e,he,het⟩ := I.best_at (I.target_run (S := univ) (p := p) (k := 1) hl)
  have hew : e.1 ≠ w := by
    intro hew
    have hu := (I.run_stopped univ).reach.held_row he (first_held_of_one (mem_univ w) h) hew
    have heq : I.target 1 p = I.target 0 w := het.symm.trans (congrArg Prod.snd hu)
    exact I.first_ne_second p (((hc p).trans (hc w).symm).trans heq.symm)
  have hsec : I.target 1 e.1 = e.2 := (common_second hc hbig hw hew hp').trans het.symm
  have hh := I.target_position e.1 (by decide : 1 < 4)
  rw [hsec,Prod.mk.eta] at hh
  exact ⟨e.1,hew,((I.run_stopped univ).reach.held_position he).trans hh⟩

theorem exact_penultimate (hc : ∀ p, I.target 0 p = t) (hbig : 24 ≤ (I.occupancy 2).card) :
    (I.occupancy 3).card ≤ 10 := by
  obtain ⟨w,h,hw⟩ := common_column hc
  obtain ⟨q,hq,hq'⟩ := second_held hc hbig hw h
  have hv := I.trials_cap_four ((tri w).erase q)
  rw [card_erase_of_mem (mem_tri.mpr hq),card_tri] at hv
  have hh : (I.occupancy 3).card = ∑ p, I.trials univ p := I.penultimate (by decide)
  rw [hh,← add_sum_erase _ _ (mem_univ w)]
  change I.trials univ w + (∑ p ∈ tri w, I.trials univ p) ≤ 10
  rw [← add_sum_erase _ _ (mem_tri.mpr hq)]
  omega

end StableMatching.Market
