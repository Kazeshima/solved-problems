import MaximizerStructure.Board
import MaximizerStructure.Coatom
import StateMaximum.Record

/-!
When a row makes three offers in a three-row run, it alone bids
at the last receiver. Every row that makes at least two offers
must then have the same unordered first two choices.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market
variable (I : Market 4) {i j p q : Agent 4} {S : Finset (Agent 4)}

def pairTop (p : Agent 4) : Finset (Agent 4) := {I.target 0 p,I.target 1 p}

theorem first_ne_second (p : Agent 4) : I.target 0 p ≠ I.target 1 p := by
  intro heq
  have hh := I.target_position p (by decide : 0 < 4)
  rw [heq,I.target_position p (by decide : 1 < 4)] at hh
  contradiction

@[simp] theorem card_pairTop (p : Agent 4) : (I.pairTop p).card = 2 := by
  simp [pairTop,I.first_ne_second p]

theorem first_pairTop (p : Agent 4) : I.target 0 p ∈ I.pairTop p := by simp [pairTop]

theorem second_pairTop (p : Agent 4) : I.target 1 p ∈ I.pairTop p := by simp [pairTop]

theorem pairTop_position {e : Event 4} (he : e.2 ∈ I.pairTop e.1) : I.position e ≤ 2 := by
  rcases mem_insert.mp he with h | h
  · have hh := I.target_position e.1 (by decide : 0 < 4)
    rw [← h,Prod.mk.eta] at hh
    omega
  · have hh := I.target_position e.1 (by decide : 1 < 4)
    rw [← mem_singleton.mp h,Prod.mk.eta] at hh
    omega

theorem pairTop_exit (he : I.cell i p = 3) :
    ∃ W : Finset (Agent 4), ∀ q, 2 ≤ I.cell i q → I.pairTop q = W := by
  let S := tri i
  let R := (I.run S).image Prod.snd
  have hcard : R.card = 3 := (I.addressed_card S).trans (card_tri i)
  have hn : S.Nonempty := card_pos.mp (by simp [S])
  obtain ⟨f,hf,hu⟩ := I.single_offer hn
  have hr : f.2 ∈ R := mem_image_of_mem _ (held_subset hf)
  have hp : f.1 = p := by
    let row := (I.run S).filter (fun a => a.1 = p)
    have hsub : row.image Prod.snd = R := by
      apply eq_of_subset_of_card_le (image_subset_image (filter_subset _ _))
      have hi : Set.InjOn Prod.snd (↑row : Set (Event 4)) := by
        intro a ha b hb hab
        exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) hab
      rw [hcard,card_image_of_injOn hi]
      exact he.ge
    rw [← hsub] at hr
    obtain ⟨a,ha,haf⟩ := mem_image.mp hr
    obtain ⟨ha,hap⟩ := mem_filter.mp ha
    exact (congrArg Prod.fst (hu a ha haf)).symm.trans hap
  have hpos : I.position f = 3 := by
    rw [← (I.run_stopped S).reach.held_position hf,hp]
    exact he
  refine ⟨R.erase f.2,?_⟩
  intro q hq
  have htarget : ∀ k : ℕ, k < 2 → I.target k q ∈ R.erase f.2 := by
    intro k hk
    have hm := I.target_run (S := S) (p := q) (hk.trans_le hq)
    refine mem_erase.mpr ⟨?_,mem_image_of_mem _ hm⟩
    intro h
    have hlt : k < 4 := by omega
    have hh := I.target_position q hlt
    rw [hu _ hm h,hpos] at hh
    omega
  apply eq_of_subset_of_card_le
  · exact insert_subset (htarget 0 (by decide)) (singleton_subset_iff.mpr (htarget 1 (by decide)))
  · rw [card_erase_of_mem hr,hcard,I.card_pairTop]

theorem pairTop_initial {W : Finset (Agent 4)} (hw : ∀ p, I.pairTop p = W) :
    I.Initial W := by
  intro e f hef he hf
  have h₁ : I.position e ≤ 2 := I.pairTop_position (by rw [hw]; exact he)
  have h₂ : 2 < I.position f := by
    by_contra! h
    have hp := I.position_pos f
    apply hf
    rcases (by omega : I.position f = 1 ∨ I.position f = 2) with h | h
    · have heq := I.target_of_position (r := 0) h
      rw [← hw f.1,← heq]
      exact I.first_pairTop _
    · have heq := I.target_of_position (r := 1) h
      rw [← hw f.1,← heq]
      exact I.second_pairTop _
  exact ⟨hef,lt_of_not_ge (fun h => (not_lt_of_ge ((I.position_order hef.symm).mpr h))
    (h₁.trans_lt h₂))⟩

end StableMatching.Market
