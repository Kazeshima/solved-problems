import StateMaximum.Upper
import Mathlib.Data.Finset.Sigma

/-!
Only the last proposer can address every receiver occupied in a
restricted run. Count the resulting exceptional factors simultaneously
across a whole layer of the grid formula.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market
variable {n h : ℕ} (I : Market n) {S H : Finset (Agent n)} {p q : Agent n}

theorem run_support (S : Finset (Agent n)) : (I.run S).image Prod.fst = S := by
  apply Subset.antisymm
  · intro p hp
    by_contra hn
    exact (not_lt_of_ge ((I.run_stopped S).bound p hn)) (pointers_pos.mpr hp)
  · intro p hp
    exact pointers_pos.mp (I.trials_pos hp)

theorem trials_unique (hs : 0 < S.card)
    (hp : I.trials S p = S.card) (hq : I.trials S q = S.card) : p = q := by
  have hsup := I.run_support S
  unfold trials at hp hq
  have hx := (I.run_stopped S).reach
  generalize heq : I.run S = X at hx hsup hp hq
  cases hx with
  | start => simp [pointers] at hp; omega
  | @step Y e hy hn hr =>
    have sub : I.holders Y ⊆ S := by
      rw [← hsup]
      exact image_subset_image (held_subset.trans (subset_insert _ _))
    have hlt : (I.holders Y).card < S.card := by
      apply card_lt_card
      refine ⟨sub,?_⟩
      intro h
      have hep : e.1 ∈ S := by rw [← hsup]; exact mem_image_of_mem _ (mem_insert_self _ _)
      obtain ⟨f,hf,hfe⟩ := mem_image.mp (h hep)
      exact ((hy.ready_iff hn).mp hr).2 f hf hfe
    have hu : ∀ a, pointers (insert e Y) a = S.card → e.1 = a := by
      intro a ha
      rw [pointers_step hn] at ha
      have := hy.pointers_le a
      split at ha
      · assumption
      · omega
    exact (hu p hp).symm.trans (hu q hq)

def exceptional (H : Finset (Agent n)) : Finset (Agent n) :=
  (univ \ H).filter (fun p => I.trials (insert p H) p = H.card + 1)

theorem exceptional_count (h : ℕ) :
    (∑ H ∈ powersetCard h univ, (I.exceptional H).card) ≤ n.choose (h+1) := by
  let R := (powersetCard h univ).sigma I.exceptional
  let f : (Σ _ : Finset (Agent n), Agent n) → Finset (Agent n) :=
    fun a => insert a.2 a.1
  have hh : ∀ a ∈ R, a.2 ∉ a.1 ∧ a.1.card = h ∧ (f a).card = h+1 ∧
      I.trials (f a) a.2 = (f a).card := by
    intro a ha
    obtain ⟨hs,hp⟩ := mem_sigma.mp ha
    obtain ⟨hm,hv⟩ := mem_filter.mp hp
    have hn := (mem_sdiff.mp hm).2
    have hc := (mem_powersetCard.mp hs).2
    refine ⟨hn,hc,?_,?_⟩
    · simp [f,card_insert_of_not_mem hn,hc]
    · simpa [f,card_insert_of_not_mem hn] using hv
  have he : R.card ≤ (powersetCard (h+1) (univ : Finset (Agent n))).card := by
    apply card_le_card_of_injOn f
    · exact fun a ha => mem_powersetCard.mpr ⟨subset_univ _,(hh a ha).2.2.1⟩
    · intro a ha b hb hab
      obtain ⟨han,_,hac,hav⟩ := hh a ha
      obtain ⟨hbn,_,_,hbv⟩ := hh b hb
      rw [← hab] at hbv
      have he := I.trials_unique (by rw [hac]; omega) hav hbv
      have hk : a.1 = b.1 := by
        calc
          _ = (f a).erase a.2 := (erase_insert han).symm
          _ = (f b).erase b.2 := by rw [hab,he]
          _ = _ := erase_insert hbn
      cases a
      cases b
      simp only [Sigma.mk.injEq] at *
      exact ⟨hk,heq_of_eq he⟩
  simpa [R,card_sigma,card_powersetCard] using he

end StableMatching.Market
