import StableMatching.Prime

/-!
Direct-sum cuts of the actual proposal event set. The prefix order of a
single proposer's events prevents such a cut from splitting its events.
The component criterion then identifies all the allowed cuts.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market
variable {n : ℕ} (I : Market n) {A T : History n}

/-- Each side of the event cut may supply an independent feasible prefix. -/
def EventCut (A : History n) : Prop :=
  ∀ X Y : History n, I.Reach X → I.Reach Y → I.Reach ((X ∩ A) ∪ (Y \ A))

variable {I}

theorem Terminal.event_iff (h : I.Terminal T) (sub : A ⊆ T) :
    I.EventCut A ↔ ∃ S, A = T.filter (fun e => e.1 ∈ S) ∧ Separate T S := by
  have bridge : ∀ S : Finset (Agent n),
      A = T.filter (fun e => e.1 ∈ S) → (I.EventCut A ↔ I.ProductCut S) := by
    intro S heq
    have hmix : ∀ X Y, I.Reach X → I.Reach Y →
        ((X ∩ A) ∪ (Y \ A)) =
          ((X.filter (fun e => e.1 ∈ S)) ∪ (Y.filter (fun e => e.1 ∉ S))) := by
      intro X Y hx hy
      ext e
      have ux : e ∈ X → e ∈ T := fun h' => h.contains hx h'
      have uy : e ∈ Y → e ∈ T := fun h' => h.contains hy h'
      simp only [heq, mem_inter, mem_sdiff, mem_union, mem_filter]
      tauto
    constructor
    · intro he X Y hx hy
      rw [← hmix X Y hx hy]
      exact he X Y hx hy
    · intro he X Y hx hy
      rw [hmix X Y hx hy]
      exact he X Y hx hy
  constructor
  · intro split
    let S := A.image Prod.fst
    have heq : A = T.filter (fun e => e.1 ∈ S) := by
      ext e
      constructor
      · exact fun he => mem_filter.mpr ⟨sub he, mem_image_of_mem _ he⟩
      intro he
      obtain ⟨het, hes⟩ := mem_filter.mp he
      obtain ⟨f, hf, hfp⟩ := mem_image.mp hes
      rcases lt_trichotomy (I.ask e) (I.ask f) with hl | heq | hl
      · have hx := split T ∅ h.reach .start
        rw [empty_sdiff, union_empty] at hx
        have hprev := hx.previous (mem_inter.mpr ⟨sub hf,hf⟩) e ⟨hfp.symm, hl⟩
        exact (mem_inter.mp hprev.1).2
      · exact (I.ask_inj hfp heq.symm) ▸ hf
      · by_contra hn
        have hx := split ∅ T .start h.reach
        rw [empty_inter, empty_union] at hx
        have hprev := hx.previous (mem_sdiff.mpr ⟨het, hn⟩) f ⟨hfp, hl⟩
        exact (mem_sdiff.mp hprev.1).2 hf
    exact ⟨S, heq, (h.product_iff S).mp ((bridge S heq).mp split)⟩
  · rintro ⟨S, heq, hsep⟩
    exact (bridge S heq).mpr ((h.product_iff S).mpr hsep)

/-- Equivalent formulation directly on the terminal proposal events. -/
theorem Terminal.no_event_cut_iff (h : I.Terminal T) :
    I.Prime ↔ ∀ A ⊆ T, A.Nonempty → A ≠ T → ¬ I.EventCut A := by
  constructor
  · intro hp A sub hne hproper cut
    obtain ⟨S, heq, hsep⟩ := (h.event_iff sub).mp cut
    obtain ⟨e, he⟩ := hne
    rw [heq] at he
    have hnu : S ≠ univ := by
      intro hS
      apply hproper
      simp [heq, hS]
    exact h.prime_iff.mp hp S ⟨e.1,(mem_filter.mp he).2⟩ hnu hsep
  · intro hn S hs hu hc
    let A := T.filter (fun e => e.1 ∈ S)
    have sub : A ⊆ T := filter_subset _ _
    have hne : A.Nonempty := by
      obtain ⟨p,hp⟩ := hs
      obtain ⟨e,he,rfl⟩ := I.first_one p
      exact ⟨e,mem_filter.mpr ⟨h.first_subset he,hp⟩⟩
    have hproper : A ≠ T := by
      intro heq
      apply hu
      apply eq_univ_of_forall
      intro p
      obtain ⟨e,he,rfl⟩ := I.first_one p
      have ha : e ∈ A := heq.symm ▸ h.first_subset he
      exact (mem_filter.mp ha).2
    exact hn A sub hne hproper ((h.event_iff sub).mpr ⟨S,rfl,(h.product_iff S).mp hc⟩)

end StableMatching.Market
