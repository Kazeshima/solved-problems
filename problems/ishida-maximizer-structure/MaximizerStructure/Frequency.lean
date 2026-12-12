import MaximizerStructure.Plan

/-!
Adjoining a first offer preserves reachability. At least half the
states in a family closed under this operation contain it. When two
rows have the same first choice, at least three quarters of all states
visit that receiver.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market
variable {n : ℕ} {I : Market n} {a e f : Event n} {T X : History n}
  {D : Finset (History n)} {t : Agent n}

theorem close_first (he : e ∈ I.first) (hx : X ∈ I.states) : insert e X ∈ I.states :=
  mem_states.mpr (Move.append_ready (mem_states.mp hx) (first_ready he))

/-- At most half the family omits e. -/
theorem avoiding_half (D : Finset (History n)) (e : Event n)
    (hc : ∀ X ∈ D, insert e X ∈ D) :
    2 * (D.filter (fun X => e ∉ X)).card ≤ D.card := by
  let A := D.filter (fun X => e ∉ X)
  have hi : Set.InjOn (insert e) (↑A : Set (History n)) := by
    intro X hx Y hy he
    have h := congrArg (fun Z : History n => Z.erase e) he
    simpa only [erase_insert (mem_filter.mp hx).2,erase_insert (mem_filter.mp hy).2] using h
  have ha : A.image (insert e) ⊆ D \ A := by
    intro Z hz
    obtain ⟨X,hx,rfl⟩ := mem_image.mp hz
    refine mem_sdiff.mpr ⟨hc X (mem_filter.mp hx).1,?_⟩
    exact fun h => (mem_filter.mp h).2 (mem_insert_self _ _)
  have h := card_le_card ha
  have hs : A ⊆ D := filter_subset _ _
  rw [card_image_of_injOn hi,card_sdiff hs] at h
  have := card_le_card hs
  change 2 * A.card ≤ D.card
  omega

theorem visits_half (D : Finset (History n)) (e : Event n)
    (hc : ∀ X ∈ D, insert e X ∈ D) :
    D.card ≤ 2 * (visits D e.2).card := by
  have hs : visits D e.2 ⊆ D := filter_subset _ _
  have ha : D \ visits D e.2 ⊆ D.filter (fun X => e ∉ X) := by
    intro X hx
    obtain ⟨h,h'⟩ := mem_sdiff.mp hx
    exact mem_filter.mpr ⟨h,fun he => h' (mem_filter.mpr ⟨h,mem_image_of_mem _ he⟩)⟩
  have h := card_le_card ha
  rw [card_sdiff hs] at h
  have := avoiding_half D e hc
  omega

theorem two_initial_offers (he : e ∈ I.first) (hf : f ∈ I.first)
    (hne : e ≠ f) (hr : e.2 = f.2) :
    3 * I.states.card ≤ 4 * (visits I.states e.2).card := by
  let A := I.states.filter (fun X => e ∉ X)
  have h1 : 2 * A.card ≤ I.states.card := avoiding_half _ _ (fun _ hx => close_first he hx)
  have h2 := avoiding_half A f (by
    intro X hx
    obtain ⟨ha,hb⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨close_first hf ha,by simp [hne,hb]⟩)
  have hs : visits I.states e.2 ⊆ I.states := filter_subset _ _
  have ha : I.states \ visits I.states e.2 ⊆ A.filter (fun X => f ∉ X) := by
    intro X hx
    obtain ⟨h,h'⟩ := mem_sdiff.mp hx
    have hn : e.2 ∉ X.image Prod.snd := fun he => h' (mem_filter.mpr ⟨h,he⟩)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨h,fun he => hn (mem_image_of_mem _ he)⟩,
      fun hf => hn (mem_image.mpr ⟨f,hf,hr.symm⟩)⟩
  have h := card_le_card ha
  rw [card_sdiff hs] at h
  omega

theorem reward_two (he : e ∈ I.first) (hf : f ∈ I.first)
    (hne : e ≠ f) (hr : e.2 = f.2) (ha : a ∈ I.first) :
    9 * I.states.card ≤ 8 * reward I.states [e.2,a.2] := by
  have hu := two_initial_offers he hf hne hr
  have hv := visits_half (visits I.states e.2) a (by
    intro X hx
    obtain ⟨hx,ht⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨close_first ha hx,image_subset_image (subset_insert _ _) ht⟩)
  simp only [reward]
  omega

theorem reward_common_first (ht : ∀ e ∈ I.first, e.2 = t) :
    (visits I.states t).card + 1 = I.states.card := by
  have he : visits I.states t = I.states.erase ∅ := by
    ext X
    rw [visits,mem_filter,mem_erase]
    constructor
    · exact fun h => ⟨fun eq => by simpa [eq] using h.2,h.1⟩
    · rintro ⟨hn,hx⟩
      obtain ⟨a,ha⟩ := nonempty_iff_ne_empty.mpr hn
      obtain ⟨f,hf,hfa⟩ := I.first_one a.1
      refine ⟨hx,mem_image.mpr ⟨f,?_,ht f hf⟩⟩
      rcases lt_trichotomy (I.ask f) (I.ask a) with h | h | h
      · exact ((mem_states.mp hx).previous ha f ⟨hfa,h⟩).1
      · exact (I.ask_inj hfa h).symm ▸ ha
      · exact False.elim (mem_first.mp hf ⟨a,hfa.symm,h⟩)
  rw [he]
  exact card_erase_add_one (mem_states.mpr .start)

end StableMatching.Market
