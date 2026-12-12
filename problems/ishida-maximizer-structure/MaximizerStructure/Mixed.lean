import MaximizerStructure.Targets

/-!
For four distinct first offers which are not all to the same
destination, with at least two to the first chosen destination,
the reward can be made at least 21/16 of the state count.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market
variable {n : ℕ} {I : Market n} {a b e f g : Event n} {T : History n}

def InitialClosed (I : Market n) (D : Finset (History n)) : Prop :=
  ∀ c ∈ I.first, ∀ X ∈ D, insert c X ∈ D

theorem states_closed (I : Market n) : I.InitialClosed I.states :=
  fun _ h _ hx => close_first h hx

theorem InitialClosed.visited {D : Finset (History n)} (h : I.InitialClosed D) (t : Agent n) :
    I.InitialClosed (visits D t) := by
  intro c hc X hx
  obtain ⟨hx,ht⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨h c hc _ hx,image_subset_image (subset_insert _ _) ht⟩

theorem InitialClosed.half {D : Finset (History n)} (h : I.InitialClosed D) (he : e ∈ I.first) :
    D.card ≤ 2 * (visits D e.2).card := visits_half D e (h e he)

theorem InitialClosed.two {D : Finset (History n)} (h : I.InitialClosed D)
    (he : e ∈ I.first) (hf : f ∈ I.first) (hne : e ≠ f) (hr : e.2 = f.2) :
    3 * D.card ≤ 4 * (visits D e.2).card := by
  let A := D.filter (fun X => e ∉ X)
  have h1 : 2 * A.card ≤ D.card := avoiding_half _ _ (h e he)
  have h2 := avoiding_half A f (by
    intro X hx
    obtain ⟨ha,hb⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨h f hf _ ha,by simp [hne,hb]⟩)
  have hs : visits D e.2 ⊆ D := filter_subset _ _
  have ha : D \ visits D e.2 ⊆ A.filter (fun X => f ∉ X) := by
    intro X hx
    obtain ⟨h,h'⟩ := mem_sdiff.mp hx
    have hn : e.2 ∉ X.image Prod.snd := fun he => h' (mem_filter.mpr ⟨h,he⟩)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨h,fun he => hn (mem_image_of_mem _ he)⟩,
      fun hf => hn (mem_image.mpr ⟨f,hf,hr.symm⟩)⟩
  have h := card_le_card ha
  rw [card_sdiff hs] at h
  omega

theorem three_initial_offers (he : e ∈ I.first) (hf : f ∈ I.first) (hg : g ∈ I.first)
    (hef : e ≠ f) (heg : e ≠ g) (hfg : f ≠ g) (hr : e.2 = f.2) (hs : e.2 = g.2) :
    7 * I.states.card ≤ 8 * (visits I.states e.2).card := by
  let A := I.states.filter (fun X => e ∉ X)
  let B := A.filter (fun X => f ∉ X)
  have h1 : 2 * A.card ≤ I.states.card := avoiding_half _ _ (fun _ hx => close_first he hx)
  have h2 : 2 * B.card ≤ A.card := avoiding_half A f (by
    intro X hx
    obtain ⟨ha,hb⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨close_first hf ha,by simp [hef,hb]⟩)
  have h3 := avoiding_half B g (by
    intro X hx
    obtain ⟨ha,hb⟩ := mem_filter.mp hx
    obtain ⟨ha,hc⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨close_first hg ha,by simp [heg,hc]⟩,by simp [hfg,hb]⟩)
  have hsub : visits I.states e.2 ⊆ I.states := filter_subset _ _
  have ha : I.states \ visits I.states e.2 ⊆ B.filter (fun X => g ∉ X) := by
    intro X hx
    obtain ⟨h,h'⟩ := mem_sdiff.mp hx
    have hn : e.2 ∉ X.image Prod.snd := fun he => h' (mem_filter.mpr ⟨h,he⟩)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨h,fun he => hn (mem_image_of_mem _ he)⟩,
      fun hf => hn (mem_image.mpr ⟨f,hf,hr.symm⟩)⟩,fun hg => hn (mem_image.mpr ⟨g,hg,hs.symm⟩)⟩
  have h := card_le_card ha
  rw [card_sdiff hsub] at h
  omega

theorem large_omit {α : Type*} [DecidableEq α] {S : Finset α} (hk : 4 ≤ S.card)
    (a b c : α) : ∃ d ∈ S, a ≠ d ∧ b ≠ d ∧ c ≠ d := by
  by_contra hn
  have hs : S ⊆ {a,b,c} := by
    intro d hd
    by_contra h
    simp only [mem_insert,mem_singleton,not_or] at h
    exact hn ⟨d,hd,Ne.symm h.1,Ne.symm h.2.1,Ne.symm h.2.2⟩
  have := card_le_card hs
  have h1 := card_insert_le a ({b,c} : Finset α)
  have h2 := card_insert_le b ({c} : Finset α)
  rw [card_singleton] at h2
  omega

theorem Protected.mixed (h : I.Protected T) (ht : I.Terminal T) (hg : Sole T g)
    (hn : 4 ≤ n) (he : e ∈ I.first) (hf : f ∈ I.first) (ha : a ∈ I.first)
    (hef : e ≠ f) (hr : e.2 = f.2) (hs : e.2 ≠ a.2) :
    ∃ L : List (Agent n), L.Nodup ∧ (∀ t ∈ L, t ≠ g.2) ∧
      21 * I.states.card ≤ 16 * reward I.states L := by
  obtain ⟨b,hb,heb,hfb,hab⟩ := large_omit (S := I.first) (by simpa using hn) e f a
  have hne := h.not_initial ht hg (by omega)
  have hu := two_initial_offers he hf hef hr
  have hv := (I.states_closed.visited e.2).half ha
  have h1 := hne _ he
  have h2 := hne _ ha
  by_cases heb' : e.2 = b.2
  · have hw := three_initial_offers he hf hb hef heb hfb hr heb'
    refine ⟨[e.2,a.2],by simp [hs],by simp [h1,h2],?_⟩
    simp only [reward]
    omega
  by_cases hab' : a.2 = b.2
  · have hw := (I.states_closed.visited e.2).two ha hb hab hab'
    refine ⟨[e.2,a.2],by simp [hs],by simp [h1,h2],?_⟩
    simp only [reward]
    omega
  have hw := ((I.states_closed.visited e.2).visited a.2).half hb
  have h3 := hne _ hb
  refine ⟨[e.2,a.2,b.2],by simp [hs,heb',hab'],by simp [h1,h2,h3],?_⟩
  simp only [reward]
  omega

end StableMatching.Market
