import StableMatching.Core

/-!
The live offers form a partial matching. An exhausted sender forces
every receiver to have a live offer, so a stopped execution is perfect.
This gives the usual proposal ceiling and identifies the receiver held
by every sender at the end of a run.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market
variable {n : ℕ} (I : Market n) {e f : Event n} {X T : History n}

def held (X : History n) : History n := X.filter (fun e => ¬ I.Rejected X e)

variable {I}

theorem mem_held : e ∈ I.held X ↔ e ∈ X ∧ ¬ I.Rejected X e := mem_filter

theorem held_subset : I.held X ⊆ X := filter_subset _ _

theorem best_at (I : Market n) (he : e ∈ X) :
    ∃ f ∈ I.held X, f.2 = e.2 := by
  let R := X.filter (fun f => f.2 = e.2)
  have he' : e ∈ R := mem_filter.mpr ⟨he, rfl⟩
  obtain ⟨f, hf, hmax⟩ := exists_max_image R I.keep ⟨_, he'⟩
  obtain ⟨hfx, hfr⟩ := mem_filter.mp hf
  refine ⟨f, mem_held.mpr ⟨hfx, ?_⟩, hfr⟩
  rintro ⟨g, hg, hgf, hlt⟩
  exact (not_lt_of_ge (hmax g (mem_filter.mpr ⟨hg, hgf.trans hfr⟩))) hlt

theorem held_col (he : e ∈ I.held X) (hf : f ∈ I.held X) (h : e.2 = f.2) : e = f := by
  apply I.keep_inj h
  rcases lt_trichotomy (I.keep e) (I.keep f) with hl | heq | hl
  · exact False.elim ((mem_held.mp he).2 ⟨f, held_subset hf, h.symm, hl⟩)
  · exact heq
  · exact False.elim ((mem_held.mp hf).2 ⟨e, held_subset he, h, hl⟩)

theorem Reach.held_row (hx : I.Reach X) (he : e ∈ I.held X) (hf : f ∈ I.held X)
    (h : e.1 = f.1) : e = f := by
  apply I.ask_inj h
  rcases lt_trichotomy (I.ask e) (I.ask f) with hl | heq | hl
  · exact False.elim ((mem_held.mp he).2 (hx.previous (held_subset hf) e ⟨h, hl⟩).2)
  · exact heq
  · exact False.elim ((mem_held.mp hf).2 (hx.previous (held_subset he) f ⟨h.symm, hl⟩).2)

/-- The next-proposal test, stated in terms of actual holders. -/
theorem Reach.ready_iff (hx : I.Reach X) (hn : e ∉ X) :
    I.Ready X e ↔ (∀ f, I.Earlier f e → f ∈ X) ∧
      (∀ f ∈ I.held X, f.1 ≠ e.1) := by
  constructor
  · intro h
    refine ⟨fun f hf => (h f hf).1, ?_⟩
    intro f hf hp
    rcases lt_trichotomy (I.ask f) (I.ask e) with hl | heq | hl
    · exact (mem_held.mp hf).2 (h f ⟨hp, hl⟩).2
    · exact hn (I.ask_inj hp heq ▸ held_subset hf)
    · exact hn (hx.previous (held_subset hf) e ⟨hp.symm, hl⟩).1
  · rintro ⟨done, free⟩ f hf
    refine ⟨done f hf, ?_⟩
    by_contra hb
    exact free f (mem_held.mpr ⟨done f hf, hb⟩) hf.1

theorem Reach.rows_if_covered (hx : I.Reach X)
    (hc : ∀ r : Agent n, ∃ e ∈ X, e.2 = r) :
    ∀ p : Agent n, ∃ e ∈ I.held X, e.1 = p := by
  have hall : (I.held X).image Prod.snd = univ := by
    apply eq_univ_of_forall
    intro r
    obtain ⟨e, he, rfl⟩ := hc r
    obtain ⟨f, hf, hfr⟩ := I.best_at he
    exact mem_image.mpr ⟨f, hf, hfr⟩
  have heq : (I.held X).image Prod.fst = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_image_of_injOn (fun a ha b hb hp => hx.held_row ha hb hp)]
    exact hall ▸ card_image_le
  intro p
  exact mem_image.mp (show p ∈ (I.held X).image Prod.fst from heq.symm ▸ mem_univ p)

theorem Reach.terminal_of_covered (hx : I.Reach X)
    (hc : ∀ r : Agent n, ∃ e ∈ X, e.2 = r) : I.Terminal X := by
  apply terminal_of_stopped hx
  intro e can
  by_contra hn
  obtain ⟨f, hf, hfp⟩ := hx.rows_if_covered hc e.1
  exact ((hx.ready_iff hn).mp can).2 f hf hfp

theorem Terminal.row (h : I.Terminal T) (p : Agent n) :
    ∃ e ∈ I.held T, e.1 = p := by
  by_contra hfree
  let S : History n := univ.filter (fun e => e.1 = p ∧ e ∉ T)
  by_cases hs : S.Nonempty
  · obtain ⟨e, he, hmin⟩ := exists_min_image S I.ask hs
    obtain ⟨hp, hn⟩ := (mem_filter.mp he).2
    apply hn
    apply h.closed
    apply (h.reach.ready_iff hn).mpr
    constructor
    · intro f hf
      by_contra hnf
      exact (not_lt_of_ge (hmin f (mem_filter.mpr
        ⟨mem_univ _, hf.1.trans hp, hnf⟩))) hf.2
    · exact fun f hf hfe => hfree ⟨f, hf, hfe.trans hp⟩
  · apply hfree
    refine h.reach.rows_if_covered ?_ p
    intro r
    refine ⟨(p,r), ?_, rfl⟩
    by_contra hn
    exact hs ⟨(p,r), mem_filter.mpr ⟨mem_univ _, rfl, hn⟩⟩

theorem Terminal.held_card (h : I.Terminal T) : (I.held T).card = n := by
  have heq : (I.held T).image Prod.fst = univ := by
    apply eq_univ_of_forall
    exact fun p => mem_image.mpr (h.row p)
  rw [← card_image_of_injOn (show Set.InjOn Prod.fst (↑(I.held T) : Set (Event n)) from
    fun _ ha _ hb hp => h.reach.held_row ha hb hp), heq]
  simp

/-- If a proposer is held at termination, every other proposal by it
precedes that last offer. -/
theorem Terminal.later (h : I.Terminal T) (he : e ∈ T) (hn : e ∉ I.held T) :
    ∃ f ∈ T, I.Earlier e f := by
  obtain ⟨f, hf, hfp⟩ := h.row e.1
  refine ⟨f, held_subset hf, hfp.symm, ?_⟩
  rcases lt_trichotomy (I.ask e) (I.ask f) with hl | heq | hl
  · exact hl
  · exact False.elim (hn ((I.ask_inj hfp.symm heq).symm ▸ hf))
  · exact False.elim ((mem_held.mp hf).2 (h.reach.previous he f ⟨hfp, hl⟩).2)

/-- Before the final proposal, one receiver is still unaddressed. -/
theorem Terminal.ceiling (h : I.Terminal T) : T.card ≤ n*(n-1)+1 := by
  have hr := h.reach
  cases hr with
  | start => simp
  | @step X e hx fresh can =>
    have hn : ¬ ∀ r : Agent n, ∃ f ∈ X, f.2 = r := by
      intro hc
      exact fresh ((hx.terminal_of_covered hc).closed can)
    obtain ⟨r, hr⟩ := not_forall.mp hn
    have hs : X ⊆ (univ : Finset (Agent n)) ×ˢ ((univ : Finset (Agent n)).erase r) := by
      intro f hf
      exact mem_product.mpr ⟨mem_univ _,
        mem_erase.mpr ⟨fun h => hr ⟨f, hf, h⟩, mem_univ _⟩⟩
    have hcard := card_le_card hs
    rw [card_product, card_erase_of_mem (mem_univ _)] at hcard
    simp only [card_univ, Fintype.card_fin] at hcard
    rw [card_insert_of_not_mem fresh]
    exact Nat.succ_le_succ hcard

end StableMatching.Market
