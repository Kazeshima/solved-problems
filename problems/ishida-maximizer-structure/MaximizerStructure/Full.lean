import MaximizerStructure.Essential
import StableMatching.Blocks
import StableMatching.Events

/-!
The sole terminal bidder in a protected market visits every receiver.
Hence its vertex is adjacent to every other vertex in the graph on
proposers sharing a receiver. This gives both kinds of primeness.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market
variable {n : ℕ} {I : Market n} {a e f g : Event n} {T X : History n} {p q : Agent n}

/-- Some receiver has a single bidder, even without optimality. -/
theorem Terminal.sole_exists (ht : I.Terminal T) (hn : 0 < n) :
    ∃ f, Sole T f := by
  have hr := ht.reach
  cases hr with
  | start =>
    obtain ⟨e,he,_⟩ := ht.row ⟨0,hn⟩
    have := held_subset he
    simp at this
  | @step X e hx fresh can =>
    have hn' : e.2 ∉ X.image Prod.snd := by
      intro hm
      have hc : ∀ t : Agent n, ∃ a ∈ X, a.2 = t := by
        intro t
        have h := ht.covered t
        rw [image_insert,insert_eq_of_mem hm] at h
        exact mem_image.mp h
      exact fresh ((hx.terminal_of_covered hc).closed can)
    refine ⟨e,mem_insert_self _ _,?_⟩
    intro a ha he
    rcases mem_insert.mp ha with h | h
    · exact h
    · exact False.elim (hn' (mem_image.mpr ⟨a,h,he⟩))

/-- All receivers have been visited by p. -/
def Exhausts (T : History n) (p : Agent n) : Prop := ∀ t, (p,t) ∈ T

theorem Exhausts.fst (h : Exhausts T p) (hs : Sole T f) : p = f.1 :=
  congrArg Prod.fst (hs.2 (p,f.2) (h _) rfl)

theorem Exhausts.communicates (h : Exhausts T p) (ht : I.Terminal T) (q : Agent n) :
    ∃ t, (p,t) ∈ T ∧ (q,t) ∈ T := by
  obtain ⟨⟨b,t⟩,hb,hq⟩ := ht.row q
  exact ⟨t,h t,by rw [← hq]; exact held_subset hb⟩

theorem Exhausts.prime (h : Exhausts T p) (ht : I.Terminal T) : I.Prime := by
  apply ht.prime_iff.mpr
  intro S hs hn sep
  obtain ⟨a,ha⟩ := hs
  obtain ⟨r,hp,har⟩ := h.communicates ht a
  have hm : p ∈ S := sep _ har _ hp rfl ha
  apply hn
  apply eq_univ_of_forall
  intro b
  obtain ⟨s,hp',hbs⟩ := h.communicates ht b
  exact sep _ hp' _ hbs rfl hm

theorem Protected.unique_row (h : I.Protected T) (ht : I.Terminal T)
    (hn : 0 < n) : ∃! p, Exhausts T p := by
  obtain ⟨f,hf⟩ := ht.sole_exists hn
  exact ⟨f.1,h.full ht hf,fun _ hp => hp.fst hf⟩

theorem Protected.unique_offer (h : I.Protected T) (ht : I.Terminal T)
    (hn : 0 < n) : ∃! f, Sole T f := by
  obtain ⟨f,hf⟩ := ht.sole_exists hn
  have hp : Exhausts T f.1 := h.full ht hf
  refine ⟨f,hf,?_⟩
  intro g hg
  exact ht.reach.held_row (hg.held I) (hf.held I) (hp.fst hg).symm

theorem Protected.doublyPrime (h : I.Protected T) (ht : I.Terminal T)
    (hn : 0 < n) : I.DoublyPrime := by
  obtain ⟨_,hp,_⟩ := h.unique_row ht hn
  exact doublyPrime_iff.mpr (hp.prime ht)

theorem Protected.no_event_cut (h : I.Protected T) (ht : I.Terminal T)
    (hn : 0 < n) : ∀ A ⊆ T, A.Nonempty → A ≠ T → ¬ I.EventCut A :=
  ht.no_event_cut_iff.mp (h.doublyPrime ht hn).2

/-- All earlier offers of the full row must be present already. -/
theorem Exhausts.earlier (h : Exhausts T f.1) (ht : I.Terminal T) (hf : f ∈ I.held T)
    {t : Agent n} (hne : t ≠ f.2) : I.Earlier (f.1,t) f := by
  refine ⟨rfl,?_⟩
  rcases lt_trichotomy (I.ask (f.1,t)) (I.ask f) with hlt | heq | hgt
  · exact hlt
  · exact False.elim (hne (congrArg Prod.snd (I.ask_inj (e := (f.1,t)) (f := f) rfl heq)))
  · exact False.elim ((mem_held.mp hf).2 (ht.reach.previous (h t) f ⟨rfl,hgt⟩).2)

/-- The single bidder's last offer occurs only in the terminal state.
This makes the last event independent of the schedule. -/
theorem Protected.last_only (h : I.Protected T) (ht : I.Terminal T) (hs : Sole T f)
    (hx : I.Reach X) : f ∈ X ↔ X = T := by
  constructor
  · intro hm
    have hp : Exhausts T f.1 := h.full ht hs
    apply Terminal.unique _ ht
    apply hx.terminal_of_covered
    intro t
    by_cases he : t = f.2
    · exact ⟨f,hm,he.symm⟩
    · exact ⟨(f.1,t),(hx.previous hm _ (hp.earlier ht (hs.held I) he)).1,rfl⟩
  · intro he
    exact he.symm ▸ hs.1

end StableMatching.Market
