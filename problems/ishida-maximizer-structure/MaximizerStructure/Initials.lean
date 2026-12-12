import MaximizerStructure.Full
import StateMaximum.Record

/-!
Run without the proposers whose first choice is t. Each proposer who
never bids at t in the original market still reaches its terminal
partner, and faces competition there. A sole offer in this smaller
run forces a noninitial visit to t. The same obstruction implies an
inclusion of prefixes at every receiver with just two bidders.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market
variable {n : ℕ} (I : Market n) {e f : Event n} {T X : History n} {t : Agent n}

/-- Proposers not starting at t. -/
def elsewhere (t : Agent n) := univ.filter (fun p => (p,t) ∉ I.first)

@[simp] theorem mem_elsewhere {p : Agent n} : p ∈ I.elsewhere t ↔ (p,t) ∉ I.first :=
  by simp [elsewhere]

variable {I}

theorem Reach.before_address (hx : I.Reach X) (hn : t ∉ X.image Prod.snd) :
    X ⊆ I.run (I.elsewhere t) := by
  apply (I.run_stopped _).contains hx
  intro p hp
  have hf : (p,t) ∈ I.first := by simpa using hp
  by_contra! h
  obtain ⟨a,ha,he⟩ := mem_image.mp (pointers_pos.mp h)
  have he' : a.1 = (p,t).1 := he
  rcases lt_trichotomy (I.ask a) (I.ask (p,t)) with hlt | heq | hgt
  · exact mem_first.mp hf ⟨a,he',hlt⟩
  · exact hn (mem_image.mpr ⟨a,ha,congrArg Prod.snd (I.ask_inj he' heq)⟩)
  · exact hn (mem_image_of_mem Prod.snd (hx.previous ha (p,t) ⟨he'.symm,hgt⟩).1)

theorem Protected.after_deletion (h : I.Protected T) (ht : I.Terminal T)
    (hf : f ∈ I.held T) (hm : (f.1,t) ∉ T) :
    f ∈ I.held (I.run (I.elsewhere t)) ∧
      ∃ a ∈ I.run (I.elsewhere t), a ≠ f ∧ a.2 = f.2 := by
  obtain ⟨X,a,hx,hn,hf',ha,hne,he⟩ := h.contest ht hf hm
  have hsub := hx.before_address hn
  refine ⟨mem_held.mpr ⟨hsub hf',?_⟩,a,hsub ha,hne,he⟩
  rintro ⟨b,hb,hbf⟩
  exact (mem_held.mp hf).2 ⟨b,ht.contains (I.run_stopped _).reach hb,hbf⟩

/-- Unless all proposers start at t, at least one arrives at t later. -/
theorem Protected.nonfirst (h : I.Protected T) (ht : I.Terminal T)
    (hs : (I.elsewhere t).Nonempty) :
    ∃ p, (p,t) ∈ T ∧ (p,t) ∉ I.first := by
  obtain ⟨e,he,hu⟩ := I.single_offer hs
  have hm : e.1 ∈ I.elsewhere t := by
    rw [← I.run_holders (I.elsewhere t)]
    exact mem_image_of_mem Prod.fst he
  refine ⟨e.1,?_,(I.mem_elsewhere).mp hm⟩
  apply by_contra
  intro hn
  obtain ⟨f,hf,hfe⟩ := ht.row e.1
  have hn' : (f.1,t) ∉ T := by rw [hfe]; exact hn
  obtain ⟨hf',a,ha,hne,haf⟩ := h.after_deletion ht hf hn'
  have eq := (I.run_stopped _).reach.held_row hf' he hfe
  exact hne ((hu a ha (haf.trans (congrArg Prod.snd eq))).trans eq.symm)

theorem Terminal.ask_le_winner (ht : I.Terminal T) (hf : f ∈ I.held T)
    (he : e ∈ T) (hp : e.1 = f.1) : I.ask e ≤ I.ask f := by
  by_contra! hlt
  exact (mem_held.mp hf).2 (ht.reach.previous he f ⟨hp.symm,hlt⟩).2

/-- The winner must have visited every receiver preceding this column
on all the other bidders' lists. -/
theorem Protected.intersection (h : I.Protected T) (ht : I.Terminal T)
    (hf : f ∈ I.held T)
    (hv : ∀ a ∈ T, a ≠ f → a.2 = f.2 → I.ask (a.1,t) < I.ask a) :
    (f.1,t) ∈ T := by
  by_contra hm
  obtain ⟨X,a,hx,hn,_,ha,hne,he⟩ := h.contest ht hf hm
  exact hn (mem_image_of_mem Prod.snd
    (hx.previous ha (a.1,t) ⟨rfl,hv a (ht.contains hx ha) hne he⟩).1)

/-- In particular, with two bidders the winner's rank is at least
the losing bidder's rank at the same receiver. -/
theorem Protected.two_bidders (h : I.Protected T) (ht : I.Terminal T)
    (hf : f ∈ I.held T) (he : e.2 = f.2)
    (hu : ∀ a ∈ T, a ≠ f → a.2 = f.2 → a = e) :
    I.position e ≤ I.position f := by
  unfold position
  apply card_le_card
  intro t ht'
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rcases (mem_filter.mp ht').2.lt_or_eq with hlt | heq
  · refine ht.ask_le_winner (e := (f.1,t)) hf ?_ rfl
    apply h.intersection ht hf
    intro a ha hne he'
    rwa [hu a ha hne he']
  · have eq := I.ask_inj (e := (e.1,t)) (f := e) rfl heq
    have eq' : t = f.2 := (congrArg Prod.snd eq).trans he
    rw [eq']

end StableMatching.Market
