import MaximizerStructure.Gain
import MaximizerStructure.Full
import StateMaximum.Balance

/-!
Run the market after deleting one proposer. There is one vacancy.
In the full market the vacant receiver has exactly one bidder.
Conversely, deleting that bidder leaves this receiver vacant.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market
variable {n : ℕ} (I : Market n) {p q t s : Agent n} {T X Y : History n} {e f : Event n}

def Vacant (p t : Agent n) : Prop :=
  t ∉ (I.run (univ.erase p)).image Prod.snd

theorem vacancy (p : Agent n) : ∃! t, I.Vacant p t := by
  let R := (I.run (univ.erase p)).image Prod.snd
  have hp := p.isLt
  have hc : (univ \ R).card = 1 := by
    rw [card_sdiff (subset_univ _)]
    simp [R,I.addressed_card,card_erase_of_mem]
    omega
  obtain ⟨t,ht⟩ := card_eq_one.mp hc
  change univ \ (I.run (univ.erase p)).image Prod.snd = {t} at ht
  have eq : ∀ a, I.Vacant p a ↔ a = t := by
    intro a
    rw [← mem_singleton,← ht]
    simp [Vacant]
  exact ⟨t,(eq t).mpr rfl,fun _ h => (eq _).mp h⟩

theorem not_in_deletion (f : Event n) : f ∉ I.run (univ.erase f.1) := by
  intro h
  have hh := mem_image_of_mem Prod.fst h
  rw [I.run_support] at hh
  exact (mem_erase.mp hh).1 rfl

variable {I}

theorem Vacant.unique (ht : I.Vacant p t) (hs : I.Vacant p s) : t = s :=
  (I.vacancy p).unique ht hs

theorem Vacant.terminal (h : I.Vacant p t) (hx : I.Reach X) (hm : t ∈ X.image Prod.snd) :
    I.Terminal (X ∪ I.run (univ.erase p)) := by
  apply (hx.union (I.run_stopped _).reach).terminal_of_covered
  intro a
  apply mem_image.mp
  by_cases hn : I.Vacant p a
  · rw [hn.unique h]
    exact image_subset_image subset_union_left hm
  · exact image_subset_image subset_union_right (not_not.mp hn)

theorem Vacant.forces (h : I.Vacant f.1 t) (ht : I.Terminal T) (hf : f ∈ T)
    (hx : I.Reach X) (hm : t ∈ X.image Prod.snd) : f ∈ X := by
  have hs := (h.terminal hx hm).contains ht.reach hf
  exact (mem_union.mp hs).resolve_right (I.not_in_deletion f)

theorem Reach.first_at (hx : I.Reach X) (hm : t ∈ X.image Prod.snd) :
    ∃ Y e, I.Reach (insert e Y) ∧ e.2 = t ∧ t ∉ Y.image Prod.snd := by
  induction hx with
  | start => simp at hm
  | @step X e hx hn hr ih =>
    by_cases h : t ∈ X.image Prod.snd
    · exact ih h
    · rw [image_insert] at hm
      exact ⟨X,e,.step hx hn hr,((mem_insert.mp hm).resolve_right h).symm,h⟩

theorem Vacant.sole (h : I.Vacant p t) (ht : I.Terminal T) :
    ∃ e, Sole T e ∧ e.2 = t := by
  obtain ⟨Y,e,hy,he,hn⟩ := ht.reach.first_at (ht.covered t)
  have hc := h.terminal hy (mem_image.mpr ⟨e,mem_insert_self _ _,he⟩)
  refine ⟨e,⟨ht.contains hy (mem_insert_self _ _),?_⟩,he⟩
  intro a ha hae
  have hat := hae.trans he
  rcases mem_union.mp (hc.contains ht.reach ha) with h' | h'
  · exact (mem_insert.mp h').resolve_right (fun h => hn (mem_image.mpr ⟨a,h,hat⟩))
  · exact False.elim (h (mem_image.mpr ⟨a,h',hat⟩))

theorem Sole.vacant (hs : Sole T f) (ht : I.Terminal T) : I.Vacant f.1 f.2 := by
  rintro h
  obtain ⟨e,he,hef⟩ := mem_image.mp h
  have heq := hs.2 _ (ht.contains (I.run_stopped _).reach he) hef
  exact I.not_in_deletion f (heq ▸ he)

/-- In particular, if a proposer has addressed every receiver,
all one-proposer deletions leave precisely the same receiver vacant. -/
theorem Exhausts.vacancy (hx : Exhausts T f.1) (hs : Sole T f) (ht : I.Terminal T)
    (p t : Agent n) : I.Vacant p t ↔ t = f.2 := by
  have hv : ∀ a, I.Vacant p a → a = f.2 := by
    intro a ha
    obtain ⟨e,he,hea⟩ := ha.sole ht
    have eq := ht.reach.held_row (hs.held I) (he.held I) (hx.fst he)
    exact hea.symm.trans (congrArg Prod.snd eq.symm)
  obtain ⟨a,ha,_⟩ := I.vacancy p
  exact ⟨hv t,fun he => (he.trans (hv a ha).symm).symm ▸ ha⟩

theorem Protected.vacancy (h : I.Protected T) (ht : I.Terminal T) (hs : Sole T f)
    (p t : Agent n) : I.Vacant p t ↔ t = f.2 :=
  Exhausts.vacancy (h.full ht hs) hs ht p t

end StableMatching.Market
