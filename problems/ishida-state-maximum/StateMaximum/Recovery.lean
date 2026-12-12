import StateMaximum.Expansion

/-!
For a fixed set S and one marked colour class C in S, a row
of the current set has at most one nearest stronger member of C
in its level list. All possible additions come from these candidates.
This is the deterministic part of the colour argument in Section 19.
-/

open Finset
open scoped Classical
noncomputable section

namespace StateMaximum.Level
variable {α : Type} [DecidableEq α] (L : Level α)
  (A C : Finset α) {H B : Finset α} {p q r : α}

def nearest (p : α) := C.filter (fun q => L.Next C p q)

def candidates := A.biUnion (L.nearest C)

def nextSets := (L.candidates A C).powerset.image (fun D => A ∪ D)

omit [DecidableEq α] in
theorem nearest_unique (hq : q ∈ L.nearest C p)
    (hr : r ∈ L.nearest C p) : q = r := by
  obtain ⟨hqc,hq,hq'⟩ := mem_filter.mp hq
  obtain ⟨hrc,hr,hr'⟩ := mem_filter.mp hr
  have he := hq.1.trans hr.1.symm
  rcases lt_trichotomy (L.rank q) (L.rank r) with h | h | h
  · exact False.elim (hr' q hqc hq ⟨he.symm,h⟩)
  · exact L.inj he h
  · exact False.elim (hq' r hrc hr ⟨he,h⟩)

theorem candidates_card : (L.candidates A C).card ≤ A.card := by
  calc
    _ ≤ ∑ p ∈ A, (L.nearest C p).card := card_biUnion_le
    _ ≤ ∑ _p ∈ A, 1 := by
      exact sum_le_sum fun _ _ => card_le_one.mpr (fun _ hq _ hr => L.nearest_unique C hq hr)
    _ = _ := by simp

theorem nextSets_card : (L.nextSets A C).card ≤ 2^A.card := by
  refine le_trans card_image_le ?_
  rw [card_powerset]
  exact Nat.pow_le_pow_right (by decide) (L.candidates_card A C)

variable {L A C}

theorem Expansion.recover (he : L.Expansion H A B)
    (hc : B \ A ⊆ C) (hs : C ⊆ H ∪ B) : B ∈ L.nextSets A C := by
  have hsub : B \ A ⊆ L.candidates A C := by
    intro q hq
    obtain ⟨p,hp,ha,hbest⟩ := he.close q hq
    exact mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨hc hq,ha,
      fun z hz => hbest z (hs hz)⟩⟩
  exact mem_image.mpr ⟨B \ A,mem_powerset.mpr hsub,union_sdiff_of_subset he.sub⟩

end StateMaximum.Level
