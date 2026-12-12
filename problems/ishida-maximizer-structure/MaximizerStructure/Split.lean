import MaximizerStructure.Coatom
import MaximizerStructure.Targets

/-!
Bound the first two layers together, separating a group of
common first bidders from all the others.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market
variable (I : Market 4) {t : Agent 4} {f : Event 4} {T : History 4}

def starters (t : Agent 4) := univ.filter (fun p => I.target 0 p = t)

@[simp] theorem mem_starters {p : Agent 4} : p ∈ I.starters t ↔ I.target 0 p = t :=
  by simp [starters]

theorem split_low (t : Agent 4) :
    (I.occupancy 0).card + (I.occupancy 1).card + 1 ≤
      2^(I.starters t).card + 2^(4-(I.starters t).card) := by
  let Q := fun p => (p,I.target 0 p)
  let A := (I.starters t).image Q
  let B := (univ \ I.starters t).image Q
  have hs : I.occupancy 0 ∪ I.occupancy 1 ⊆ A.powerset ∪ B.powerset := by
    intro X hx
    have hu : I.Reach X ∧ (I.holders X).card ≤ 1 := by
      rcases mem_union.mp hx with hx | hx <;>
        exact ⟨mem_states.mp (mem_filter.mp hx).1,by simp [(mem_filter.mp hx).2]⟩
    have hc := hu.2
    rw [hu.1.holders_card] at hc
    have hp : ∀ a ∈ X, Q a.1 = a := fun a ha =>
      first_unique (I.target_first _) (mem_powerset.mp (I.low_subset hx) ha) rfl
    by_cases h : t ∈ X.image Prod.snd
    · apply mem_union_left
      apply mem_powerset.mpr
      intro a ha
      have he : a.2 = t := card_le_one.mp hc _ (mem_image_of_mem _ ha) _ h
      have hq : I.target 0 a.1 = a.2 := congrArg Prod.snd (hp a ha)
      exact mem_image.mpr ⟨a.1,I.mem_starters.mpr (hq.trans he),hp a ha⟩
    · apply mem_union_right
      apply mem_powerset.mpr
      intro a ha
      have hq : I.target 0 a.1 = a.2 := congrArg Prod.snd (hp a ha)
      have hn : a.1 ∉ I.starters t := fun hm =>
        h (mem_image.mpr ⟨a,ha,hq.symm.trans (I.mem_starters.mp hm)⟩)
      exact mem_image.mpr ⟨a.1,mem_sdiff.mpr ⟨mem_univ _,hn⟩,hp a ha⟩
  have hn : 0 < (A.powerset ∩ B.powerset).card :=
    card_pos.mpr ⟨∅,mem_inter.mpr ⟨mem_powerset.mpr (empty_subset _),
      mem_powerset.mpr (empty_subset _)⟩⟩
  have ha := card_le_card hs
  rw [I.low_card] at ha
  have hh := card_union_add_card_inter A.powerset B.powerset
  have hi : Function.Injective Q := fun _ _ he => congrArg Prod.fst he
  have hc : A.card = (I.starters t).card := card_image_of_injective _ hi
  have hd : B.card = 4-(I.starters t).card := by
    rw [show B = (univ \ I.starters t).image Q from rfl,card_image_of_injective _ hi,
      card_sdiff (subset_univ _)]
    simp
  rw [card_powerset,card_powerset,hc,hd] at hh
  omega

variable {I}

theorem Protected.starters_large (h : I.Protected T) (ht : I.Terminal T) (hf : Sole T f) :
    ∃ t, 2 ≤ (I.starters t).card := by
  obtain ⟨a,ha,b,hb,hne,he⟩ := h.duplicate ht hf (by decide)
  have han := I.target_of_position (r := 0) (first_iff_position.mp ha)
  have hbn := I.target_of_position (r := 0) (first_iff_position.mp hb)
  have hm : a.1 ≠ b.1 := fun h => hne (Prod.ext h he)
  refine ⟨a.2,?_⟩
  have hs : ({a.1,b.1} : Finset (Agent 4)) ⊆ I.starters a.2 :=
    insert_subset (I.mem_starters.mpr han)
      (singleton_subset_iff.mpr (I.mem_starters.mpr (hbn.trans he.symm)))
  simpa [hm] using card_le_card hs

end StableMatching.Market
