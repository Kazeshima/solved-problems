import MaximizerStructure.Survivors

/-!
The exact change in the number of reachable states is the number of
bonuses minus the number of lost old histories. Both counts are tests
on the original market, with no reference to the modified schedules.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market.Move
variable {n : ℕ} {I : Market n} {a e f g : Event n} {T X Y Z : History n}

variable (m : I.Move T f g)
include m

/-- All the surviving old states and all the bonuses, as a disjoint union. -/
theorem decomposition :
    (I.insertOffer f g).states =
      (I.states.filter (survives I f g)).image (lift f g) ∪
      (I.states.filter (bonus I f g)).image (lower f g) := by
  ext X
  rw [mem_states,mem_union]
  constructor
  · intro hx
    let Y := X.image (shadow g f)
    have hy : I.Reach Y := m.reverse hx (m.subset hx)
    have hm : Y ∈ I.states.filter (survives I f g) :=
      mem_filter.mpr ⟨mem_states.mpr hy,m.survives_projection hx⟩
    have hl : lower f g Y = X.erase f := m.reverse_lower hx
    by_cases hn : f ∈ X
    · left
      refine mem_image.mpr ⟨Y,hm,?_⟩
      have hb : both f g Y := m.reverse_both hx hn
      rw [lift,if_pos hb,hl,insert_erase hn]
    rw [erase_eq_of_not_mem hn] at hl
    by_cases hb : both f g Y
    · right
      exact mem_image.mpr ⟨Y,mem_filter.mpr
        ⟨mem_states.mpr hy,hb,m.no_restore hx hn⟩,hl⟩
    · left
      refine mem_image.mpr ⟨Y,hm,?_⟩
      rw [lift,if_neg hb,hl]
  · rintro (ha | hb)
    · obtain ⟨Y,hy,rfl⟩ := mem_image.mp ha
      obtain ⟨hy,hs⟩ := mem_filter.mp hy
      exact m.replay_survivor (mem_states.mp hy) hs
    · obtain ⟨Y,hy,rfl⟩ := mem_image.mp hb
      obtain ⟨hy,hs⟩ := mem_filter.mp hy
      exact m.replay_lower (mem_states.mp hy) hs.2

theorem exact_count :
    (I.insertOffer f g).states.card =
      (I.states.filter (survives I f g)).card +
      (I.states.filter (bonus I f g)).card := by
  have hd : Disjoint ((I.states.filter (survives I f g)).image (lift f g))
      ((I.states.filter (bonus I f g)).image (lower f g)) := by
    apply disjoint_left.mpr
    intro X ha hb
    obtain ⟨Y,hy,rfl⟩ := mem_image.mp hb
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    exact m.outside (mem_states.mp hy) hy'.1 (image_subset_image (filter_subset _ _) ha)
  rw [m.decomposition,card_union_of_disjoint hd,
    card_image_of_injOn (m.inj.mono (filter_subset _ _)),
    card_image_of_injOn (m.lower_inj.mono (filter_subset _ _))]

theorem balance :
    (I.insertOffer f g).states.card +
      (I.states.filter (fun X => ¬ survives I f g X)).card =
    I.states.card + (I.states.filter (bonus I f g)).card := by
  rw [m.exact_count]
  have h : (I.states.filter (fun X => ¬ survives I f g X)) =
      I.states \ (I.states.filter (survives I f g)) := by
    ext X
    simp only [mem_sdiff,mem_filter]
    tauto
  rw [h,card_sdiff (filter_subset _ _)]
  have hle := card_le_card (filter_subset (survives I f g) I.states)
  omega

theorem lost_ge_bonus (best : (I.insertOffer f g).states.card ≤ I.states.card) :
    (I.states.filter (bonus I f g)).card ≤
    (I.states.filter (fun X => ¬ survives I f g X)).card := by
  have h := m.balance
  omega

end StableMatching.Market.Move
