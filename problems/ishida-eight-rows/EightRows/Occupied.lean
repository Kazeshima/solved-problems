import StateMaximum.Represented

/-!
The occupied receiver set is constant within each capped grid.
Filters by receiver support therefore cost only one additional
predicate on each grid index.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market
variable {n : ℕ} {I : Market n} {B : Agent n → ℕ} {X : History n}

/-- Capping every row outside the inactive set at zero preserves the
receiver set. This statement concerns the set of occupied receivers,
not all counters of the inactive proposers. -/
theorem PrefixRun.occupied (hx : I.PrefixRun B X) :
    X.image Prod.snd = (I.cappedRun B (I.inactive B X)).image Prod.snd := by
  refine Subset.antisymm ?_ (image_subset_image (hx.capped_subset (subset_refl _)))
  rw [hx.1.occupied rfl]
  apply image_subset_image
  apply (I.capped_stop B _).contains (I.run_stopped _).reach
  intro p _
  simp only
  split
  · exact le_trans (pointers_mono (hx.1.run_subset (subset_refl _)) p) (hx.2 p)
  · rename_i hp
    exact (I.run_stopped _).bound _ (fun h => hp (I.mem_inactive.mpr (.inl h)))

variable (I B)

/-- Simultaneous filters on positive first-choice groups and on the
occupied receiver set, including the condition of at most one colour. -/
theorem occupied_formula (C : Finset (Finset (Agent n))) (P : Finset (Agent n) → Prop)
    (hb : ∀ p, 0 < B p)
    (hd : ∀ A ∈ C, ∀ D ∈ C, A ≠ D → Disjoint A D) (hc : C.biUnion id = univ) :
    ((I.prefixes B).filter (fun X => represented C X ∧ P (X.image Prod.snd))).card =
      ∑ K ∈ (univ : Finset (Agent n)).powerset.filter
          (fun K => P ((I.cappedRun B K).image Prod.snd)),
        ∏ G ∈ C, (I.volume B K G - avoid K G) := by
  let V := (I.prefixes B).filter (fun X => represented C X ∧ P (X.image Prod.snd))
  let T := (univ : Finset (Agent n)).powerset.filter
    (fun K => P ((I.cappedRun B K).image Prod.snd))
  have hm : Set.MapsTo (I.inactive B) (↑V) (↑T) := by
    intro X hx
    obtain ⟨hp,_,hq⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),
      by rwa [← (I.mem_prefixes.mp hp).occupied]⟩
  rw [card_eq_sum_card_fiberwise hm]
  apply sum_congr rfl
  intro K hk
  rw [← I.represented_formula B K C hb hd hc]
  congr 1
  ext X
  simp only [V,mem_filter]
  constructor
  · exact fun h => ⟨h.1.1,h.2,h.1.2.1⟩
  · rintro ⟨hp,hh,hr⟩
    refine ⟨⟨hp,hr,?_⟩,hh⟩
    rw [(I.mem_prefixes.mp hp).occupied,hh]
    exact (mem_filter.mp hk).2

end StableMatching.Market
