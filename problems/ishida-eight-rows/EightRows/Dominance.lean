import EightRows.RankEnvelope

/-!
Symmetry and monotonicity of the bounds in a restriction. The solver
may sort its terminal rank vectors and discard dominated vectors.
The upper envelope can be verified on any family of vectors covering
the actual terminal ranks.
-/

open Finset
open scoped Classical
noncomputable section

namespace StableMatching.Market
open EightRows
variable {n h b : ℕ} {S : Finset (Agent n)} {x y : Agent n → ℕ}

/-- Coordinatewise domination after rematching proposers in S. -/
def RankDominates (S : Finset (Agent n)) (x y : Agent n → ℕ) :=
  ∃ σ : Agent n → Agent n, Set.MapsTo σ (↑S) (↑S) ∧ Set.InjOn σ (↑S) ∧
    ∀ p ∈ S, x p ≤ y (σ p)

theorem RankDominates.weight (hd : RankDominates S x y) (h b : ℕ) :
    profileWeight h b S x ≤ profileWeight h b S y := by
  obtain ⟨σ,hm,hi,hle⟩ := hd
  have he : S.image σ = S := by
    refine eq_of_subset_of_card_le ?_ (by rw [card_image_of_injOn hi])
    intro a ha
    obtain ⟨i,hp,rfl⟩ := mem_image.mp ha
    exact hm hp
  refine weighted_injection _ _ (fun U => U.image σ) _ _ ?_ ?_ ?_
  · intro U hu
    obtain ⟨hs,hcount⟩ := mem_filter.mp hu
    obtain ⟨hu',hsize⟩ := mem_filter.mp hs
    have sub := mem_powerset.mp hu'
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr ?_,?_⟩,?_⟩
    · intro a ha
      obtain ⟨i,hp,rfl⟩ := mem_image.mp ha
      exact hm (sub hp)
    · exact le_trans (Nat.add_le_add_left card_image_le _) hsize
    · have hsub : shortRanks h (S \ U.image σ) y ⊆ (shortRanks h (S \ U) x).image σ := by
        intro a ha
        obtain ⟨hmem,hr⟩ := mem_filter.mp ha
        obtain ⟨hm,hne⟩ := mem_sdiff.mp hmem
        obtain ⟨i,hp,rfl⟩ := mem_image.mp (show a ∈ S.image σ by rwa [he])
        have hi : i ∉ U := fun hi => hne (mem_image_of_mem σ hi)
        exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_sdiff.mpr ⟨hp,hi⟩,(hle i hp).trans hr⟩,rfl⟩
      exact (card_le_card hsub).trans (card_image_le.trans hcount)
  · intro U hu V hv he
    change U.image σ = V.image σ at he
    have su := mem_powerset.mp (mem_filter.mp (mem_filter.mp hu).1).1
    have sv := mem_powerset.mp (mem_filter.mp (mem_filter.mp hv).1).1
    ext p
    constructor
    · intro hp
      have hy : σ p ∈ V.image σ := he ▸ mem_image_of_mem σ hp
      obtain ⟨q,hq,heq⟩ := mem_image.mp hy
      exact hi (sv hq) (su hp) heq ▸ hq
    · intro hp
      have hx : σ p ∈ U.image σ := he.symm ▸ mem_image_of_mem σ hp
      obtain ⟨q,hq,heq⟩ := mem_image.mp hx
      exact hi (su hq) (sv hp) heq ▸ hq
  · intro U hu
    have sub := mem_powerset.mp (mem_filter.mp (mem_filter.mp hu).1).1
    have hi' : Set.InjOn σ (↑U) := fun _ ha _ hb => hi (sub ha) (sub hb)
    rw [prod_image hi']
    exact prod_le_prod (fun _ _ => Nat.zero_le _) fun i hmem =>
      Nat.sub_le_sub_right (min_le_min le_rfl (hle i (sub hmem))) _

theorem RankDominates.moment (hd : RankDominates S x y) (h b L : ℕ) :
    profileMoment h b L S x ≤ profileMoment h b L S y := by
  obtain ⟨σ,hm,hi,hle⟩ := hd
  refine weighted_injection _ _ σ _ _ hm hi ?_
  intro p hp
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (min_le_min le_rfl (min_le_min le_rfl (hle p hp))) _)

theorem RankDominates.score (hd : RankDominates S x y) (h b L : ℕ) :
    profileScore h b L S x ≤ profileScore h b L S y :=
  Nat.add_le_add (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right (hd.weight h b) _))) (hd.moment h b L)

/-- It suffices to check a covering family of terminal rank vectors,
independently for each restriction. -/
theorem profile_envelope_eight (J : Market 8) (hh : 4 ≤ h) (b : ℕ)
    (F : Finset (Agent 8) → Finset (Agent 8 → ℕ))
    (cover : ∀ S ∈ upperSets 8 (h+1), ∃ v ∈ F S, RankDominates S (J.trials S) v) :
    12 * (J.occupancy h).card ≤
      12 + ∑ S ∈ upperSets 8 (h+1), (F S).sup (profileScore h b 12 S) := by
  refine le_trans (rank_envelope_eight J hh b) ?_
  apply Nat.add_le_add_left
  apply sum_le_sum
  intro S hs
  obtain ⟨v,hv,hd⟩ := cover S hs
  exact (hd.score h b 12).trans (le_sup (f:=profileScore h b 12 S) hv)

end StableMatching.Market
