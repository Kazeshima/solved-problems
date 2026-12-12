import NextMoment.SplitLift

/-! Pair terms with and without the hard bond before summing. -/

namespace NextMoment
noncomputable section
namespace Cover
open Finset
set_option linter.unusedSectionVars false
variable {V E I : Type*} [DecidableEq V] [DecidableEq E] {G : Cover V E I}
variable {U W : Finset V} {D L : Finset E} {u : V} {e : E}

variable {A K M : Finset E} {S T R : Finset V}

variable {D' L' : Finset E} {i j : E} {H : Finset (Option (E × Bool))}

open scoped Classical in
def residual (G : Cover V E I) (A : Finset E) (U : Finset V) (u : V) :=
  (ordinarySet A (G.star A u)).powerset.filter fun H =>
    (G.double u).Failed (twice U) (insert none H) ∧ ¬ (G.double u).Failed (twice U) H

theorem mem_residual :
    H ∈ G.residual A U u ↔ H ⊆ ordinarySet A (G.star A u) ∧
      (G.double u).Failed (twice U) (insert none H) ∧ ¬ (G.double u).Failed (twice U) H := by
  classical
  simp [residual]

theorem paired_sum (hu : u ∈ U) (A : Finset E) (w : E → ℝ) (G : Cover V E I) :
    (∑ H ∈ (G.double u).family (G.doubleSet A u) (twice U),
      ∏ k ∈ H, slotWeights nameOf w k) =
    -∑ H ∈ G.residual A U u, ∏ k ∈ H, slotWeights nameOf w k := by
  classical
  let F := G.double u
  let v : Option (E × Bool) → ℝ := slotWeights nameOf w
  unfold family doubleSet residual
  rw [sum_filter,sum_powerset_insert none_out,← sum_add_distrib,sum_filter,← sum_neg_distrib]
  apply sum_congr rfl
  intro H hH
  have hn := not_mem_mono (mem_powerset.mp hH) none_out
  have hhard : v none = -1 := rfl
  have hprod : (∏ k ∈ insert none H, v k) = -(∏ k ∈ H, v k) := by
    rw [prod_insert hn,hhard,neg_one_mul]
  change (if F.Failed (twice U) H then ∏ k ∈ H, v k else 0) +
      (if F.Failed (twice U) (insert none H) then ∏ k ∈ insert none H, v k else 0) =
    -(if F.Failed (twice U) (insert none H) ∧ ¬ F.Failed (twice U) H
      then ∏ k ∈ H, v k else 0)
  rw [hprod]
  by_cases h : F.Failed (twice U) H
  · have hh : F.Failed (twice U) (insert none H) := by
      apply h.enlarge (subset_insert ..)
      intro k hk
      rcases mem_insert.mp hk with rfl|hs
      · exact ⟨some_twice.mpr hu,none_twice⟩
      · exact h.edges k hs
    simp [h,hh]
  · simp [h]
    split <;> simp

theorem ordinary_decompose (h : H ⊆ ordinarySet D L) :
    ∃ D' ⊆ D, ∃ L' ⊆ L, H = ordinarySet D' L' := by
  let X := D.filter (fun i => primary i ∈ H)
  let Y := L.filter (fun i => extra i ∈ H)
  refine ⟨X,filter_subset ..,Y,filter_subset ..,Subset.antisymm ?_ ?_⟩
  · intro k hk
    rcases ordinary_cases (h hk) with ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩
    · exact primary_mem.mpr (mem_filter.mpr ⟨hi,hk⟩)
    · exact extra_mem.mpr (mem_filter.mpr ⟨hi,hk⟩)
  · intro k hk
    rcases ordinary_cases hk with ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩ <;> exact (mem_filter.mp hi).2

theorem projected_double (hd : D ⊆ A) (hl : L ⊆ A) :
    projected A nameOf (insert none (ordinarySet D L)) = D ∪ L := by
  ext i
  rw [mem_projected]
  constructor
  · rintro ⟨_,k,hk,ho⟩
    rcases mem_insert.mp hk with rfl|hk
    · contradiction
    rcases ordinary_cases hk with ⟨j,hj,rfl⟩|⟨j,hj,rfl⟩
    · obtain rfl : j = i := Option.some.inj ho
      exact mem_union_left _ hj
    · obtain rfl : j = i := Option.some.inj ho
      exact mem_union_right _ hj
  · intro h
    rcases mem_union.mp h with h|h
    · exact ⟨hd h,primary i,mem_insert_of_mem (primary_mem.mpr h),rfl⟩
    · exact ⟨hl h,extra i,mem_insert_of_mem (extra_mem.mpr h),rfl⟩

end Cover
end
end NextMoment
