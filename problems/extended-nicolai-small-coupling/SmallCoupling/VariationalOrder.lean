import SmallCoupling.Frame

/-! Identification of both variational orders in a basis sorted by absolute eigenvalue. -/

noncomputable section
namespace SmallCoupling

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]

open Module Submodule ContinuousLinearMap

omit [CompleteSpace V]

namespace Ordered

variable {m : ℕ} {a : Op V} {b : OrthonormalBasis (Fin m) ℂ V} {f : Fin m → ℝ}

theorem first (h : Ordered a b f) (i : Fin m) : Many a |f i| (i.val+1) := by
  let j := Fin.castLEEmb i.isLt
  refine ⟨part b j,part_dim _ _,?_⟩
  intro v hv
  apply le_of_sq_le_sq _ (by positivity)
  rw [h.norm_sq,scale b]
  apply Finset.sum_le_sum
  intro t _
  by_cases z : t ∈ Set.range j
  · obtain ⟨k,rfl⟩ := z
    have d : j k ≤ i := Fin.le_def.mpr (Nat.le_of_lt_succ k.isLt)
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (h.order d) (norm_nonneg _)) _
  simp [part_zero b j hv z]

theorem last (h : Ordered a b f) (i : Fin m) : Expands a |f i| (i.rev.val+1) := by
  let j := (Fin.castLEEmb i.rev.isLt).trans Fin.revPerm.toEmbedding
  refine ⟨part b j,part_dim _ _,?_⟩
  intro v hv
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [h.norm_sq,scale b]
  apply Finset.sum_le_sum
  intro t _
  by_cases z : t ∈ Set.range j
  · obtain ⟨k,rfl⟩ := z
    have d : i ≤ j k := by
      change i ≤ (Fin.castLE i.rev.isLt k).rev
      rw [← Fin.rev_le_rev,Fin.rev_rev]
      exact Fin.le_def.mpr (Nat.le_of_lt_succ k.isLt)
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (h.order d) (norm_nonneg _)) _
  simp [part_zero b j hv z]

theorem identify [FiniteDimensional ℂ V] (h : Ordered a b f) (i : Fin m) :
    low a (i.val+1) = |f i| ∧ high a (i.rev.val+1) = |f i| := by
  apply variational_match a _ (h.first i) (h.last i)
  have e : finrank ℂ V = m := (finrank_eq_card_basis b.toBasis).trans (Fintype.card_fin _)
  rw [e,Fin.val_rev]
  omega

end Ordered
end SmallCoupling
