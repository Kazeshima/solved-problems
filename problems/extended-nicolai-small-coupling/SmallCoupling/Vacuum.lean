import SmallCoupling.Sector
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! All occupation spaces are nonzero and have the same finite dimension. -/

noncomputable section
namespace SmallCoupling

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]

open ContinuousLinearMap Module

omit [CompleteSpace V] in
theorem vacuum {ι : Type} [Nontrivial V] (f : ι → Op V)
    (anti : ∀ i j, ac (f i) (f j) = 0) (s : Finset ι) :
    ∃ v, v ≠ 0 ∧ ∀ i ∈ s, f i v = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨v,hv⟩ := exists_ne (0 : V)
    exact ⟨v,hv,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨v,hv,h⟩ := ih
    by_cases hz : f i v = 0
    · exact ⟨v,hv,by simpa using And.intro hz h⟩
    refine ⟨f i v,hz,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact nil_apply (anti _ _) _
    rw [ac_apply (anti _ _), h j hj, map_zero, neg_zero]

namespace Chain

variable {n : ℕ} [NeZero n] (L : Chain n V)

theorem cell_pos [Nontrivial V] [FiniteDimensional ℂ V] :
    0 < finrank ℂ (L.cell ∅) := by
  let f : ZMod n ⊕ ZMod n → Op V := Sum.elim (fun i => star (L.x i)) L.h
  have a : ∀ i j, ac (f i) (f j) = 0 := by
    rintro (i|i) (j|j)
    · exact ac_star_zero (L.xx _ _)
    · exact (ac_symm _ _).trans (L.hxd _ _)
    · exact L.hxd _ _
    · exact L.hh _ _
  obtain ⟨v,hv,h⟩ := vacuum f a Finset.univ
  have m : v ∈ L.cell ∅ := by
    refine ⟨fun i => h (.inr i) (Finset.mem_univ _),fun i => ?_⟩
    have d : star (L.x i) v = 0 := h (.inl i) (Finset.mem_univ _)
    simp [hole, d]
  letI : Nontrivial (L.cell ∅) := ⟨⟨⟨v,m⟩,0,fun e => hv (congrArg Subtype.val e)⟩⟩
  exact finrank_pos

omit [NeZero n] in
def cellEquiv {i : ZMod n} {S : Finset (ZMod n)} (h : i ∉ S) :
    L.cell S ≃ₗ[ℂ] L.cell (insert i S) where
  toFun v := ⟨L.x i v, L.insert_cell v.property _⟩
  invFun v := ⟨star (L.x i) v, by
    simpa only [Finset.erase_insert h] using L.erase_cell v.property i⟩
  left_inv v := by
    apply Subtype.ext
    have h1 := ac_one (L.xac i) v.val
    rw [L.cell_empty v.property h, map_zero, zero_add] at h1
    exact h1
  right_inv v := by
    apply Subtype.ext
    exact (v.property.2 i).trans (if_pos (Finset.mem_insert_self _ _))
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

omit [NeZero n] in
theorem cell_finrank (s : Finset (ZMod n)) :
    finrank ℂ (L.cell s) = finrank ℂ (L.cell ∅) := by
  induction s using Finset.induction_on with
  | empty => rfl
  | insert _ _ h ih => exact (L.cellEquiv h).finrank_eq.symm.trans ih

open scoped InnerProductSpace

omit [NeZero n] in
theorem cell_orth {s t : Finset (ZMod n)} (h : s ≠ t)
    {v w : V} (hv : v ∈ L.cell s) (hw : w ∈ L.cell t) : ⟪v,w⟫_ℂ = 0 := by
  have step : ∀ i, ⟪L.hole i v,w⟫_ℂ = ⟪v,L.hole i w⟫_ℂ := by
    intro i
    have a : star (L.hole i) = L.hole i := by simp [hole]
    rw [← adjoint_inner_right (L.hole i) v w, ← star_eq_adjoint, a]
  by_contra hn
  apply h
  ext i
  have d := step i
  rw [hv.2 i, hw.2 i] at d
  constructor
  · intro j
    by_contra k
    simp [j,k,hn] at d
  · intro j
    by_contra k
    simp [j,k,Ne.symm hn] at d

end Chain
end SmallCoupling
