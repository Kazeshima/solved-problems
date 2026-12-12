import NextMoment.Partition
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators

/-! Sheet assignments on a finite set have a prescribed default outside it. -/

namespace NextMoment
noncomputable section
open Finset MvPolynomial
set_option linter.unusedSectionVars false
variable {V A : Type*} [DecidableEq V] [Fintype V] [DecidableEq A] (l : A → V)

variable {I : Type*} [Fintype I] [DecidableEq I] [Fintype A]
  {x : I} {T R : Finset A} {i : A} {f : A → I}

def assignments (x : I) (T : Finset A) :=
  univ.filter (fun f : A → I => ∀ i, i ∉ T → f i = x)

@[simp] theorem mem_assignments : f ∈ assignments x T ↔ ∀ i, i ∉ T → f i = x := by
  simp [assignments]

@[simp] theorem assignments_empty (x : I) :
    assignments x (∅ : Finset A) = {fun _ => x} := by
  ext f
  simp [funext_iff]

def restrictTo (x : I) (T : Finset A) (f : A → I) (i : A) :=
  if i ∈ T then f i else x

theorem restrict_mem (x : I) (T : Finset A) (f : A → I) :
    restrictTo x T f ∈ assignments x T := by
  exact mem_assignments.mpr (fun i hi => if_neg hi)

theorem assign_insert (x : I) (hi : i ∉ T) (F : (A → I) → ℝ) :
    (∑ f ∈ assignments x (insert i T), F f) =
     ∑ a : I, ∑ f ∈ assignments x T, F (Function.update f i a) := by
  rw [← sum_product']
  symm
  refine sum_bij' (fun y _ => Function.update y.2 i y.1)
    (fun f _ => (f i,Function.update f i x)) ?_ ?_ ?_ ?_ ?_
  · intro y hy
    refine mem_assignments.mpr (fun j hj => ?_)
    simp only [mem_insert,not_or] at hj
    dsimp only
    rw [Function.update_apply,if_neg hj.1]
    exact mem_assignments.mp (mem_product.mp hy).2 j hj.2
  · intro f hf
    refine mem_product.mpr ⟨mem_univ _,mem_assignments.mpr (fun j hj => ?_)⟩
    dsimp only
    rw [Function.update_apply]
    split
    · rfl
    next h =>
      exact mem_assignments.mp hf j (by simp [h,hj])
  · intro y hy
    have h := mem_assignments.mp (mem_product.mp hy).2 i hi
    simp [← h]
  · intro f _
    simp
  · intro y _
    rfl

def patch (T : Finset A) (f g : A → I) (i : A) := if i ∈ T then f i else g i

theorem assign_union (x : I) (hd : Disjoint T R) (F : (A → I) → ℝ) :
    (∑ f ∈ assignments x (T ∪ R), F f) =
      ∑ f ∈ assignments x T, ∑ g ∈ assignments x R, F (patch T f g) := by
  rw [← sum_product']
  symm
  refine sum_bij' (fun y _ => patch T y.1 y.2)
    (fun f _ => (restrictTo x T f,restrictTo x R f)) ?_ ?_ ?_ ?_ ?_
  · intro y hy
    refine mem_assignments.mpr (fun j hj => ?_)
    simp only [mem_union,not_or] at hj
    dsimp only
    rw [patch,if_neg hj.1]
    exact mem_assignments.mp (mem_product.mp hy).2 j hj.2
  · intro f _
    exact mem_product.mpr ⟨restrict_mem ..,restrict_mem ..⟩
  · intro y hy
    obtain ⟨hf,hg⟩ := mem_product.mp hy
    apply Prod.ext
    · funext j
      by_cases h : j ∈ T
      · simp [restrictTo,patch,h]
      · simp [restrictTo,h,mem_assignments.mp hf j h]
    · funext j
      by_cases h : j ∈ R
      · simp [restrictTo,patch,h,disjoint_right.mp hd h]
      · simp [restrictTo,h,mem_assignments.mp hg j h]
  · intro f hf
    funext j
    by_cases h : j ∈ T
    · simp [patch,restrictTo,h]
    by_cases k : j ∈ R
    · simp [patch,restrictTo,h,k]
    simp [patch,restrictTo,h,k,mem_assignments.mp hf j (by simp [h,k])]
  · intro y _
    rfl

end
end NextMoment
