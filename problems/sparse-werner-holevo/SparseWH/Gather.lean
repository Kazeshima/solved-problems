import SparseWH.Single

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

namespace Single

variable {V G : Type} [Fintype V] [Fintype G]

abbrev select (f : V → G) (s : Finset G) := {x : V // f x ∈ s}

def grow (f : V → G) {s : Finset G} {g : G} (h : g ∉ s) :
    {x : V // f x = g} ⊕ select f s ≃ select f (insert g s) where
  toFun
    | .inl x => ⟨x.1,mem_insert.mpr (Or.inl x.2)⟩
    | .inr x => ⟨x.1,mem_insert.mpr (Or.inr x.2)⟩
  invFun x := if he : f x.1=g then .inl ⟨x.1,he⟩ else
    .inr ⟨x.1,(mem_insert.mp x.2).resolve_left he⟩
  left_inv := by
    rintro (x|x)
    · simp [x.2]
    have hn : f x.1 ≠ g := fun e => h (e ▸ x.2)
    simp [hn]
  right_inv := by
    intro x
    by_cases he : f x.1=g <;> simp [he]

theorem gather (f : V → G) (E : V → V → Prop) (same : ∀ x y, E x y → f x=f y)
    (each : ∀ g, Single (fun a b : {x : V // f x=g} => E a.1 b.1)) : Single E := by
  have aux (s : Finset G) : Single (fun a b : select f s => E a.1 b.1) := by
    induction s using Finset.induction_on with
    | empty =>
      letI : IsEmpty (select f ∅) := ⟨fun x => by simpa using x.2⟩
      exact ⟨Light.empty,fun x => isEmptyElim x⟩
    | @insert g s h ih =>
      let e := grow f h
      apply ((each g).join ih).along e.symm
      intro a b hab
      obtain ⟨(x|x),rfl⟩ := e.surjective a <;> obtain ⟨(y|y),rfl⟩ := e.surjective b <;>
        rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
      · exact hab
      · have he : f x.1=f y.1 := same _ _ hab
        exact (h (x.2 ▸ he.symm ▸ y.2)).elim
      · have he : f x.1=f y.1 := same _ _ hab
        exact (h (y.2 ▸ he ▸ x.2)).elim
      exact hab
  let e : V ≃ select f univ := {
    toFun := fun x => ⟨x,mem_univ _⟩
    invFun := fun x => x.1
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }
  exact (aux univ).along e (fun _ _ h => h)

end Single

end SparseWH
