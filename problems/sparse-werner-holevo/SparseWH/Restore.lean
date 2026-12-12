import SparseWH.Regular

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

namespace Houses

open WernerHolevo.Matching

variable {m : ℕ} {J : Type} (f : J ↪ Fin m × Bool)

def restore (j : J) (z : Bool) : Site (Color m) J → Site (Color m) J
  | .inl (u,a,x) =>
      let v := amount (f j).1
      .inl (if a=(f j).2 then u+v+v else u-v-v,!a,x ^^ z)
  | .inr p => .inr p

theorem restore_inv (j z) : Function.Involutive (restore f j z) := by
  rintro (⟨u,a,x⟩|p)
  · cases h : (f j).2 <;> cases a <;> simp [restore,h]
  rfl

theorem restore_eq (j z) (x : Site (Color m) J) :
    restore f j z x=x ↔ group x=none := by
  rcases x with ⟨u,a,x⟩|p
  · simp [restore,group]
  exact iff_of_true rfl rfl

theorem restored (i s t j) : ∃ z, restore f j z (left i s (chosen f j)) =
    right i t (chosen f j) := by
  let a := (f j).2
  refine ⟨((!a) ^^ s) ^^ (a ^^ t),?_⟩
  simp only [restore,left,right,chosen,lo,hi,↓reduceIte,Function.Embedding.coeFn_mk,
    sub_add_cancel]
  cases h : (f j).2 <;> cases s <;> cases t <;> simp [a,h]

variable [Fintype J]

theorem extra_meet (u a x j z) : ∃ i s t,
    regular f i s t (.inl (u,a,x)) = .inr (j,z) := by
  let e := amount (f j).1
  by_cases h : a=(f j).2
  · let s := (!a) ^^ x
    refine ⟨u+e,s,s ^^ z,?_⟩
    have hl : left (J := J) (u+e) s (chosen f j) = .inl (u,a,x) := by
      simp [left,lo,chosen,h,s,e]
    rw [← hl,regular_first]
    simp
  let t := (f j).2 ^^ x
  have ha : a= !(f j).2 := Rounds.flip h
  refine ⟨u-e,(!z) ^^ t,t,?_⟩
  have hl : right (J := J) (u-e) t (chosen f j) = .inl (u,a,x) := by
    simp [right,hi,chosen,ha,t,e]
  rw [← hl,regular_second]
  simp

end Houses

end SparseWH
