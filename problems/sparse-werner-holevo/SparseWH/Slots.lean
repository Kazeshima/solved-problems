import SparseWH.Houses

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

namespace Houses

open WernerHolevo.Matching

variable {m : ℕ}

def amount (e : Fin m) : Color m := ↑(e.val+1)
def lo (i : Color m) (e : Fin m) := i-amount e
def hi (i : Color m) (e : Fin m) := i+amount e

theorem point (i x : Color m) :
    x=i ∨ ∃ e, x=lo i e ∨ x=hi i e := by
  obtain ⟨⟨(_|e),b⟩,h⟩ := (iso i).surjective (some x)
  · cases b
    · contradiction
    exact Or.inl (Option.some.inj h.symm)
  cases b
  · exact Or.inr ⟨e,Or.inl (Option.some.inj h.symm)⟩
  exact Or.inr ⟨e,Or.inr (Option.some.inj h.symm)⟩

theorem edge (x y : Color m) (h : x ≠ y) : ∃ i e, Same x y (lo i e) (hi i e) := by
  obtain ⟨i,⟨(_|e),b⟩,hx,hy⟩ := opposite x y h
  · cases b <;> contradiction
  refine ⟨i,e,?_⟩
  cases b
  · exact Or.inl ⟨Option.some.inj hx.symm,Option.some.inj hy.symm⟩
  exact Or.inr ⟨Option.some.inj hx.symm,Option.some.inj hy.symm⟩

abbrev Cell (m : ℕ) := Fin m × Bool × Bool

variable {J : Type}

def left (i : Color m) (s : Bool) (k : Cell m) : Site (Color m) J :=
  .inl (lo i k.1,k.2.1,k.2.2 ^^ s)

def right (i : Color m) (t : Bool) (k : Cell m) : Site (Color m) J :=
  .inl (hi i k.1,k.2.2,k.2.1 ^^ t)

def aux (J : Type) (i : Color m) (s t : Bool) :
    Pair ⊕ Exchange.Floor (Cell m) J → Site (Color m) J
  | .inl b => .inl (i,b)
  | .inr (.inl (k,b)) => if b then right i t k else left i s k
  | .inr (.inr (j,b)) => .inr (j,(s ^^ t) ^^ b)

theorem onto (J : Type) (i : Color m) (s t) : Function.Surjective (aux J i s t) := by
  rintro (⟨x,a,b⟩|⟨j,b⟩)
  · rcases point i x with rfl|⟨e,rfl|rfl⟩
    · exact ⟨.inl (a,b),rfl⟩
    · exact ⟨.inr (.inl ((e,a,b ^^ s),false)),by simp [aux,left]⟩
    exact ⟨.inr (.inl ((e,b ^^ t,a),true)),by simp [aux,right]⟩
  exact ⟨.inr (.inr (j,(s ^^ t) ^^ b)),by cases s <;> cases t <;> cases b <;> rfl⟩

def wrap (J : Type) [Fintype J] (i : Color m) (s t) :=
  Equiv.ofBijective (aux J i s t) ((Fintype.bijective_iff_surjective_and_card _).mpr
    ⟨onto _ _ _ _,by simp [Cell,Exchange.Floor,Site,Color,ZMod.card,Pair];omega⟩)

end Houses

end SparseWH
