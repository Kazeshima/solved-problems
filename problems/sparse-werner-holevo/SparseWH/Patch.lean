import SparseWH.TernaryFrame
import SparseWH.Strips
import SparseWH.DuplexData

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

namespace Triad

abbrev Patch := Six × Bool
abbrev Here (I : Type) := I × Patch
abbrev Slot := (Fin 2 × Bool) ⊕ Fin 2

def slot : Slot ≃ Six := Fintype.equivOfCardEq (by simp [Six,Slot,X])

def Loom.pull {V W A B : Type} (D : Loom V A B) (e : W ≃ V) : Loom W A B where
  dual i t := (D.dual i t).pull ((Equiv.refl X).sumCongr e)
  plain i := (D.plain i).pull ((Equiv.refl X).sumCongr e)
  last t := { Cell := (D.last t).Cell, order := e.trans (D.last t).order }
  agree i a := D.agree i _
  cover := by
    rintro (a|a) (b|b) <;>
      exact D.cover (((Equiv.refl X).sumCongr e) _) (((Equiv.refl X).sumCongr e) _)

def seed : Loom Patch (Fin 2) (Fin 2) :=
  (Certificate.sample15.loom Certificate.verified15).pull
    (Fintype.equivOfCardEq (by simp [Patch,Six,X,Certificate.F]))

variable {I : Type} (i : I)

abbrev Outside (i : I) := Frame.Rest (Prod.fst : Rooms I → I) i

def split : X ⊕ Here I ≃ (X ⊕ Patch) ⊕ Outside i × Bool where
  toFun
    | .inl a => .inl (.inl a)
    | .inr (j,s,b) =>
      if h : j=i then .inl (.inr (s,b)) else .inr (⟨(j,s),h⟩,b)
  invFun
    | .inl (.inl a) => .inl a
    | .inl (.inr x) => .inr (i,x)
    | .inr (x,b) => .inr (x.1.1,x.1.2,b)
  left_inv := by
    rintro (a|⟨j,s,b⟩)
    · rfl
    by_cases h : j=i <;> simp [h]
  right_inv := by
    rintro ((a|⟨s,b⟩)|⟨⟨⟨j,s⟩,hj⟩,b⟩)
    · rfl
    · simp
    simp [show j≠i from hj]

def embed (a : X ⊕ Patch) : X ⊕ Here I := (split i).symm (.inl a)

theorem inside (x : X ⊕ Patch) : split i (embed i x) = .inl x :=
  (split i).apply_symm_apply _

theorem external {j : I} (s : Six) (b : Bool) (hj : j≠i) :
    split i (.inr (j,s,b)) = .inr (⟨(j,s),hj⟩,b) := by
  simp [split,hj]

end Triad

end SparseWH
