import SparseWH.GridRows

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

namespace Triad

structure Strip (V : Type) where
  Cell : Type
  [finite : Fintype Cell]
  order : V ≃ Cell × Loops.Square.X

attribute [instance] Strip.finite

variable {V A B : Type}

def Strip.see (S : Strip V) (x y) :=
  copies S.Cell Blocks.cross (S.order x) (S.order y)

def Strip.cap (S : Strip V) : Grid (X ⊕ V) where
  Cell := S.Cell
  order := Equiv.sumCongr (Equiv.refl X) S.order

/-- Two layers per triangle, one layer per set of three singleton holes.
    A distinguished triangle is handled separately, on the last two layers. -/
structure Loom (V A B : Type) where
  dual : A → Bool → Grid (X ⊕ V)
  plain : B → Grid (X ⊕ V)
  last : Bool → Strip V
  agree : ∀ i, twins (dual i)
  cover : ∀ x y, (∃ i t, (dual i t).see true x y) ∨ (∃ i, (plain i).see false x y) ∨
    ∃ t, (last t).cap.see true x y

namespace Loom

variable (D : Loom V A B)

def row : Option A → Bool → Grid (X ⊕ V)
  | some i => D.dual i
  | none => fun t => (D.last t).cap

theorem aligned (i) : twins (D.row i) := by
  cases i
  · rintro (a|a) <;> rfl
  exact D.agree _

def sees : Option A ⊕ B → X ⊕ V → X ⊕ V → Prop
  | .inl i => fun x y => ∃ t, (D.row i t).see true x y
  | .inr i => (D.plain i).see false

def cost : Option A ⊕ B → ℕ := Sum.elim (fun _ => 2) (fun _ => 1)

variable [Fintype V] [Fintype A] [Fintype B] {m : ℕ}

include D

theorem witness (hn : Fintype.card V = 12*m)
    (hc : 2*Fintype.card A + Fintype.card B = 6*m) :
    Witness (X ⊕ V) 2 := by
  have he : Fintype.card (X ⊕ V) = 12*m+3 := by simp [X,hn];omega
  apply all_rows (k := cost) (E := D.sees)
  · rintro (i|i)
    · exact double_row he (D.aligned i)
    exact single_row _ (by rw [he];omega)
  · intro x y
    rcases D.cover x y with ⟨i,t,h⟩|⟨i,h⟩|⟨t,h⟩
    · exact ⟨.inl (some i),t,h⟩
    · exact ⟨.inr i,h⟩
    exact ⟨.inl none,t,h⟩
  simp [Fintype.sum_sum_type,cost,he]
  omega

theorem solve (hn : Fintype.card V = 12*m)
    (hc : 2*Fintype.card A + Fintype.card B = 6*m) :
    Achieves (12*m+3) 2 := by
  apply Witness.achieves (by omega)
  apply (D.witness hn hc).congr
  exact Fintype.equivOfCardEq (by simp [X,hn];omega)

end Loom

end Triad

end SparseWH
