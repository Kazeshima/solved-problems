import SparseWH.DuplexBatch
import SparseWH.Square

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

namespace Triad

/-- A layer consists of three special vertices and a list of four-cycles.
    The cells can be indexed by any finite type. -/
structure Grid (V : Type) where
  Cell : Type
  [finite : Fintype Cell]
  order : V ≃ X ⊕ Cell × Loops.Square.X

attribute [instance] Grid.finite

abbrev Color (A : Type) := X ⊕ A × Loops.Square.X

def edge (A : Type) (t : Bool) : Color A → Color A → Prop :=
  disjoint (fun a b : X => t=true ∨ a=b) (copies A Blocks.cross)

def label {A : Type} : Color A → Option X := Sum.elim some (fun _ => none)

namespace Grid

variable {V W : Type} (G : Grid V)

def see (t : Bool) (x y : V) := edge _ t (G.order x) (G.order y)
def hole (x : V) := label (G.order x)

def pull (e : W ≃ V) : Grid W where
  Cell := G.Cell
  order := e.trans G.order

def relabel {A : Type} (e : G.Cell ≃ A) : V ≃ Color A :=
  G.order.trans (Equiv.sumCongr (Equiv.refl X) (e.prodCongr (Equiv.refl _)))

def order3 {m : ℕ} (e : G.Cell ≃ X × Fin m) : V ≃ Site (Fin m × Loops.Square.X) :=
  (G.relabel e).trans (Equiv.sumCongr (Equiv.refl _)
    (Equiv.prodAssoc X (Fin m) Loops.Square.X))

theorem label3 {m : ℕ} (e : G.Cell ≃ X × Fin m) (x) : tag (G.order3 e x) = G.hole x := by
  simp only [order3,relabel,hole,Equiv.trans_apply]
  cases G.order x <;> rfl

theorem see3 {m : ℕ} (e : G.Cell ≃ X × Fin m) (x y)
    (P : Light (Fin m × Loops.Square.X))
    (hP : ∀ a b, copies (Fin m) Blocks.cross a b → P.M a b ≠ 0)
    (h : G.see true x y) :
    marked (G.hole x) (G.hole y) ∨ Tone.hit P (G.order3 e x) (G.order3 e y) := by
  simp only [see,hole,order3,relabel,Equiv.trans_apply] at h ⊢
  generalize G.order x = xx at h ⊢
  generalize G.order y = yy at h ⊢
  cases xx <;> cases yy
  · exact Or.inl ⟨rfl,rfl⟩
  · exact False.elim h
  · exact False.elim h
  rename_i a b
  obtain ⟨w,a⟩ := a
  obtain ⟨v,b⟩ := b
  change w=v ∧ Blocks.cross a b at h
  obtain ⟨rfl,h⟩ := h
  exact Or.inr ⟨rfl,hP _ _ ⟨rfl,h⟩⟩

theorem single [Fintype V] : Single (G.see false) := by
  apply (Blocks.class_single X G.Cell).along G.order
  intro x y h
  unfold see at h
  generalize G.order x = xx at h ⊢
  generalize G.order y = yy at h ⊢
  cases xx <;> cases yy
  · exact h.resolve_left (by decide)
  · exact False.elim h
  · exact False.elim h
  exact h

theorem size [Fintype V] {m : ℕ} (hn : Fintype.card V = 12*m+3) :
    Fintype.card G.Cell = Fintype.card (X × Fin m) := by
  have he := Fintype.card_congr G.order
  simp [X,Loops.Square.X] at he ⊢
  omega

end Grid

end Triad

end SparseWH
