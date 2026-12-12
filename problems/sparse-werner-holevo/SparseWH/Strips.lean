import SparseWH.Loom
import SparseWH.Partner

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

namespace Triad

namespace Strip

variable {V Y : Type} {p : Y → Y}
variable [Fintype Y] (hp : Function.Involutive p) (h : ∀ x, p x ≠ x)
include hp h

open Partner

def matching : Strip (Y × Bool) where
  Cell := Source p
  order := ((Partner.order hp h).prodCongr (Equiv.refl Bool)).trans
    (Equiv.prodAssoc (Source p) Bool Bool)

theorem matching_see (x y : Y) (u v : Bool) (he : p x = y) :
    (matching hp h).see (x,u) (y,v) := by
  subst y
  change (Partner.label hp h x).1 = (Partner.label hp h (p x)).1 ∧
    (Partner.label hp h x).2 ≠ (Partner.label hp h (p x)).2
  simp [Partner.label,same_lower hp h,flip hp h]

omit hp h

variable (S : Strip V)

def many (I : Type) [Fintype I] : Strip (I × V) where
  Cell := I × S.Cell
  order := ((Equiv.refl I).prodCongr S.order).trans
    (Equiv.prodAssoc I S.Cell Loops.Square.X).symm

theorem many_see {I : Type} [Fintype I] (i : I) (x y : V) (he : S.see x y) :
    (S.many I).see (i,x) (i,y) :=
  ⟨Prod.ext rfl he.1,he.2⟩

end Strip

namespace Grid

variable {V W : Type} (G : Grid V) (S : Strip W)

def add : Grid (V ⊕ W) where
  Cell := G.Cell ⊕ S.Cell
  order := ((G.order.sumCongr S.order).trans
    (Equiv.sumAssoc X (G.Cell × Loops.Square.X) (S.Cell × Loops.Square.X))).trans
      (Equiv.sumCongr (Equiv.refl X)
        (Equiv.sumProdDistrib G.Cell S.Cell Loops.Square.X).symm)

theorem hole_left (x : V) : (G.add S).hole (.inl x) = G.hole x := by
  simp only [hole,add,Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inl]
  cases G.order x <;> rfl

theorem hole_right (x : W) : (G.add S).hole (.inr x) = none := rfl

theorem see_left (t) (x y : V) (he : G.see t x y) :
    (G.add S).see t (.inl x) (.inl y) := by
  simp only [see,add,Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inl] at he ⊢
  generalize G.order x = a at he ⊢
  generalize G.order y = b at he ⊢
  cases a <;> cases b
  · exact he
  · exact False.elim he
  · exact False.elim he
  exact ⟨congrArg Sum.inl he.1,he.2⟩

theorem see_right (t) (x y : W) (he : S.see x y) :
    (G.add S).see t (.inr x) (.inr y) :=
  ⟨congrArg Sum.inr he.1,he.2⟩

end Grid

end Triad

end SparseWH
