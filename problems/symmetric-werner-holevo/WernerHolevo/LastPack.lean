import WernerHolevo.LoopPack
import WernerHolevo.Extra

noncomputable section
namespace WernerHolevo
open scoped ComplexConjugate BigOperators
open Finset

namespace Loops

open Square

abbrev Three := Unit ⊕ Unit ⊕ Unit

def packEquiv (J : Type) :
    Triangle.X ⊕ (Three ⊕ J) × X ≃
      (Triangle.X ⊕ X ⊕ X ⊕ X) ⊕ J × X where
  toFun
    | .inl a => .inl (.inl a)
    | .inr (.inl (.inl ()),x) => .inl (.inr (.inl x))
    | .inr (.inl (.inr (.inl ())),x) => .inl (.inr (.inr (.inl x)))
    | .inr (.inl (.inr (.inr ())),x) => .inl (.inr (.inr (.inr x)))
    | .inr (.inr j,x) => .inr (j,x)
  invFun
    | .inl (.inl a) => .inl a
    | .inl (.inr (.inl x)) => .inr (.inl (.inl ()),x)
    | .inl (.inr (.inr (.inl x))) => .inr (.inl (.inr (.inl ())),x)
    | .inl (.inr (.inr (.inr x))) => .inr (.inl (.inr (.inr ())),x)
    | .inr (j,x) => .inr (.inr j,x)
  left_inv := by
    rintro (a|⟨((u|u|u)|j),x⟩) <;> rfl
  right_inv := by
    rintro ((a|x|x|x)|⟨j,x⟩) <;> rfl

theorem last_pack (I : Type) [Fintype I] (hi : 3 ≤ Fintype.card I) :
    Feasible (disjoint triEdge (copies I Adj)) := by
  let J := Fin (Fintype.card I - 3)
  have hc : Fintype.card I = Fintype.card (Three ⊕ J) := by
    simp [J,Three]
    omega
  let e := Fintype.equivOfCardEq hc
  apply (pack.join (single.many J)).along
    ((Equiv.sumCongr (Equiv.refl _) (e.prodCongr (Equiv.refl _))).trans (packEquiv J))
  rintro (a|⟨i,x⟩) (b|⟨j,y⟩) h
  · exact h
  · exact False.elim h
  · exact False.elim h
  change i = j ∧ Adj x y at h
  rcases h with ⟨rfl,h⟩
  simp only [Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inr,
    Equiv.prodCongr_apply,Equiv.refl_apply,Prod.map]
  rcases e i with ((u|u|u)|t)
  · exact h
  · exact h
  · exact h
  exact And.intro rfl h

end Loops

end WernerHolevo
