import WernerHolevo.Join

noncomputable section
namespace WernerHolevo
open scoped ComplexConjugate BigOperators
open Finset

/-- Only need to cover prescribed edges. Global counting later forces equality. -/
def Feasible {V : Type} [Fintype V] (E : V → V → Prop) : Prop :=
  ∃ P : Packet V, ∀ a b, E a b → P.covers a b

variable {V W : Type} [Fintype V] [Fintype W]

def disjoint (E : V → V → Prop) (F : W → W → Prop) : V ⊕ W → V ⊕ W → Prop
  | .inl a, .inl b => E a b
  | .inr a, .inr b => F a b
  | _, _ => False

def copies (I : Type) (E : V → V → Prop) (a b : I × V) : Prop :=
  a.1 = b.1 ∧ E a.2 b.2

namespace Feasible

variable {E : V → V → Prop} {F : W → W → Prop}

protected theorem along (g : Feasible E) (e : W ≃ V)
    (h : ∀ a b, F a b → E (e a) (e b)) : Feasible F := by
  obtain ⟨P,hP⟩ := g
  exact ⟨P.pull e, fun a b hab => hP _ _ (h a b hab)⟩

protected theorem join (g : Feasible E) (j : Feasible F) : Feasible (disjoint E F) := by
  obtain ⟨P,hP⟩ := g
  obtain ⟨Q,hQ⟩ := j
  refine ⟨P.join Q, ?_⟩
  rintro (a|a) (b|b) h
  · exact hP a b h
  · exact False.elim h
  · exact False.elim h
  · exact hQ a b h

protected theorem empty [IsEmpty V] (E : V → V → Prop) : Feasible E := by
  have h : Valid (fun _ _ : V => Slot.empty) (Fintype.card V) := {
    symm := fun a => isEmptyElim a
    gram := fun _ _ _ a => isEmptyElim a
    bound := fun a => isEmptyElim a
    weight := fun a => isEmptyElim a
    orth := fun a => isEmptyElim a
  }
  exact ⟨⟨_,h⟩,fun a => isEmptyElim a⟩

protected theorem many (g : Feasible E) (I : Type) [Fintype I] :
    Feasible (copies I E) := by
  refine Fintype.induction_empty_option (P := fun A f =>
    @Feasible (A × V) (@instFintypeProd A V f _) (copies A E)) ?_ ?_ ?_ I
  · intro A B _ e ih
    letI := Fintype.ofEquiv B e.symm
    apply ih.along (e.symm.prodCongr (Equiv.refl V))
    rintro ⟨i,a⟩ ⟨j,b⟩ ⟨h,h'⟩
    exact ⟨congrArg e.symm h,h'⟩
  · exact Feasible.empty _
  · intro A _ ih
    let e : Option A × V ≃ (A × V) ⊕ V :=
      ((Equiv.optionEquivSumPUnit.{0,0} A).prodCongr (Equiv.refl V)).trans
        ((Equiv.sumProdDistrib A PUnit V).trans
          (Equiv.sumCongr (Equiv.refl _) (Equiv.punitProd V)))
    apply (ih.join g).along e
    rintro ⟨i,a⟩ ⟨j,b⟩ ⟨h,h'⟩
    change i = j at h
    subst j
    cases i with
    | none => exact h'
    | some i => exact And.intro rfl h'

end Feasible

end WernerHolevo
