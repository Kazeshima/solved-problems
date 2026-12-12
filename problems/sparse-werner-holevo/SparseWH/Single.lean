import SparseWH.LightJoin

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

variable {V W : Type} [Fintype V] [Fintype W]

def Single (E : V → V → Prop) : Prop :=
  ∃ P : Light V, ∀ a b, E a b → P.M a b ≠ 0

namespace Single

variable {E : V → V → Prop} {F : W → W → Prop}

protected theorem along (g : Single E) (e : W ≃ V)
    (h : ∀ a b, F a b → E (e a) (e b)) : Single F := by
  obtain ⟨P,hP⟩ := g
  exact ⟨P.pull e, fun a b hab => hP _ _ (h a b hab)⟩

protected theorem join (g : Single E) (j : Single F) : Single (disjoint E F) := by
  obtain ⟨P,hP⟩ := g
  obtain ⟨Q,hQ⟩ := j
  refine ⟨P.join Q,?_⟩
  rintro (a|a) (b|b) h
  · exact hP a b h
  · exact False.elim h
  · exact False.elim h
  · exact hQ a b h

protected theorem many (g : Single E) (I : Type) [Fintype I] :
    Single (copies I E) := by
  refine Fintype.induction_empty_option (P := fun A f =>
    @Single (A × V) (@instFintypeProd A V f _) (copies A E)) ?_ ?_ ?_ I
  · intro A B _ e ih
    letI := Fintype.ofEquiv B e.symm
    apply ih.along (e.symm.prodCongr (Equiv.refl V))
    rintro ⟨i,a⟩ ⟨j,b⟩ ⟨h,h'⟩
    exact ⟨congrArg e.symm h,h'⟩
  · exact ⟨Light.empty, fun a => isEmptyElim a⟩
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

theorem singles (V : Type) [Fintype V] : Single (@Eq V) := by
  have g : Single (fun _ _ : PUnit.{1} => True) := by
    refine ⟨⟨fun _ _ => 1, fun _ _ => 0, fun _ _ => rfl, fun _ _ => rfl,
      ?_,?_,?_,?_,?_⟩,fun _ _ _ => one_ne_zero⟩
    · simp
    · simp
    · norm_num
    · simp [Same]
    simp [Sparse,width]
  apply (g.many V).along (Equiv.prodPUnit V).symm
  exact fun _ _ h => ⟨h,True.intro⟩

end Single

end SparseWH
