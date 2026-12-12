import SparseWH.Axes

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

namespace Axis

open Ports

variable {X : Type} [Fintype X]

def weave (D : X → Bool) (t : Bool) (A : Mat X) (a b : X × Bool) :=
  A a.1 b.1 * u (D a.1) t a.2 * v (D b.1) t b.2 +
  A b.1 a.1 * v (D a.1) t a.2 * u (D b.1) t b.2

omit [Fintype X] in
theorem weave_symm (D : X → Bool) (t) (A : Mat X) (a b : X × Bool) :
    weave D t A a b = weave D t A b a := by
  unfold weave
  ring

omit [Fintype X] in
theorem slots (D : X → Bool) (t) (A : Mat X) (a c : X × Bool) (j : X) :
    (∑ y, weave D t A a (j,y) * conj (weave D t A c (j,y))) =
      A a.1 j * conj (A c.1 j) * (u (D a.1) t a.2 * conj (u (D c.1) t c.2)) +
      A j a.1 * conj (A j c.1) * (v (D a.1) t a.2 * conj (v (D c.1) t c.2)) := by
  simp only [weave]
  rw [dot]
  simp only [map_mul]
  ring

theorem weave_good [DecidableEq X] (D : X → Bool) (t) (p : X ≃ X)
    (w : X → ℂ) (hw : ∀ i, UnitPhase (w i)) : Good (weave D t (wire p w)) where
  symm := weave_symm _ _ _
  gram := by
    rintro ⟨i,x⟩ ⟨k,y⟩
    rw [Fintype.sum_prod_type]
    simp_rw [slots]
    rw [sum_add_distrib, ← sum_mul, ← sum_mul, row p w hw, col p w hw]
    by_cases h : i=k
    · subst k
      simp only [pick_yes,one_mul,Prod.mk.injEq,true_and]
      exact orth _ _ _ _
    simp [h]

end Axis

end SparseWH
