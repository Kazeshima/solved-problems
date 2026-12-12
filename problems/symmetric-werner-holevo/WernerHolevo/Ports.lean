import WernerHolevo.Gauge

noncomputable section
namespace WernerHolevo
open scoped ComplexConjugate BigOperators
open Finset

namespace Ports

variable {X : Type} [Fintype X]

def sign : Bool → ℂ
  | false => 1
  | true => -1

theorem sign_unit (a : Bool) : UnitPhase (sign a) := by
  cases a <;> simp [UnitPhase,sign]

def wire (p : X ≃ X) (w : X → ℂ) [DecidableEq X] (i j : X) :=
  if p i = j then w i else 0

variable [DecidableEq X]

theorem row (p : X ≃ X) (w : X → ℂ) (hw : ∀ i, UnitPhase (w i)) (i k : X) :
    ∑ j, wire p w i j * conj (wire p w k j) = pick (i=k) := by
  rw [sum_eq_single (p i)]
  · by_cases h : i = k
    · subst k
      simp only [wire,↓reduceIte,pick_yes]
      exact hw i
    simp [wire,h,Ne.symm h]
  · intro j _ hj
    simp [wire,Ne.symm hj]
  simp

theorem col (p : X ≃ X) (w : X → ℂ) (hw : ∀ i, UnitPhase (w i)) (i k : X) :
    ∑ j, wire p w j i * conj (wire p w j k) = pick (i=k) := by
  rw [sum_eq_single (p.symm i)]
  · by_cases h : i = k
    · subst k
      simp only [wire,p.apply_symm_apply,↓reduceIte,pick_yes]
      exact hw _
    simp [wire,h]
  · intro j _ hj
    have hne : p j ≠ i := fun e => hj (p.eq_symm_apply.mpr e)
    simp [wire,hne]
  simp

def scatter (A : Mat X) (a b : X × Bool) :=
  (A a.1 b.1 * sign b.2 + A b.1 a.1 * sign a.2) / 2

omit [Fintype X] [DecidableEq X] in
theorem slots (A : Mat X) (a c : X × Bool) (j : X) :
    (∑ y, scatter A a (j,y) * conj (scatter A c (j,y))) =
      (A a.1 j * conj (A c.1 j) +
       A j a.1 * conj (A j c.1) * (sign a.2 * conj (sign c.2))) / 2 := by
  simp [Fintype.sum_bool, scatter, sign]
  simp only [map_ofNat]
  ring

theorem scatter_good (p : X ≃ X) (w : X → ℂ) (hw : ∀ i, UnitPhase (w i)) :
    Good (scatter (wire p w)) where
  symm a b := by simp only [scatter, add_comm]
  gram := by
    rintro ⟨i,x⟩ ⟨k,y⟩
    rw [Fintype.sum_prod_type]
    simp_rw [slots]
    simp only [div_eq_mul_inv]
    rw [← sum_mul, sum_add_distrib, ← sum_mul, row p w hw, col p w hw]
    by_cases h : i = k
    · subst k
      cases x <;> cases y <;> norm_num [sign]
    simp [h]

end Ports

end WernerHolevo
