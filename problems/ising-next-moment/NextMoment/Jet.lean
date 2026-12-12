import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

/-! Mixed derivatives at zero, evaluated on a labelled set of slots. -/

namespace NextMoment
noncomputable section
open Finset MvPolynomial
set_option linter.unusedSectionVars false
variable {V A : Type*} [DecidableEq V] [Fintype V] [DecidableEq A] (l : A → V)

def index (T : Finset A) : V →₀ ℕ := ∑ t ∈ T, Finsupp.single (l t) 1

def multi (m : V →₀ ℕ) : ℝ := ∏ v, (m v).factorial

def jet (P : MvPolynomial V ℝ) (T : Finset A) :=
  multi (index l T) * coeff (index l T) P

theorem multi_add (m : V →₀ ℕ) (v : V) :
    multi (m + Finsupp.single v 1) = multi m * (m v + 1 : ℝ) := by
  let f (w : V) := ((m w).factorial : ℝ)
  let g (w : V) := (((m + Finsupp.single v 1 : V →₀ ℕ) w).factorial : ℝ)
  have he : (∏ w ∈ univ.erase v, g w) = ∏ w ∈ univ.erase v, f w := by
    apply prod_congr rfl
    intro w hw
    simp [f,g,Finsupp.single_apply,(mem_erase.mp hw).1.symm]
  change (∏ w, g w) = (∏ w, f w) * _
  rw [← prod_erase_mul univ g (mem_univ v),← prod_erase_mul univ f (mem_univ v),he]
  simp [g,f,Nat.factorial_succ]
  ring

theorem pderiv_coeff (P : MvPolynomial V ℝ) (v : V) (m : V →₀ ℕ) :
    coeff m (pderiv v P) = (m v + 1 : ℝ) * coeff (m + Finsupp.single v 1) P := by
  induction P using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add,coeff_add,hp,hq,coeff_add,mul_add]
  | monomial n b =>
    rw [pderiv_monomial,coeff_monomial,coeff_monomial]
    by_cases h : n = m + Finsupp.single v 1
    · subst n
      simp [mul_comm]
    rw [if_neg h,mul_zero]
    split
    next he =>
      by_cases hz : n v = 0
      · simp [hz]
      · exact False.elim (h (by rw [← he,Finsupp.sub_add_single_one_cancel hz]))
    · rfl

theorem jet_insert (P : MvPolynomial V ℝ) {i : A} {T : Finset A} (hi : i ∉ T) :
    jet l P (insert i T) = jet l (pderiv (l i) P) T := by
  have he : index l (insert i T) = index l T + Finsupp.single (l i) 1 := by
    rw [index,sum_insert hi,add_comm]
    rfl
  rw [jet,he,multi_add,jet,pderiv_coeff,mul_assoc]

@[simp] theorem jet_empty (P : MvPolynomial V ℝ) :
    jet l P ∅ = constantCoeff P := by
  simp [jet,multi,index,constantCoeff]

theorem jet_add (P Q : MvPolynomial V ℝ) (T : Finset A) :
    jet l (P+Q) T = jet l P T + jet l Q T := by
  rw [jet,coeff_add,mul_add]
  rfl

theorem jet_sub (P Q : MvPolynomial V ℝ) (T : Finset A) :
    jet l (P-Q) T = jet l P T - jet l Q T := by
  rw [jet,coeff_sub,mul_sub]
  rfl

theorem jet_C_mul (b : ℝ) (P : MvPolynomial V ℝ) (T : Finset A) :
    jet l (C b * P) T = b * jet l P T := by
  rw [jet,coeff_C_mul,jet,mul_left_comm]

theorem jet_sum {B : Type*} (K : Finset B) (F : B → MvPolynomial V ℝ) (T : Finset A) :
    jet l (∑ x ∈ K, F x) T = ∑ x ∈ K, jet l (F x) T := by
  simp only [jet,coeff_sum,mul_sum]

end
end NextMoment
