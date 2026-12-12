import WernerHolevo.Quadratic

noncomputable section
namespace WernerHolevo
open scoped ComplexConjugate BigOperators
open Finset

namespace Quad

variable {K : Type} [Ring K] {N : ℕ}

theorem eval_append (x : ℕ → K) (p q : Poly) :
    eval x (p++q) = eval x p + eval x q := by
  induction p with
  | nil => simp [eval]
  | cons m p ih => simp only [List.cons_append,eval,ih,add_assoc]

theorem eval_homogeneous (x : ℕ → ℝ) (s : ℝ) (p : Poly) :
    eval (fun k => x k / s) p = eval x p / s^2 := by
  induction p with
  | nil => simp [eval]
  | cons m p ih =>
    simp only [eval,ih,add_div]
    split <;> ring

theorem eval_cast (x : ℕ → ℤ) (p : Poly) :
    eval (fun k => (x k : ℝ)) p = (eval x p : ℤ) := by
  induction p with
  | nil => simp [eval]
  | cons m p ih =>
    simp only [eval,ih]
    split <;> push_cast <;> rfl

theorem lin_cast (x h : ℕ → ℤ) (p : Poly) :
    lin (fun k => (x k : ℝ)) (fun k => (h k : ℝ)) p = (lin x h p : ℤ) := by
  induction p with
  | nil => simp [lin]
  | cons m p ih =>
    simp only [lin,ih]
    split <;> push_cast <;> rfl

theorem eval_shift (x h : ℕ → ℝ) (p : Poly) :
    eval (fun k => x k + h k) p = eval x p + lin x h p + eval h p := by
  induction p with
  | nil => simp [lin,eval]
  | cons m p ih =>
    simp only [eval,lin,ih]
    split <;> ring

theorem lin_sum (x : ℕ → ℝ) (L : Fin N → ℕ → ℝ) (u : Fin N → ℝ) (p : Poly) :
    lin x (fun k => ∑ j, L j k * u j) p = ∑ j, lin x (L j) p * u j := by
  induction p with
  | nil => simp [lin]
  | cons m p ih =>
    simp only [lin,ih,add_mul,sum_add_distrib, mul_sum]
    congr 1
    split <;> simp only [← sum_add_distrib,← sum_neg_distrib,↓reduceIte] <;>
      exact sum_congr rfl fun j _ => by ring

namespace Data

def shift (D : Data) (u : Fin N → ℝ) (k : ℕ) :=
  ∑ j, (D.step j.val k : ℝ) * u j

def assign (D : Data) (u : Fin N → ℝ) (k : ℕ) :=
  (D.point k + D.shift u k) / (Q : ℝ)

def affine (D : Data) (p : Poly) (u : Fin N → ℝ) (i : Fin N) :=
  ∑ j, (defect D i.val j.val p : ℝ) * u j

def error (D : Data) (p : Poly) (u : Fin N → ℝ) :=
  ((eval D.point p : ℤ) : ℝ) + eval (D.shift u) p

def update (D : Data) (sys : Fin N → Poly) (u : Fin N → ℝ) (i : Fin N) :=
  (D.affine (sys i) u i - D.error (sys i) u) / (A : ℝ)

theorem shift_lin (D : Data) (u : Fin N → ℝ) (p : Poly) :
    lin (fun k => (D.point k : ℝ)) (D.shift u) p =
      ∑ j, ((lin D.point (D.step j.val) p : ℤ) : ℝ) * u j := by
  unfold shift
  rw [lin_sum (L := fun j k => (D.step j.val k : ℝ)) (u := u)]
  simp_rw [lin_cast]

theorem affine_eval (D : Data) (p : Poly) (u : Fin N → ℝ) (i : Fin N) :
    D.affine p u i = (A : ℝ) * u i - lin (fun k => (D.point k : ℝ)) (D.shift u) p := by
  rw [D.shift_lin, affine]
  simp only [defect,Int.cast_sub,Int.cast_ite,Int.cast_zero,sub_mul,sum_sub_distrib,
    Fin.val_inj,ite_mul,zero_mul,sum_ite_eq,mem_univ,↓reduceIte]

theorem solves {D : Data} {sys : Fin N → Poly} {u : Fin N → ℝ}
    (h : D.update sys u = u) : Solves sys (D.assign u) := by
  refine ⟨?_,?_,?_⟩
  · norm_num [assign,point,shift,step,Q]
  · norm_num [assign,point,shift,step]
  intro i
  have ha : (A : ℝ) ≠ 0 := by norm_num [A]
  have hi := congrFun h i
  rw [update,div_eq_iff ha,D.affine_eval,error] at hi
  unfold assign
  rw [eval_homogeneous,eval_shift,eval_cast]
  have he : ((eval D.point (sys i) : ℤ) : ℝ) +
      lin (fun k => (D.point k : ℝ)) (D.shift u) (sys i) + eval (D.shift u) (sys i) = 0 := by
    linarith
  rw [he,zero_div]

end Data

end Quad

end WernerHolevo
