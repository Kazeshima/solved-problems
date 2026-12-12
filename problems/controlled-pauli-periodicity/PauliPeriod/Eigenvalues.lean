import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Abel

/-! Spectral lemmas for dyadically periodic complex matrices.
Everything follows from determinants and repeated difference of squares. -/

namespace PauliPeriod

noncomputable section

open Matrix

variable {V : Type} [Fintype V] [DecidableEq V]
variable {A : Matrix V V ℂ} {z : ℂ}

def Eigen (A : Matrix V V ℂ) (z : ℂ) := (z • (1 : Matrix V V ℂ) - A).det = 0

theorem eigen_roots : Eigen A z ↔ z ∈ A.charpoly.roots := by
  rw [Polynomial.mem_roots A.charpoly_monic.ne_zero,Polynomial.IsRoot.def,
    Matrix.charpoly,Matrix.eval_det,Matrix.matPolyEquiv_charmatrix,Polynomial.eval_sub,
    Polynomial.eval_X,Polynomial.eval_C, Matrix.scalar_apply]
  unfold Eigen
  rw [Matrix.smul_one_eq_diagonal]

theorem eigen_unit : ¬ Eigen A z ↔ IsUnit (z • (1 : Matrix V V ℂ) - A) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  rfl

theorem eigen_neg : ¬ Eigen A (-z) ↔ IsUnit (z • (1 : Matrix V V ℂ) + A) := by
  rw [eigen_unit,neg_smul,neg_sub_left,IsUnit.neg_iff,add_comm]

theorem square_split (A : Matrix V V ℂ) (z : ℂ) :
    (z • (1 : Matrix V V ℂ) - A) * (z • (1 : Matrix V V ℂ) + A) = z^2 • 1 - A^2 := by
  simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
    smul_add, smul_sub, smul_smul, sq]
  abel

theorem Eigen.square (e : Eigen A z) : Eigen (A^2) (z^2) := by
  unfold Eigen
  rw [← square_split,det_mul,e,zero_mul]

theorem Eigen.dyadic (e : Eigen A z) (r : ℕ) : Eigen (A^(2^r)) (z^(2^r)) := by
  induction r with
  | zero => simpa
  | succ r ih => rw [pow_succ,pow_mul,pow_mul]; exact ih.square

theorem Eigen.scalar {a : ℂ} (e : Eigen (a • (1 : Matrix V V ℂ)) z) : z = a := by
  unfold Eigen at e
  rw [← sub_smul,det_smul,det_one,mul_one] at e
  by_contra v
  exact pow_ne_zero _ (sub_ne_zero.mpr v) e

theorem Eigen.lift_sq (e : Eigen (A^2) z) : ∃ w, Eigen A w ∧ w^2 = z := by
  obtain ⟨w,rfl⟩ := IsAlgClosed.exists_pow_nat_eq z (show 0 < 2 by decide)
  by_cases h : Eigen A w
  · exact ⟨w,h,rfl⟩
  by_cases h' : Eigen A (-w)
  · exact ⟨-w,h',neg_sq w⟩
  apply False.elim
  apply (eigen_unit.mpr _ e)
  rw [← square_split]
  exact (eigen_unit.mp h).mul (eigen_neg.mp h')

theorem Eigen.lift_dyadic {r : ℕ} (e : Eigen (A^(2^r)) z) :
    ∃ w, Eigen A w ∧ w^(2^r) = z := by
  induction r generalizing z with
  | zero => simpa using (show ∃ w, Eigen A w ∧ w = z from
      ⟨z,by simpa using e,rfl⟩)
  | succ r ih =>
    rw [pow_succ,pow_mul] at e
    obtain ⟨v,h,rfl⟩ := e.lift_sq
    obtain ⟨w,t,rfl⟩ := ih h
    exact ⟨w,t,by rw [pow_succ,pow_mul]⟩

theorem scalar_square {a : ℂ} (na : a ≠ 0) (e : A^2 = a • 1)
    (h : ∀ x y, Eigen A x → Eigen A y → x = y) : ∃ b : ℂ, b ≠ 0 ∧ A = b • 1 := by
  obtain ⟨z,rfl⟩ := IsAlgClosed.exists_pow_nat_eq a (show 0 < 2 by decide)
  have nz : z ≠ 0 := fun h => na (by rw [h,zero_pow (by decide : 2 ≠ 0)])
  have g := square_split A z
  rw [e,sub_self] at g
  by_cases v : Eigen A z
  · by_cases w : Eigen A (-z)
    · have l := h _ _ v w
      have t : 2*z = 0 := by rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp l
      exact False.elim (nz ((mul_eq_zero.mp t).resolve_left two_ne_zero))
    · have t := (eigen_neg.mp w).mul_right_cancel (g.trans (zero_mul _).symm)
      exact ⟨z,nz,(sub_eq_zero.mp t).symm⟩
  · have t := (eigen_unit.mp v).mul_left_cancel (g.trans (mul_zero _).symm)
    exact ⟨-z,neg_ne_zero.mpr nz,by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right t⟩

theorem unique_scalar {r : ℕ} {a : ℂ} (ha : a ≠ 0) (e : A^(2^r) = a • 1)
    (h : ∀ x y, Eigen A x → Eigen A y → x = y) : ∃ b : ℂ, b ≠ 0 ∧ A = b • 1 := by
  induction r generalizing A with
  | zero => exact ⟨a,ha,by simpa using e⟩
  | succ r ih =>
    rw [pow_succ',pow_mul] at e
    have q (x y : ℂ) (hx : Eigen (A^2) x) (hy : Eigen (A^2) y) : x = y := by
      obtain ⟨v,hv,rfl⟩ := hx.lift_sq
      obtain ⟨w,hw,rfl⟩ := hy.lift_sq
      rw [h v w hv hw]
    obtain ⟨b,hb,t⟩ := ih e q
    exact scalar_square hb t h

theorem collapse {r s : ℕ} {a : ℂ} (ha : a ≠ 0) (e : A^(2^r) = a • 1)
    (h : ∀ x y, Eigen A x → Eigen A y → x^(2^s) = y^(2^s)) :
    ∃ b : ℂ, b ≠ 0 ∧ A^(2^s) = b • 1 := by
  have E : (A^(2^s))^(2^r) = a^(2^s) • 1 := by
    rw [pow_right_comm,e,smul_pow,one_pow]
  apply unique_scalar (pow_ne_zero _ ha) E
  intro x y hx hy
  obtain ⟨v,hv,rfl⟩ := hx.lift_dyadic
  obtain ⟨w,hw,rfl⟩ := hy.lift_dyadic
  exact h v w hv hw

end
end PauliPeriod
