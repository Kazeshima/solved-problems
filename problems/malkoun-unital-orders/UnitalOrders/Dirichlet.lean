import UnitalOrders.Weights
import SingularTrace.Target

/-! # Real diagonal test matrices and a weighted Dirichlet form -/

open Finset Matrix TraceSchur TraceSchur.Quintic SingularTrace
open scoped Matrix ComplexOrder

namespace UnitalOrders
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
def diagR (x : ι → ℝ) : Mat ι := diagonal (fun i => (x i : ℂ))

omit [Fintype ι] in
theorem diagR_herm (x : ι → ℝ) : (diagR x).IsHermitian := by
  simp [IsHermitian,diagR]

theorem diagR_mul (x y : ι → ℝ) : diagR x * diagR y = diagR (fun i => x i * y i) := by
  simp [diagR,diagonal_mul_diagonal]

theorem tr_diagR (x : ι → ℝ) (M : Mat ι) :
    tr (diagR x * M) = ∑ i, x i * (M i i).re := by
  simp [tr,trace,diagR,Complex.re_sum,diagonal_mul]

omit [Fintype ι] [DecidableEq ι] in
theorem sym_swap {A : Mat ι} (h : A.IsHermitian) (i j : ι) :
    Complex.normSq (A i j) = Complex.normSq (A j i) := by
  rw [← h.apply i j,Complex.star_def,Complex.normSq_conj]

omit [Fintype ι] [DecidableEq ι] in
theorem prod_sq {A : Mat ι} (h : A.IsHermitian) (i j : ι) :
    A i j * A j i = ↑(Complex.normSq (A i j)) := by
  rw [← h.apply j i,Complex.star_def,Complex.mul_conj]

theorem tr_cross {A : Mat ι} (h : A.IsHermitian) (x y : ι → ℝ) :
    tr (diagR y * (A * diagR x * A)) = ∑ i, ∑ j, y i * x j * Complex.normSq (A i j) := by
  rw [tr_diagR]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply,Complex.re_sum,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [diagR,Matrix.mul_diagonal,mul_right_comm,prod_sq h]
  simp [mul_comm,mul_left_comm,mul_assoc]

theorem tr_direct {A : Mat ι} (h : A.IsHermitian) (x y : ι → ℝ) :
    tr (diagR y * (A ^ 2 * diagR x)) = ∑ i, ∑ j, y i * x i * Complex.normSq (A i j) := by
  rw [← mul_assoc,tr_rot _ (diagR x),← mul_assoc,diagR_mul,tr_diagR]
  simp only [sq,Matrix.mul_apply,prod_sq h,Complex.re_sum,Complex.ofReal_re,mul_sum,mul_comm]

omit [DecidableEq ι] in
theorem reverse_sum (f : ι → ι → ℝ) :
    2 * ∑ i, ∑ j, f i j = ∑ i, ∑ j, (f i j + f j i) := by
  simp only [sum_add_distrib,two_mul]
  congr 1
  rw [sum_comm]

theorem tr_compare {A : Mat ι} (h : A.IsHermitian) {x y : ι → ℝ} (hxy : Opposite x y) :
    tr (diagR y * (A ^ 2 * diagR x)) ≤ tr (diagR y * (A * diagR x * A)) := by
  rw [tr_cross h,tr_direct h]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2 by norm_num)
  rw [reverse_sum,reverse_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [sym_swap h j i]
  linarith only [mul_nonpos_of_nonpos_of_nonneg (hxy i j) (Complex.normSq_nonneg (A i j))]

end
end UnitalOrders
