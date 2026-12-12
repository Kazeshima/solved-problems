import MirrorSchur.Coefficients

/-! Identification with the elementary symmetric polynomial on the Hermitian spectrum. -/

open Matrix Finset Polynomial
open scoped Matrix ComplexOrder

namespace MirrorSchur
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
def rotate (V : unitaryGroup ι ℂ) (M : Mat ι) : Mat ι :=
  star (V : Mat ι) * M * (V : Mat ι)

theorem det_rotate (V : unitaryGroup ι ℂ) (M : Mat ι) : (rotate V M).det = M.det := by
  rw [rotate, det_mul_right_comm, unitary.coe_star_mul_self, one_mul]

theorem series_rotate (V : unitaryGroup ι ℂ) (M : Mat ι) : series (rotate V M) = series M := by
  let f : Mat ι →+* Matrix ι ι ℂ[X] := C.mapMatrix
  let U := (V : Mat ι)
  have h : f (star U) * f U = 1 := by rw [← map_mul, unitary.coe_star_mul_self, map_one]
  have p : (X : ℂ[X]) • f (rotate V M) + 1 =
      f (star U) * ((X : ℂ[X]) • f M + 1) * f U := by
    change (X : ℂ[X]) • f (star U * M * U) + 1 = _
    rw [map_mul, map_mul, mul_add, mul_one, add_mul, h, mul_smul_comm, smul_mul_assoc]
  unfold series
  rw [p, det_mul_right_comm, h, one_mul]

theorem e_rotate (V : unitaryGroup ι ℂ) (M : Mat ι) (k : ℕ) :
    e (rotate V M) k = e M k := by rw [e, e, series_rotate]

theorem coeff_diagonal (a : ι → ℂ) (k : ℕ) :
    (series (diagonal a)).coeff k = ∑ s ∈ powersetCard k (univ : Finset ι), ∏ i ∈ s, a i := by
  rw [coeff_eq]
  refine sum_congr rfl fun s _ => ?_
  rw [minor, submatrix_diagonal _ _ Subtype.val_injective, det_diagonal]
  exact (prod_subtype (p := fun i => i ∈ s) s (fun _ => Iff.rfl) a).symm

def esymm (a : ι → ℝ) (k : ℕ) : ℝ :=
  ∑ s ∈ powersetCard k (univ : Finset ι), ∏ i ∈ s, a i

theorem coeff_spectrum {M : Mat ι} (h : M.IsHermitian) (k : ℕ) :
    (series M).coeff k = (esymm h.eigenvalues k : ℂ) := by
  rw [← series_rotate h.eigenvectorUnitary, rotate, h.star_mul_self_mul_eq_diagonal,
    coeff_diagonal, esymm, Complex.ofReal_sum]
  exact sum_congr rfl fun s _ => (Complex.ofReal_prod s h.eigenvalues).symm

theorem spectrum {M : Mat ι} (h : M.IsHermitian) (k : ℕ) :
    e M k = esymm h.eigenvalues k := by rw [e, coeff_spectrum h, Complex.ofReal_re]

end
end MirrorSchur
