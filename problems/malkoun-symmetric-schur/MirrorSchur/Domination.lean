import MirrorSchur.Spectrum

/-! A two-sided Loewner comparison for determinant minors, including singular matrices. -/

open Matrix Finset Polynomial
open scoped Matrix ComplexOrder

namespace MirrorSchur
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem det_real {M : Mat ι} (h : M.PosSemidef) :
    M.det = (∏ i, (h.isHermitian.eigenvalues i) : ℝ) := by
  rw [h.isHermitian.det_eq_prod_eigenvalues, Complex.ofReal_prod]
  rfl

theorem det_psd {M : Mat ι} (h : M.PosSemidef) : 0 ≤ M.det := by
  rw [det_real h, Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨prod_nonneg fun i _ => h.eigenvalues_nonneg i, rfl⟩

theorem norm_det_psd {M : Mat ι} (h : M.PosSemidef) : ‖M.det‖ = M.det.re := by
  rw [det_real h, Complex.ofReal_re, Complex.norm_of_nonneg
    (prod_nonneg fun i _ => h.eigenvalues_nonneg i)]

omit [DecidableEq ι] in
theorem psd_minor {M : Mat ι} (h : M.PosSemidef) (s : Finset ι) :
    (minor M s).PosSemidef := h.submatrix _

theorem psd_rotate {M : Mat ι} (h : M.PosSemidef) (V : unitaryGroup ι ℂ) :
    (rotate V M).PosSemidef := h.conjTranspose_mul_mul_same _

private theorem det_abs_diag {Q : Mat ι} (hq : Q.PosSemidef) {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) :
    ‖(diagonal (fun i => (d i : ℂ)) - Q).det‖ ≤ (diagonal (fun i => (d i : ℂ)) + Q).det.re := by
  rw [sub_eq_add_neg, add_comm, add_comm _ Q, det_add_diagonal, det_add_diagonal, Complex.re_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun s _ => ?_)
  have n : minor (-Q) s = -minor Q s := rfl
  rw [n, det_neg, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    norm_det_psd (psd_minor hq _), ← Complex.ofReal_prod, Complex.norm_of_nonneg
      (prod_nonneg fun i _ => hd i)]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, le_refl]

theorem det_abs_sub {P Q : Mat ι} (hp : P.PosSemidef) (hq : Q.PosSemidef) :
    ‖(P - Q).det‖ ≤ (P + Q).det.re := by
  let V := hp.isHermitian.eigenvectorUnitary
  have a : rotate V P = diagonal (fun i => (hp.isHermitian.eigenvalues i : ℂ)) :=
    hp.isHermitian.star_mul_self_mul_eq_diagonal
  have b : rotate V (P - Q) = rotate V P - rotate V Q := by
    simp only [rotate, mul_sub, sub_mul]
  have c : rotate V (P + Q) = rotate V P + rotate V Q := by
    simp only [rotate, mul_add, add_mul]
  rw [← det_rotate V (P - Q), ← det_rotate V (P + Q), b, c, a]
  exact det_abs_diag (psd_rotate hq V) hp.eigenvalues_nonneg

end
end MirrorSchur
