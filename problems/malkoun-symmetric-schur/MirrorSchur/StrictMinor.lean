import MirrorSchur.Sandwich

/-! A strict determinant comparison on a positive diagonal block. -/

open Matrix Finset Polynomial
open scoped Matrix ComplexOrder

namespace MirrorSchur
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem strict_det {d : ι → ℝ} (hd : ∀ i, 0 < d i) {Q : Mat ι} (h : Q.PosSemidef)
    (j : ι) (hj : 0 < (Q j j).re) :
    |(diagonal (fun i => (d i:ℂ)) - Q).det.re| <
      (diagonal (fun i => (d i:ℂ)) + Q).det.re := by
  let f (s : Finset ι) := (minor Q s).det.re * ∏ i ∈ sᶜ, d i
  have pos (s : Finset ι) : 0 < ∏ i ∈ sᶜ, d i := prod_pos fun i _ => hd i
  have nn (s : Finset ι) : 0 ≤ f s :=
    mul_nonneg (Complex.nonneg_iff.mp (det_psd (psd_minor h s))).1 (pos s).le
  have h0 : 0 < f ∅ := by
    unfold f
    rw [Matrix.det_isEmpty]
    simpa using pos ∅
  have h1 : 0 < f {j} := by
    unfold f
    rw [det_eq_elem_of_card_eq_one (by simp) (⟨j, by simp⟩ : ↥({j} : Finset ι))]
    exact mul_pos hj (pos _)
  let g (s : Finset ι) := (-1:ℝ)^s.card * f s
  have gabs (s) : |g s| = f s := by simp [g, abs_mul, abs_pow, abs_of_nonneg (nn s)]
  rw [sub_eq_add_neg, add_comm, add_comm _ Q, det_add_diagonal, det_add_diagonal,
    Complex.re_sum, Complex.re_sum]
  have ef (s : Finset ι) :
      ((minor Q s).det * ∏ i ∈ sᶜ, (d i:ℂ)).re = f s := by
    rw [← Complex.ofReal_prod, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero]
  have eg (s : Finset ι) :
      ((minor (-Q) s).det * ∏ i ∈ sᶜ, (d i:ℂ)).re = g s := by
    rw [show minor (-Q) s = -minor Q s from rfl, det_neg, Fintype.card_coe, mul_assoc,
      ← Complex.ofReal_one, ← Complex.ofReal_neg, ← Complex.ofReal_pow, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, ef]
  simp only [ef,eg]
  apply abs_lt.mpr
  constructor
  · rw [← sum_neg_distrib]
    refine sum_lt_sum (fun s _ => (abs_le.mp (gabs s).le).1) ⟨∅,mem_univ _,?_⟩
    simpa only [g, card_empty, pow_zero, one_mul] using neg_lt_self h0
  refine sum_lt_sum (fun s _ => (abs_le.mp (gabs s).le).2) ⟨{j},mem_univ _,?_⟩
  simpa only [g, card_singleton, pow_one, neg_one_mul] using neg_lt_self h1

end
end MirrorSchur
