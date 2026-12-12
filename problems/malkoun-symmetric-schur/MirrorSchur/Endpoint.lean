import MirrorSchur.Row
import Mathlib.Topology.Instances.Matrix

/-! Extension to the endpoint after the common zero has been canceled. -/

open Matrix Finset
open scoped Matrix ComplexOrder

namespace MirrorSchur
noncomputable section
namespace Three
def ln (t c : ℝ) : ℝ := ((replaceLast (left t c) (lf t c)).det).re
def rn (t c : ℝ) : ℝ := ((replaceLast (right t c) (rf t c)).det).re

theorem l_eq (c t : ℝ) :
    (L (A c) (B c t) (E c t)).det.re = t^7 * ln t c := by
  rw [ln, l_det, l_drop, ← mul_assoc, ← pow_succ, ← Complex.ofReal_pow, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

theorem r_eq (c t : ℝ) :
    (R (A c) (B c t) (E c t)).det.re = t^7 * rn t c := by
  rw [rn, r_det, r_drop, ← mul_assoc, ← pow_succ, ← Complex.ofReal_pow, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

theorem ln_zero (c : ℝ) : ln 0 c = 48*((c-1)^2+24) := by
  simp only [ln, det_fin_three, replaceLast, of_apply, left, smul_apply, add_apply, smul_eq_mul,
    Matrix.mul_apply, Fin.sum_univ_three]
  simp [ lf, W, Q, G, diagonal_apply, pow_two]
  ring

theorem rn_zero (c : ℝ) : rn 0 c = 500*(c-1) := by
  simp only [rn, det_fin_three, replaceLast, of_apply, right, D, smul_apply, add_apply, smul_eq_mul,
    diagonal_mul, mul_diagonal]
  simp [rf, G]
  ring

end Three

end
end MirrorSchur
