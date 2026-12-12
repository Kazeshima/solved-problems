import MirrorSchur.Approach
import Mathlib.Data.Matrix.Notation

/-! A two-dimensional example attaining the opposite sign asymptotically. -/

open Matrix Finset
open scoped Matrix ComplexOrder

namespace MirrorSchur
noncomputable section
namespace Two
def a : Mat (Fin 2) := !![1, 0; 0, 0]
def b (t : ℂ) : Mat (Fin 2) := !![t, t; t, t]

theorem psd_a : a.PosSemidef := by
  have e : a = aᴴ * a := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a, Matrix.mul_apply, Fin.sum_univ_two]
  exact posSemidef_iff_eq_transpose_mul_self.mpr ⟨_, e⟩

theorem psd_b {t : ℝ} (ht : 0 ≤ t) : (b t).PosSemidef := by
  let v : Matrix Unit (Fin 2) ℂ := Matrix.of fun _ _ => 1
  have e : b t = (t:ℂ) • (vᴴ * v) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [v, b, Matrix.mul_apply]
  rw [e]
  exact scale_psd (posSemidef_conjTranspose_mul_self _) ht

theorem l_det (t : ℂ) : (L a (b t) 0).det = t^2 * (24+772*t+96*t^2) := by
  simp only [L, S, U, pow_succ _ 2, sq, add_zero, zero_mul,
    det_fin_two, smul_apply, smul_eq_mul, add_apply, Matrix.mul_apply, Fin.sum_univ_two]
  simp [a, b]
  ring

theorem r_det (t : ℂ) : (R a (b t) 0).det = t^2 * (-25+300*t-100*t^2) := by
  simp only [R, S, T, sq, add_zero, zero_mul, det_fin_two, smul_apply, smul_eq_mul,
    add_apply, Matrix.mul_apply, Fin.sum_univ_two]
  simp [a, b]
  ring

theorem l_re (t : ℝ) : (L a (b t) 0).det.re = t^2 * (24+772*t+96*t^2) := by
  rw [l_det, ← Complex.ofReal_re (t^2 * (24+772*t+96*t^2))]
  push_cast
  rfl

theorem r_re (t : ℝ) : (R a (b t) 0).det.re = t^2 * (-25+300*t-100*t^2) := by
  rw [r_det, ← Complex.ofReal_re (t^2 * (-25+300*t-100*t^2))]
  push_cast
  rfl

end Two

end
end MirrorSchur
