import MirrorSchur.Mixed

/-! Remove t¹⁵ from each determinant. -/

open Matrix Finset
open scoped Matrix ComplexOrder

namespace MirrorSchur
noncomputable section
namespace Four
variable (t c z : ℝ)

def left : F4 := (2 : ℂ) • (Y' t c z * (Y t c z)ᴴ +
    (6 : ℂ) • (X' t c z * (X t c z)ᴴ))

def right : F4 := (5 : ℂ) • (Y' t c z * (X t c z)ᴴ + X' t c z * (Y t c z)ᴴ)

theorem reduce (Z Z' N : Frame) (h : J t * Z' = Z * diagonal (w t)) :
    F t * J t * (Z' * Nᴴ) * (F t)ᴴ = (F t * Z) * diagonal (w t) * (F t * N)ᴴ := by
  rw [← Matrix.mul_assoc _ Z', Matrix.mul_assoc _ (J _), h, conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem expand_left : F t * J t * left t c z * (F t)ᴴ =
    L (A t c z) (B t c z) (E t c z) := by
  simp only [left, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]
  rw [reduce _ _ _ _ (y_div t c z), reduce _ _ _ _ (x_div t c z), xx, yy, L]

theorem expand_right : F t * J t * right t c z * (F t)ᴴ =
    R (A t c z) (B t c z) (E t c z) := by
  simp only [right, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]
  rw [reduce _ _ _ _ (y_div t c z), reduce _ _ _ _ (x_div t c z), xy, yx, R]

theorem scale (M : F4) :
    (F t * J t * M * (F t)ᴴ).det.re = t^15 * M.det.re := by
  rw [det_mul, det_mul, det_mul, det_conjTranspose, det_f, det_j]
  simp only [map_pow, Complex.conj_ofReal, Complex.star_def]
  rw [show (t:ℂ)^6 * t^3 * M.det * t^6 = ↑(t^15) * M.det by
    rw [Complex.ofReal_pow]; ring]
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

theorem l_eq : (L (A t c z) (B t c z) (E t c z)).det.re = t^15 * (left t c z).det.re := by
  rw [← expand_left, scale]

theorem r_eq : (R (A t c z) (B t c z) (E t c z)).det.re = t^15 * (right t c z).det.re := by
  rw [← expand_right, scale]

end Four

end
end MirrorSchur
