import MirrorSchur.Corner

/-! Surviving columns in the two row factors. -/

open Matrix Finset
open scoped Matrix ComplexOrder

namespace MirrorSchur
noncomputable section
namespace Four
theorem x_zero (c z : ℝ) : X' 0 c z =
    !![1,0,0,0,0; 0,0,0,0,0; 0,-2,0,0,0; 0,0,-((c:ℂ)^2+2),0,0] := by
  ext i j
  rw [X', mul_diagonal]
  fin_cases i <;> fin_cases j <;> simp [H',d]

theorem y_zero (c z : ℝ) : Y' 0 c z =
    !![1,0,0,0,0; 1,0,0,0,0; -(c:ℂ),c-1,0,0,0; 0,-(z:ℂ)*(c+1),z-1,0,0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Y', divide]
  all_goals simp [Y, H, V, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_five, Complex.star_def]
  all_goals ring

set_option maxHeartbeats 1200000 in
theorem left_zero (c z : ℝ) : (left 0 c z).det =
    (24 : ℂ) * (48+2*((c:ℂ)-1)^2) * (12*((c:ℂ)^2+2)^2+2*((z:ℂ)-1)^2) := by
  rw [corner]
  all_goals simp only [left, y_zero, Complex.ofReal_zero, x_zero, Matrix.add_apply, smul_apply,
    smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_five, conjTranspose_apply]
  all_goals simp
  all_goals simp [X, Y, H, V, d, Matrix.mul_apply, Fin.sum_univ_four,
    Fin.sum_univ_five, Complex.star_def, map_ofNat]
  all_goals ring_nf
  all_goals simp

set_option maxHeartbeats 1200000 in
theorem right_zero (c z : ℝ) : (right 0 c z).det =
    (-25 : ℂ) * (-20*((c:ℂ)-1)) * (-10*((c:ℂ)^2+2)*((z:ℂ)-1)) := by
  rw [corner]
  all_goals simp only [right, y_zero, Complex.ofReal_zero, x_zero, Matrix.add_apply, smul_apply,
    smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_five, conjTranspose_apply]
  all_goals simp
  all_goals simp [X, Y, H, V, d, Matrix.mul_apply, Fin.sum_univ_four,
    Fin.sum_univ_five, Complex.star_def, map_ofNat]
  all_goals ring_nf

end Four

end
end MirrorSchur
