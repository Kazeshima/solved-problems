import MirrorSchur.Scaling

/-! Polynomial quotients after scaling the last two rows. Only three entries require cancellation. -/

open Matrix Finset
open scoped Matrix ComplexOrder

namespace MirrorSchur
noncomputable section
namespace Four
def H' (t c z : ℂ) : Frame :=
  !![1, t^2, t^4, 0, t^6;
     0, t, c*t^3, (c+1)*t^5, -t^5;
     0, -1, (1-c*t)*t, (z*t-(c+1)*t^2)*t^2, t^4;
     0, 0, -1, (1-z*t)*t, t]

def X' (t c z : ℂ) := H' t c z * diagonal (d c z)

def divide (t c z : ℂ) (M : Frame) : Frame :=
  !![M 0 0, t*M 0 1, t^2*M 0 2, t^3*M 0 3, t^3*M 0 4;
     M 1 0, t*M 1 1, t^2*M 1 2, t^3*M 1 3, t^3*M 1 4;
     t-c, M 2 1, t*M 2 2, t^2*M 2 3, t^2*M 2 4;
     0, -z*(c+1), M 3 2, t*M 3 3, t*M 3 4]

def Y' (t c z : ℝ) := divide t c z (Y t c z)

theorem h_div (t c z : ℂ) : J t * H' t c z = H t c z * diagonal (w t) := by
  ext i j
  rw [J, diagonal_mul, mul_diagonal]
  fin_cases i <;> fin_cases j <;> simp [H',H,w] <;> ring

theorem x_div (t c z : ℂ) : J t * X' t c z = X t c z * diagonal (w t) := by
  rw [X', X, ← Matrix.mul_assoc, h_div, Matrix.mul_assoc, Matrix.mul_assoc,
    diagonal_mul_diagonal, diagonal_mul_diagonal]
  simp only [mul_comm (w _ _)]

theorem divide_spec (t c z : ℂ) (M : Frame)
    (h20 : M 2 0 = t*(t-c)) (h30 : M 3 0 = 0) (h31 : M 3 1 = -z*(c+1)*t) :
    J t * divide t c z M = M * diagonal (w t) := by
  ext i j
  rw [J, diagonal_mul, mul_diagonal]
  fin_cases i <;> fin_cases j <;> simp [divide, w, h20, h30, h31] <;> ring

theorem y_div (t c z : ℝ) : J t * Y' t c z = Y t c z * diagonal (w t) := by
  apply divide_spec <;>
    simp [Y, H, V, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_five, Complex.star_def] <;>
    ring

end Four

end
end MirrorSchur
