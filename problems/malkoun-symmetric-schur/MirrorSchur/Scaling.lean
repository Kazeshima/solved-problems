import MirrorSchur.RaySums

/-! First scaling. The change of coordinates is triangular with determinant t⁶. -/

open Matrix Finset
open scoped Matrix ComplexOrder

namespace MirrorSchur
noncomputable section
namespace Four
def F (t : ℂ) : F4 := !![1,0,0,0; 0,t,0,0; 0,t^2,t^2,0; 0,t^3,t^3,t^3]

def J (t : ℂ) : F4 := diagonal ![1,1,t,t^2]

def H (t c z : ℂ) : Frame :=
  !![1, t, t^2, 0, t^3;
     0, 1, c*t, (c+1)*t^2, -t^2;
     0, -1, 1-c*t, z*t-(c+1)*t^2, t^2;
     0, 0, -1, 1-z*t, 1]

def X (t c z : ℂ) := H t c z * diagonal (d c z)
def Y (t c z : ℝ) := H t c z * ((V c z)ᴴ * V c z)

theorem det_f (t : ℂ) : (F t).det = t^6 := by
  rw [det_of_lowerTriangular]
  · simp [Fin.prod_univ_four, F]
    ring
  intro i j h
  change i < j at h
  fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert h; decide)

theorem det_j (t : ℂ) : (J t).det = t^3 := by
  simp [J, det_diagonal, Fin.prod_univ_four]
  ring

theorem factor (t c z : ℝ) :
    F t * H t c z = V c z * diagonal (w t) := by
  ext i j
  rw [mul_diagonal]
  fin_cases i <;> fin_cases j <;>
    simp [F, H, V, w, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

theorem y_factor (t c z : ℝ) :
    F t * Y t c z = S (A t c z) (B t c z) (E t c z) * V c z := by
  rw [Y, ← Matrix.mul_assoc, factor, s_eq, P, Matrix.mul_assoc _ (V c z)ᴴ]

theorem x_factor (t c z : ℝ) :
    F t * X t c z = V c z * diagonal (w t * d c z) := by
  rw [X, ← Matrix.mul_assoc, factor, Matrix.mul_assoc, diagonal_mul_diagonal]
  rfl

theorem x_herm (t c z : ℝ) :
    (diagonal (w t * d c z))ᴴ = diagonal (w t * d c z) := by
  rw [diagonal_conjTranspose]
  apply congrArg
  funext i
  fin_cases i <;> simp [w, d, Complex.star_def]

end Four

end
end MirrorSchur
