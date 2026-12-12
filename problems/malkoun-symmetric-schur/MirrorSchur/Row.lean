import MirrorSchur.Framesum

/-! The second and third rows agree at zero. Subtract them and factor out one power of t. -/

open Matrix Finset
open scoped Matrix ComplexOrder

namespace MirrorSchur
noncomputable section
namespace Three
def replaceLast (M : Mat3) (f : Fin 3 → ℂ) : Mat3 := of fun i j => if i = 2 then f j else M i j

theorem det_replace (M : Mat3) (f : Fin 3 → ℂ) (t : ℂ)
    (h : ∀ j, M 2 j = M 1 j + t * f j) :
    M.det = t * (replaceLast M f).det := by
  rw [det_fin_three, det_fin_three]
  simp [replaceLast, h]
  ring

def lf (t c : ℂ) (j : Fin 3) : ℂ := 2 * (
  (c-1) * G c 1 j + t*(c^2-c+1) * G c 2 j +
    6 * (if j = 2 then t * (c^2+2)^2 else if j = 1 then -4 else 0))

def rf (t c : ℂ) (j : Fin 3) : ℂ := 5 * (
  (c^2+2)*t * G c 2 j - 2 * G c 1 j +
    (G c 2 j - G c 1 j) * ![0,2,(c^2+2)*t] j)

theorem l_drop (t c : ℂ) :
    (left t c).det = t * (replaceLast (left t c) (lf t c)).det := by
  apply det_replace
  intro j
  simp only [left, smul_apply, add_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases j <;> simp [lf, W, Q, diagonal_apply, G] <;> ring

theorem r_drop (t c : ℂ) :
    (right t c).det = t * (replaceLast (right t c) (rf t c)).det := by
  apply det_replace
  intro j
  simp only [right, smul_apply, add_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases j <;> simp [rf, D, diagonal_apply, G] <;> ring

end Three

end
end MirrorSchur
