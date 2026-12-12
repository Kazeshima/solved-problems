import MirrorSchur.Frame

/-! Diagonal moments of the three rays. -/

open Matrix Finset
open scoped Matrix ComplexOrder

namespace MirrorSchur
noncomputable section
namespace Three
variable (c : ℝ) (t : ℂ)
def A := ray c 0 1
def B := ray c 1 t
def E := ray c 2 (t^2)

theorem first : S (A c) (B c t) (E c t) = V c * W t * (V c)ᴴ :=
  ray_add c _ _ _

theorem second : T (A c) (B c t) (E c t) = V c * (W t * D t c) * (V c)ᴴ := by
  simp only [A, B, E, T, sq (ray _ _ _), ray_mul, ray_add, W, D, diagonal_mul_diagonal]
  refine congrArg (fun v => V c * diagonal v * (V c)ᴴ) ?_
  funext i
  fin_cases i <;> simp [G] <;> ring

theorem third : U (A c) (B c t) (E c t) = V c * (W t * Q t c * W t) * (V c)ᴴ := by
  simp only [A, B, E, U, pow_succ (ray _ _ _) 2, sq (ray _ _ _), ray_mul,
    ray_add, W, Q, diagonal_mul_diagonal]
  refine congrArg (fun v => V c * diagonal v * (V c)ᴴ) ?_
  funext i
  fin_cases i <;> simp [G] <;> ring_nf <;> simp

def left (t c : ℂ) := (2 : ℂ) • (G c * W t * G c + (6 : ℂ) • Q t c)
def right (t c : ℂ) := (5 : ℂ) • (G c * D t c + D t c * G c)

theorem l_form : L (A c) (B c t) (E c t) = V c * W t * left t c * W t * (V c)ᴴ := by
  rw [L, first, third, left, ← gram, pow_succ, sq]
  simp only [mul_add, add_mul, smul_add, mul_smul_comm, smul_mul_assoc, mul_assoc]

theorem r_form : R (A c) (B c t) (E c t) = V c * W t * right t c * W t * (V c)ᴴ := by
  have h : W t * D t c = D t c * W t := by
    rw [W, D, diagonal_mul_diagonal, diagonal_mul_diagonal]
    exact congrArg diagonal (funext fun i => mul_comm _ _)
  rw [R, first, second, right, ← gram]
  simp only [mul_add, add_mul, smul_add, mul_smul_comm, smul_mul_assoc]
  congr 2
  · rw [h]; simp only [mul_assoc]
  · simp only [mul_assoc]

theorem l_det : (L (A c) (B c t) (E c t)).det = t^6 * (left t c).det := by
  rw [l_form]
  simp only [det_mul, det_conjTranspose, det_V, det_W, star_one]
  ring

theorem r_det : (R (A c) (B c t) (E c t)).det = t^6 * (right t c).det := by
  rw [r_form]
  simp only [det_mul, det_conjTranspose, det_V, det_W, star_one]
  ring

end Three

end
end MirrorSchur
