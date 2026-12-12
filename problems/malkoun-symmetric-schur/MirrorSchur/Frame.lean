import MirrorSchur.Universal
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic.FinCases

/-! Three rank-one rays in a nonorthogonal frame. -/

open Matrix Finset
open scoped Matrix ComplexOrder

namespace MirrorSchur
noncomputable section
namespace Three
abbrev Mat3 := Mat (Fin 3)

def V (c : ℝ) : Mat3 := !![1, 1, 1; 0, 1, c; 0, 0, 1]
def G (c : ℂ) : Mat3 := !![1, 1, 1; 1, 2, c+1; 1, c+1, c^2+2]
def W (t : ℂ) : Mat3 := diagonal ![1, t, t^2]
def D (t c : ℂ) : Mat3 := diagonal ![1, 2*t, (c^2+2)*t^2]
def Q (t c : ℂ) : Mat3 := diagonal ![1, 4*t, (c^2+2)^2*t^2]

theorem gram (c : ℝ) : (V c)ᴴ * V c = G c := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [V, G, Matrix.mul_apply, Fin.sum_univ_three, Complex.star_def] <;> ring

theorem det_V (c : ℝ) : (V c).det = 1 := by simp [V, det_fin_three]

theorem det_W (t : ℂ) : (W t).det = t^3 := by
  simp [W, det_diagonal, Fin.prod_univ_three]
  ring

def ray (c : ℝ) (i : Fin 3) (x : ℂ) :=
  V c * diagonal (fun k => if k = i then x else 0) * (V c)ᴴ

theorem ray_psd (c : ℝ) (i : Fin 3) {x : ℝ} (h : 0 ≤ x) :
    (ray c i x).PosSemidef := by
  apply PosSemidef.mul_mul_conjTranspose_same
  apply posSemidef_diagonal_iff.mpr
  intro k
  split
  · simpa [Complex.nonneg_iff] using h
  · exact le_rfl

theorem ray_mul (c : ℝ) (i : Fin 3) (x y : ℂ) :
    ray c i x * ray c i y = ray c i (x * G c i i * y) := by
  let a := fun k => if k = i then x else 0
  let b := fun k => if k = i then y else 0
  have h : diagonal a * G c * diagonal b =
      diagonal (fun k => if k = i then x * G c i i * y else 0) := by
    ext j k
    rw [mul_diagonal, diagonal_mul, diagonal_apply]
    by_cases hj : j = i
    · subst j
      by_cases hk : k = i
      · subst k; simp [a, b]
      · simp [a, b, hk, Ne.symm hk]
    by_cases hjk : j = k
    · subst k; simp [a, b, hj]
    simp [a, b, hj, hjk]
  unfold ray
  rw [← h, ← gram]
  simp only [a, b, mul_assoc]

theorem ray_add (c : ℝ) (x y z : ℂ) :
    ray c 0 x + ray c 1 y + ray c 2 z = V c * diagonal ![x,y,z] * (V c)ᴴ := by
  unfold ray
  rw [← add_mul, ← mul_add, ← add_mul, ← mul_add, diagonal_add, diagonal_add]
  refine congrArg (fun v => V c * diagonal v * (V c)ᴴ) ?_
  funext i
  fin_cases i <;> simp

end Three

end
end MirrorSchur
