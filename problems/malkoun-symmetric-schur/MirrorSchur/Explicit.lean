import MirrorSchur.Frame
import Mathlib.Tactic.NormNum

/-! An explicit size-three witness with positive definite integer inputs. -/

open Matrix Finset
open scoped Matrix ComplexOrder

namespace MirrorSchur
noncomputable section
namespace Three
def a₀ : Mat3 := !![100000001,0,0; 0,1,0; 0,0,1]
def b₀ : Mat3 := !![10001,10000,0; 10000,10001,0; 0,0,1]
def d₀ : Mat3 := !![2,6,1; 6,37,6; 1,6,2]

theorem ray_entry (c : ℝ) (i : Fin 3) (x : ℂ) (j k : Fin 3) :
    ray c i x j k = (V c j i * x) * star (V c k i) := by
  rw [ray, Matrix.mul_apply]
  simp [mul_diagonal, mul_ite, ite_mul]

theorem a₀_pd : a₀.PosDef := by
  have e : a₀ = 1 + ray 6 0 (↑(100000000 : ℝ)) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [V, a₀, ray_entry, one_apply, Complex.star_def]
    norm_num
  rw [e]
  exact PosDef.one.add_posSemidef (ray_psd _ _ (by norm_num))

theorem b₀_pd : b₀.PosDef := by
  have e : b₀ = 1 + ray 6 1 (↑(10000 : ℝ)) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [V, b₀, ray_entry, one_apply, Complex.star_def] <;> norm_num
  rw [e]
  exact PosDef.one.add_posSemidef (ray_psd _ _ (by norm_num))

theorem d₀_pd : d₀.PosDef := by
  have e : d₀ = 1 + ray 6 2 (↑(1 : ℝ)) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [V, d₀, ray_entry, one_apply, Complex.star_def] <;> norm_num
  rw [e]
  exact PosDef.one.add_posSemidef (ray_psd _ _ (by norm_num))

end Three

end
end MirrorSchur
