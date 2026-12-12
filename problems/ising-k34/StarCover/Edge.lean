import StarCover.Row
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
The effective edge opposite the first terminal. Its hyperbolic tangent
is given by a cross ratio. All three input couplings are strictly positive.
-/

namespace StarCover
noncomputable section
open Real

def product (p u : ℝ) := cosh (p+u) * cosh (p-u)
def pull (p u : ℝ) := tanh (p+u) + tanh (p-u)

theorem product_pos (p u : ℝ) : 0 < product p u :=
  mul_pos (cosh_pos _) (cosh_pos _)

theorem product_eq (p u : ℝ) : product p u = cosh p ^ 2 + sinh u ^ 2 := by
  rw [product,cosh_add,cosh_sub]
  linarith only [congrArg (fun x => x * cosh p ^ 2) (cosh_sq_sub_sinh_sq u),
    congrArg (fun x => x * sinh u ^ 2) (cosh_sq_sub_sinh_sq p)]

theorem product_diff (p q r : ℝ) :
    product p (q+r) - product p (q-r) = sinh (2*q) * sinh (2*r) := by
  rw [product_eq,product_eq,sinh_add,sinh_sub,sinh_two_mul,sinh_two_mul]
  ring

theorem pull_eq (p u : ℝ) : pull p u * product p u = sinh (2*p) := by
  have hp := cosh_pos (p+u)
  have hm := cosh_pos (p-u)
  rw [pull,product,tanh_eq_sinh_div_cosh,tanh_eq_sinh_div_cosh,
    show sinh (2*p) = sinh (p+u) * cosh (p-u) + cosh (p+u)*sinh (p-u) by
      rw [← sinh_add]; congr 1; ring]
  field_simp
  ring

def edge (p q r : ℝ) :=
  (√(product p (q+r)) - √(product p (q-r))) /
  (√(product p (q+r)) + √(product p (q-r)))

theorem edge_mem {p q r : ℝ} (hq : 0 < q) (hr : 0 < r) :
    edge p q r ∈ Set.Ioo (0:ℝ) 1 := by
  have h1 := sqrt_pos.2 (product_pos p (q+r))
  have h2 := sqrt_pos.2 (product_pos p (q-r))
  have he : product p (q-r) < product p (q+r) := by
    rw [← sub_pos,product_diff]
    exact mul_pos (sinh_pos_iff.mpr (by linarith)) (sinh_pos_iff.mpr (by linarith))
  have hs := sqrt_lt_sqrt (product_pos _ _).le he
  exact ⟨div_pos (sub_pos.mpr hs) (add_pos h1 h2),
    (div_lt_one (add_pos h1 h2)).mpr (by linarith)⟩

theorem cross (p q r : ℝ) :
    (1-edge p q r)^2 * product p (q+r) = (1+edge p q r)^2 * product p (q-r) := by
  let a := √(product p (q+r))
  let b := √(product p (q-r))
  have ha : 0 < a := sqrt_pos.2 (product_pos p (q+r))
  have hb : 0 < b := sqrt_pos.2 (product_pos p (q-r))
  have hA : product p (q+r) = a^2 := (sq_sqrt (product_pos _ _).le).symm
  have hB : product p (q-r) = b^2 := (sq_sqrt (product_pos _ _).le).symm
  rw [show edge p q r = (a-b)/(a+b) by rfl,hA,hB]
  field_simp
  ring

theorem pull_cross (p q r : ℝ) :
    (1-edge p q r)^2 * pull p (q-r) = (1+edge p q r)^2 * pull p (q+r) := by
  apply mul_right_cancel₀ (mul_pos (product_pos p (q+r)) (product_pos p (q-r))).ne'
  calc
    _ = ((1-edge p q r)^2 * product p (q+r)) * (pull p (q-r)*product p (q-r)) := by ring
    _ = _ := by rw [cross, pull_eq, ← pull_eq p (q+r)]; ring

end
end StarCover
