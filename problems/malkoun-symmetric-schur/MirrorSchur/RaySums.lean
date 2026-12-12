import MirrorSchur.FiveRays

/-! Factor the two cubic expressions using the colored Gram matrix. -/

open Matrix Finset
open scoped Matrix ComplexOrder

namespace MirrorSchur
noncomputable section
namespace Four
variable {c z : ℝ} {x : Vec5}

theorem clean.prod (h : clean c z x) (q : Vec5) :
    P c z (q * x) * P c z x = P c z (q * x * d c z * x) := by
  have middle : diagonal (q*x) * ((V c z)ᴴ * V c z) * diagonal x =
      diagonal (q*x*d c z*x) := by
    ext i j
    rw [mul_diagonal, diagonal_mul, diagonal_apply]
    simp only [Pi.mul_apply, mul_assoc]
    have r := congrArg (fun a => q i * a) (h i j)
    by_cases hij : i = j <;> simpa [hij, mul_assoc] using r
  unfold P
  rw [← middle]
  simp only [Matrix.mul_assoc]

theorem clean.square (h : clean c z x) :
    P c z x ^ 2 = P c z (x * d c z * x) := by
  simpa only [one_mul, sq] using h.prod 1

theorem clean.cube (h : clean c z x) :
    P c z x ^ 3 = P c z (x * d c z * x * d c z * x) := by
  rw [pow_succ, h.square, h.prod]

theorem p_sum (x y u : Vec5) :
    P c z x + P c z y + P c z u = P c z (x + y + u) := by
  unfold P
  rw [← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.add_mul, ← Matrix.mul_add, diagonal_add, diagonal_add]
  rfl

theorem s_eq (t c z : ℝ) :
    S (A t c z) (B t c z) (E t c z) = P c z (w t) := by
  rw [S, A, B, E, p_sum]
  apply congrArg
  funext i
  fin_cases i <;> simp [wa,wb,we,w]

theorem t_eq (t c z : ℝ) :
    T (A t c z) (B t c z) (E t c z) = P c z (w t * d c z * w t) := by
  rw [T, A, B, E, (clean_a _ _ _).square, (clean_b _ _ _).square, (clean_e _ _ _).square,
    p_sum]
  apply congrArg
  funext i
  fin_cases i <;> simp [wa,wb,we,w]

theorem u_eq (t c z : ℝ) :
    U (A t c z) (B t c z) (E t c z) = P c z (w t * d c z * w t * d c z * w t) := by
  rw [U, A, B, E, (clean_a _ _ _).cube, (clean_b _ _ _).cube, (clean_e _ _ _).cube,
    p_sum]
  apply congrArg
  funext i
  fin_cases i <;> simp [wa,wb,we,w]

end Four

end
end MirrorSchur
