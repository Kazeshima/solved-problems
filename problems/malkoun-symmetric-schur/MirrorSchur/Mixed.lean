import MirrorSchur.ScalingRows

/-! The four mixed products before taking determinants. -/

open Matrix Finset
open scoped Matrix ComplexOrder

namespace MirrorSchur
noncomputable section
namespace Four
variable (t c z : ℝ)

theorem s_herm : (S (A t c z) (B t c z) (E t c z)).IsHermitian := by
  rw [s_eq, P, IsHermitian, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, diagonal_conjTranspose, Matrix.mul_assoc]
  have hw : star (w t) = w t := by
    funext i
    fin_cases i <;> simp [w, Complex.star_def]
  rw [hw]

theorem diagonal_prod (x y : Vec5) : diagonal (x*y) = diagonal x * diagonal y :=
  (diagonal_mul_diagonal x y).symm

theorem xx : (F t * X t c z) * diagonal (w t) * (F t * X t c z)ᴴ =
    U (A t c z) (B t c z) (E t c z) := by
  rw [x_factor, conjTranspose_mul, x_herm, u_eq, P,
    show w t * d c z * w t * d c z * w t = w t * d c z * w t * (w t * d c z) by ac_rfl]
  simp only [diagonal_prod, Matrix.mul_assoc]

theorem yy : (F t * Y t c z) * diagonal (w t) * (F t * Y t c z)ᴴ =
    S (A t c z) (B t c z) (E t c z) ^ 3 := by
  rw [y_factor, conjTranspose_mul, (s_herm t c z).eq, s_eq, P, pow_succ, sq]
  simp only [Matrix.mul_assoc]

theorem xy : (F t * X t c z) * diagonal (w t) * (F t * Y t c z)ᴴ =
    T (A t c z) (B t c z) (E t c z) * S (A t c z) (B t c z) (E t c z) := by
  rw [x_factor, y_factor, conjTranspose_mul, (s_herm t c z).eq, t_eq, P]
  simp only [diagonal_prod, Matrix.mul_assoc]

theorem yx : (F t * Y t c z) * diagonal (w t) * (F t * X t c z)ᴴ =
    S (A t c z) (B t c z) (E t c z) * T (A t c z) (B t c z) (E t c z) := by
  rw [x_factor, y_factor, conjTranspose_mul, x_herm, t_eq, P,
    mul_comm (w t * d c z) (w t)]
  simp only [diagonal_prod, Matrix.mul_assoc]

end Four

end
end MirrorSchur
