import MirrorSchur.Leading

/-! Continuity of the polynomial determinants. -/

open Matrix Finset
open scoped Matrix ComplexOrder

namespace MirrorSchur
noncomputable section
namespace Four
variable (c z : ℝ)

theorem cont_h : Continuous fun t : ℝ => H t c z := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [H] <;> fun_prop

theorem cont_h' : Continuous fun t : ℝ => H' t c z := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [H'] <;> fun_prop

theorem cont_y : Continuous fun t : ℝ => Y t c z :=
  (cont_h c z).matrix_mul continuous_const

theorem cont_x : Continuous fun t : ℝ => X t c z :=
  (cont_h c z).matrix_mul continuous_const

theorem cont_x' : Continuous fun t : ℝ => X' t c z :=
  (cont_h' c z).matrix_mul continuous_const

theorem cont_y' : Continuous fun t : ℝ => Y' t c z := by
  have he (i j) := (cont_y c z).matrix_elem i j
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [Y', divide] <;> fun_prop

theorem cont_l : Continuous fun t : ℝ => (left t c z).det.re := by
  refine Complex.continuous_re.comp (Continuous.matrix_det ?_)
  exact continuous_const.smul (((cont_y' c z).matrix_mul (cont_y c z).matrix_conjTranspose).add
    (continuous_const.smul ((cont_x' c z).matrix_mul (cont_x c z).matrix_conjTranspose)))

theorem cont_r : Continuous fun t : ℝ => (right t c z).det.re := by
  refine Complex.continuous_re.comp (Continuous.matrix_det ?_)
  exact continuous_const.smul (((cont_y' c z).matrix_mul (cont_x c z).matrix_conjTranspose).add
    ((cont_x' c z).matrix_mul (cont_y c z).matrix_conjTranspose))

end Four

end
end MirrorSchur
