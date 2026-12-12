import MirrorSchur.Endpoint

/-! Continuity of the desingularized determinants. -/

open Matrix Finset
open scoped Matrix ComplexOrder

namespace MirrorSchur
noncomputable section
namespace Three
theorem cont_w : Continuous (fun t : ℝ => W t) := by
  apply Continuous.matrix_diagonal
  apply continuous_pi
  intro i
  fin_cases i <;> simp <;> fun_prop

theorem cont_q (c : ℝ) : Continuous (fun t : ℝ => Q t c) := by
  apply Continuous.matrix_diagonal
  apply continuous_pi
  intro i
  fin_cases i <;> simp <;> fun_prop

theorem cont_d (c : ℝ) : Continuous (fun t : ℝ => D t c) := by
  apply Continuous.matrix_diagonal
  apply continuous_pi
  intro i
  fin_cases i <;> simp <;> fun_prop

theorem cont_replace {M : ℝ → Mat3} {f : ℝ → Fin 3 → ℂ}
    (hm : Continuous M) (hf : ∀ i, Continuous (fun t => f t i)) :
    Continuous (fun t => (replaceLast (M t) (f t)).det.re) := by
  refine Complex.continuous_re.comp (Continuous.matrix_det (continuous_matrix ?_))
  intro i j
  by_cases h : i = 2
  · simpa only [replaceLast, of_apply, if_pos h] using hf j
  simpa only [replaceLast, of_apply, if_neg h] using hm.matrix_elem i j

theorem cont_l (c : ℝ) : Continuous (fun t => ln t c) := by
  apply cont_replace (M := fun t => left t c) (f := fun t => lf t c)
  · unfold left
    exact continuous_const.smul (((continuous_const.matrix_mul cont_w).matrix_mul
      continuous_const).add (continuous_const.smul (cont_q c)))
  intro i
  fin_cases i <;> simp [lf] <;> fun_prop

theorem cont_r (c : ℝ) : Continuous (fun t => rn t c) := by
  apply cont_replace (M := fun t => right t c) (f := fun t => rf t c)
  · unfold right
    exact continuous_const.smul ((continuous_const.matrix_mul (cont_d c)).add
      ((cont_d c).matrix_mul continuous_const))
  intro i
  fin_cases i <;> simp [rf] <;> fun_prop

end Three

end
end MirrorSchur
