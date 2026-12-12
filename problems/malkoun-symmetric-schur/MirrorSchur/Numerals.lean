import MirrorSchur.Explicit

/-! The two determinants, evaluated in the kernel. -/

open Matrix Finset
open scoped Matrix ComplexOrder

namespace MirrorSchur
noncomputable section
namespace Three
set_option maxHeartbeats 1000000 in
theorem left_number : (L a₀ b₀ d₀).det =
    240971871237262654249158752299049946978224521400 := by
  simp only [L, S, U, pow_succ _ 2, sq, det_fin_three, add_apply, smul_apply, smul_eq_mul,
    Matrix.mul_apply, Fin.sum_univ_three]
  simp [a₀, b₀, d₀]
  norm_num

set_option maxHeartbeats 1000000 in
theorem right_number : (R a₀ b₀ d₀).det =
    246163092129881402066049309608969963919027883000 := by
  simp only [R, S, T, sq, det_fin_three, add_apply, smul_apply, smul_eq_mul,
    Matrix.mul_apply, Fin.sum_univ_three]
  simp [a₀, b₀, d₀]
  norm_num

theorem witness :
    a₀.PosDef ∧ b₀.PosDef ∧ d₀.PosDef ∧ e (L a₀ b₀ d₀) 3 < e (R a₀ b₀ d₀) 3 := by
  refine ⟨a₀_pd,b₀_pd,d₀_pd,?_⟩
  have h (X : Mat3) : e X 3 = X.det.re := by simpa using e_top X
  rw [h, h, left_number, right_number]
  norm_num

end Three

end
end MirrorSchur
