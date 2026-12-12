import MirrorSchur.Quotients

/-! Evaluation of block lower triangular determinants. -/

open Matrix Finset
open scoped Matrix ComplexOrder

namespace MirrorSchur
noncomputable section
namespace Four
theorem corner (M : F4) (h02 : M 0 2 = 0) (h03 : M 0 3 = 0) (h12 : M 1 2 = 0)
    (h13 : M 1 3 = 0) (h23 : M 2 3 = 0) :
    M.det = (M 0 0 * M 1 1 - M 0 1 * M 1 0) * M 2 2 * M 3 3 := by
  rw [det_succ_column M 3, Fin.sum_univ_four, h03, h13, h23]
  simp only [mul_zero, zero_mul, zero_add]
  rw [det_fin_three]
  change (-1 : ℂ) ^ 6 * M 3 3 *
     (M 0 0 * M 1 1 * M 2 2 - M 0 0 * M 1 2 * M 2 1 - M 0 1 * M 1 0 * M 2 2 +
      M 0 1 * M 1 2 * M 2 0 + M 0 2 * M 1 0 * M 2 1 - M 0 2 * M 1 1 * M 2 0) = _
  rw [h02, h12]
  ring

end Four

end
end MirrorSchur
