import SingularTrace.Modulus
import MirrorSchur.Spectrum

/-! # Reading the singular sums from a common diagonalization -/

open Matrix TraceSchur TraceSchur.Quintic
open scoped Matrix ComplexOrder

namespace SingularTrace
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- The order-k elementary symmetric sum of the singular values. -/
def singularSum (M : Mat ι) (k : ℕ) := MirrorSchur.esymm (singularValues M) k

open Finset

theorem singularSum_one (M : Mat ι) : singularSum M 1 = nuclear M := by
  simp [singularSum, MirrorSchur.esymm, powersetCard_one, nuclear,
    sum_image (show Set.InjOn (fun i : ι => ({i} : Finset ι)) ↑(univ : Finset ι) from
      fun _ _ _ _ e => singleton_injective e)]

theorem singularSum_psd {M : Mat ι} (h : M.PosSemidef) (k : ℕ) :
    singularSum M k = MirrorSchur.e M k := by
  have he : M = modulus M :=
    h.eq_sqrt_of_sq_eq (posSemidef_conjTranspose_mul_self M) (by rw [h.1.eq, sq])
  calc
    _ = MirrorSchur.e (modulus M) k := (MirrorSchur.spectrum (modulus_psd M).1 k).symm
    _ = _ := by rw [← he]

namespace Projected

open MirrorSchur (rotate)

theorem rotated_sum (V : Uni ι) {M : Mat ι} (h : M.PosSemidef) {f : ι → ℝ}
    (e : rotate V M = diagonal (fun i => (f i : ℂ))) (k : ℕ) :
    singularSum M k = MirrorSchur.esymm f k := by
  rw [singularSum_psd h, ← MirrorSchur.e_rotate V, e, MirrorSchur.e, MirrorSchur.coeff_diagonal]
  have r : (∑ s ∈ powersetCard k (univ : Finset ι), ∏ i ∈ s, (f i : ℂ)) =
      (MirrorSchur.esymm f k : ℂ) := by
    simp only [MirrorSchur.esymm,Complex.ofReal_sum,Complex.ofReal_prod]
  rw [r, Complex.ofReal_re]

theorem rotated_trace (V : Uni ι) {M : Mat ι} {f : ι → ℝ}
    (e : rotate V M = diagonal (fun i => (f i : ℂ))) : tr M = ∑ i, f i := by
  have h : tr (rotate V M) = tr M := by
    rw [rotate, tr_rot _ (V : Mat ι), ← mul_assoc, show (V : Mat ι) * star (V : Mat ι) = 1 from V.2.2, one_mul]
  rw [← h, e]
  simp [tr, trace_diagonal, Complex.re_sum]

theorem rotate_mul (V : Uni ι) (A B : Mat ι) :
    rotate V (A * B) = rotate V A * rotate V B := by
  let U := (V : Mat ι)
  calc
    _ = star U * A * (U * star U) * B * U := by
      rw [show U * star U = 1 from V.2.2, mul_one]
      simp only [rotate,U,mul_assoc]
    _ = _ := by simp only [rotate,U,mul_assoc]

theorem rotate_power (V : Uni ι) (A : Mat ι) (k : ℕ) :
    rotate V (A ^ k) = rotate V A ^ k := by
  induction k with
  | zero => rw [pow_zero,pow_zero,rotate,mul_one,unitary.coe_star_mul_self]
  | succ k ih => rw [pow_succ,rotate_mul,ih,pow_succ]

theorem rotate_add (V : Uni ι) (A B : Mat ι) :
    rotate V (A+B) = rotate V A + rotate V B := by simp only [rotate,mul_add,add_mul]

theorem rotate_int (V : Uni ι) (n : ℤ) (A : Mat ι) :
    rotate V (n • A) = n • rotate V A := by simp only [rotate,mul_smul_comm,smul_mul_assoc]

end Projected

end
end SingularTrace
