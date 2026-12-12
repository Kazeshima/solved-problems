import MirrorSchur.Expansion
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! Principal minors and the coefficients of det(I + X M). -/

open Matrix Finset Polynomial
open scoped Matrix ComplexOrder

namespace MirrorSchur
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
abbrev Mat (n : Type*) := Matrix n n ℂ

def series (M : Mat ι) : ℂ[X] := ((X : ℂ[X]) • (C.mapMatrix M) + 1).det

/-- Elementary symmetric polynomial in eigenvalues, with multiplicity.
The real part is redundant for Hermitian input, as shown in Spectrum. -/
def e (M : Mat ι) (k : ℕ) : ℝ := ((series M).coeff k).re

theorem series_sum (M : Mat ι) :
    series M = ∑ s : Finset ι, C (minor M s).det * X ^ s.card := by
  unfold series
  rw [← Matrix.diagonal_one, det_add_diagonal]
  refine sum_congr rfl fun s _ => ?_
  have h : minor ((X : ℂ[X]) • C.mapMatrix M) s = (X : ℂ[X]) • C.mapMatrix (minor M s) := rfl
  rw [h, det_smul, Fintype.card_coe, ← RingHom.map_det, prod_const_one, mul_one, mul_comm]

theorem coeff_eq (M : Mat ι) (k : ℕ) :
    (series M).coeff k = ∑ s ∈ powersetCard k (univ : Finset ι), (minor M s).det := by
  rw [series_sum, finset_sum_coeff, powersetCard_eq_filter, powerset_univ, sum_filter]
  exact sum_congr rfl fun s _ => by simp only [coeff_C_mul_X_pow, eq_comm (a := k)]

theorem e_eq (M : Mat ι) (k : ℕ) :
    e M k = ∑ s ∈ powersetCard k (univ : Finset ι), (minor M s).det.re := by
  rw [e, coeff_eq, Complex.re_sum]

theorem e_smul (M : Mat ι) (a : ℝ) (k : ℕ) :
    e ((a : ℂ) • M) k = a^k * e M k := by
  rw [e_eq, e_eq, mul_sum]
  refine sum_congr rfl fun s hs => ?_
  have h : minor ((a : ℂ) • M) s = (a : ℂ) • minor M s := rfl
  rw [h, det_smul, Fintype.card_coe, (mem_powersetCard.mp hs).2,
    ← Complex.ofReal_pow]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

theorem e_top (M : Mat ι) : e M (Fintype.card ι) = M.det.re := by
  rw [e_eq, ← Finset.card_univ, powersetCard_self, sum_singleton]
  let f : (univ : Finset ι) ≃ ι :=
    ⟨Subtype.val, fun i => ⟨i, mem_univ i⟩, fun _ => rfl, fun _ => rfl⟩
  exact congrArg Complex.re (det_submatrix_equiv_self f M)

theorem e_above (M : Mat ι) {k : ℕ} (h : Fintype.card ι < k) : e M k = 0 := by
  rw [e_eq, powersetCard_eq_empty.mpr (by simpa using h), sum_empty]

end
end MirrorSchur
