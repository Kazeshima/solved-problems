import SingularTrace.Target

/-! # The sum of the singular values as a real trace -/

open Matrix TraceSchur TraceSchur.Quintic
open scoped Matrix ComplexOrder

namespace SingularTrace
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- Absolute value of a square complex matrix. -/
def modulus (X : Mat ι) := (posSemidef_conjTranspose_mul_self X).sqrt

theorem modulus_psd (X : Mat ι) : (modulus X).PosSemidef :=
  (posSemidef_conjTranspose_mul_self X).posSemidef_sqrt

theorem modulus_mul (X : Mat ι) : modulus X * modulus X = Xᴴ * X :=
  (posSemidef_conjTranspose_mul_self X).sqrt_mul_self

def singularValues (X : Mat ι) : ι → ℝ := (modulus_psd X).1.eigenvalues

theorem singular_nonneg (X : Mat ι) (i : ι) : 0 ≤ singularValues X i :=
  (modulus_psd X).eigenvalues_nonneg i

def nuclear (X : Mat ι) : ℝ := ∑ i, singularValues X i

theorem nuclear_eq (X : Mat ι) : nuclear X = tr (modulus X) := by
  let h := (modulus_psd X).1
  let V : Mat ι := h.eigenvectorUnitary
  have hv : Vᴴ * V = 1 := h.eigenvectorUnitary.2.1
  have e : tr (modulus X) = tr (diagonal (RCLike.ofReal ∘ h.eigenvalues) : Mat ι) := by
    calc
      _ = tr (V * diagonal (RCLike.ofReal ∘ h.eigenvalues) * Vᴴ) := congrArg tr h.spectral_theorem
      _ = _ := by rw [tr_rot _ Vᴴ, ← mul_assoc, hv, one_mul]
  rw [e]
  simp [tr, trace_diagonal, Complex.re_sum, nuclear, singularValues, h]

theorem nuclear_psd {X : Mat ι} (h : X.PosSemidef) : nuclear X = tr X := by
  have e : X = modulus X :=
    h.eq_sqrt_of_sq_eq (posSemidef_conjTranspose_mul_self X) (by rw [h.1.eq, sq])
  rw [nuclear_eq, ← e]

omit [DecidableEq ι] in
theorem pos_int_scale {X : Mat ι} (h : X.PosSemidef) (n : ℕ) :
    ((n : ℤ) • X).PosSemidef := by
  simp only [natCast_zsmul]
  induction n with
  | zero => rw [zero_smul]; exact PosSemidef.zero
  | succ n ih => rw [succ_nsmul]; exact ih.add h

theorem nuclear_scale (X : Mat ι) (n : ℕ) :
    nuclear ((n : ℤ) • X) = n * nuclear X := by
  have hs : ((n : ℤ) • modulus X) ^ 2 = ((n : ℤ) • X)ᴴ * ((n : ℤ) • X) := by
    rw [sq, conjTranspose_smul, star_trivial]
    simp only [smul_mul_assoc, mul_smul_comm, modulus_mul]
  have e : (n : ℤ) • modulus X = modulus ((n : ℤ) • X) :=
    (pos_int_scale (modulus_psd X) n).eq_sqrt_of_sq_eq (posSemidef_conjTranspose_mul_self _) hs
  rw [nuclear_eq, ← e, nuclear_eq, tr_int, Int.cast_natCast]

end
end SingularTrace
