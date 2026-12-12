import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-! # The real trace form and positive/negative spectral splitting -/

open Matrix
open scoped Matrix ComplexOrder

namespace TraceSchur
noncomputable section

abbrev Mat (ι : Type*) := Matrix ι ι ℂ
variable {ι : Type*} [Fintype ι]

/-- Masoumi's Schur operator, with the cyclic order in the question. -/
def schur [DecidableEq ι] (k : ℕ) (A B C : Mat ι) : Mat ι :=
  A ^ k * (A - B) * (A - C) +
  B ^ k * (B - C) * (B - A) +
  C ^ k * (C - A) * (C - B)

/-- Real part of the unnormalised trace. -/
def tr (A : Mat ι) : ℝ := A.trace.re

lemma tr_add (A B : Mat ι) : tr (A + B) = tr A + tr B := by simp [tr]
lemma tr_sub (A B : Mat ι) : tr (A - B) = tr A - tr B := by simp [tr]
lemma tr_rot (A B : Mat ι) : tr (A * B) = tr (B * A) := by
  unfold tr
  rw [trace_mul_comm]
lemma tr_star (A : Mat ι) : tr Aᴴ = tr A := by simp [tr]

variable [DecidableEq ι]

lemma tr_nonneg {A : Mat ι} (h : A.PosSemidef) : 0 ≤ tr A := by
  unfold tr trace
  rw [Complex.re_sum]
  apply Finset.sum_nonneg
  intro i _
  have hx : star (Pi.single i (1 : ℂ) : ι → ℂ) = Pi.single i 1 := by
    funext j
    by_cases hj : j = i <;> simp [Pi.single_apply, hj]
  have hi := h.2 (Pi.single i 1)
  rw [hx, single_dotProduct, one_mul, mulVec_single] at hi
  simpa using (Complex.nonneg_iff.mp hi).1

lemma tr_square (A : Mat ι) : 0 ≤ tr (Aᴴ * A) :=
  tr_nonneg (posSemidef_conjTranspose_mul_self A)

lemma tr_weighted {W : Mat ι} (hW : W.PosSemidef) (A : Mat ι) :
    0 ≤ tr (W * (A * Aᴴ)) := by
  rw [← mul_assoc, tr_rot, ← mul_assoc]
  exact tr_nonneg (hW.conjTranspose_mul_mul_same A)

/-- A Hermitian matrix is the difference of two orthogonal positive matrices. -/
theorem split {X : Mat ι} (hX : X.IsHermitian) :
    ∃ P N : Mat ι, P.PosSemidef ∧ N.PosSemidef ∧ P * N = 0 ∧ X = P - N := by
  let U : Mat ι := hX.eigenvectorUnitary
  let p (i : ι) : ℂ := ↑(max (hX.eigenvalues i) 0)
  let n (i : ι) : ℂ := ↑(max (-hX.eigenvalues i) 0)
  have hp : (diagonal p).PosSemidef := by
    apply posSemidef_diagonal_iff.mpr
    intro i
    simp [p, Complex.nonneg_iff]
  have hn : (diagonal n).PosSemidef := by
    apply posSemidef_diagonal_iff.mpr
    intro i
    simp [n, Complex.nonneg_iff]
  have hor : diagonal p * diagonal n = 0 := by
    rw [diagonal_mul_diagonal]
    have hzero : (fun i => p i * n i) = fun _ => 0 := by
      funext i
      rcases le_total 0 (hX.eigenvalues i) with h | h
      · simp [n, max_eq_right (neg_nonpos.mpr h)]
      · simp [p, max_eq_right h]
    rw [hzero, diagonal_zero]
  have hdiff : diagonal p - diagonal n = diagonal (RCLike.ofReal ∘ hX.eigenvalues) := by
    rw [diagonal_sub]
    apply congrArg diagonal
    funext i
    rcases le_total 0 (hX.eigenvalues i) with h | h
    · simp [p, n, max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    · simp [p, n, max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
  refine ⟨_, _, hp.mul_mul_conjTranspose_same U, hn.mul_mul_conjTranspose_same U, ?_, ?_⟩
  · have hu : Uᴴ * U = 1 := hX.eigenvectorUnitary.2.1
    calc
      _ = U * (diagonal p * (Uᴴ * U) * diagonal n) * Uᴴ := by simp only [mul_assoc]
      _ = 0 := by rw [hu, mul_one, hor, mul_zero, zero_mul]
  · rw [← sub_mul, ← mul_sub, hdiff]
    exact hX.spectral_theorem

end
end TraceSchur
