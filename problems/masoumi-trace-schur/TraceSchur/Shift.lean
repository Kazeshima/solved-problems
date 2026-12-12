import TraceSchur.Basic

/-! # A sharp bound from a common scalar shift -/

open Matrix
open scoped Matrix ComplexOrder

namespace TraceSchur
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem tr_real (t : ℝ) (A : Mat ι) : tr (t • A) = t * tr A := by
  simp only [tr, trace_smul, Complex.smul_re, smul_eq_mul]

/-- Half the sum of squared Frobenius distances. -/
def energy (A B C : Mat ι) : ℝ :=
  (tr ((A-B)ᴴ * (A-B)) + tr ((B-C)ᴴ * (B-C)) + tr ((C-A)ᴴ * (C-A))) / 2

theorem energy_nonneg (A B C : Mat ι) : 0 ≤ energy A B C := by
  unfold energy
  linarith only [tr_square (A-B), tr_square (B-C), tr_square (C-A)]

theorem schur_zero {A B C : Mat ι} (a : A.IsHermitian) (b : B.IsHermitian)
    (c : C.IsHermitian) : tr (schur 0 A B C) = energy A B C := by
  simp only [schur, energy, (a.sub b).eq, (b.sub c).eq, (c.sub a).eq, pow_zero,
    one_mul, sub_mul, mul_sub, tr_add, tr_sub]
  linarith only [tr_rot A B, tr_rot A C, tr_rot B C]

/-- Simultaneous translation by t I. -/
def shift (t : ℝ) (A : Mat ι) := A + t • (1 : Mat ι)

omit [Fintype ι] in
private theorem shift_sub (t : ℝ) (A B : Mat ι) :
    shift t A - shift t B = A - B := add_sub_add_right_eq_sub _ _ _

theorem energy_shift (t : ℝ) (A B C : Mat ι) :
    energy (shift t A) (shift t B) (shift t C) = energy A B C := by
  simp only [energy, shift_sub]

local macro "expand_shift" : tactic =>
  `(tactic| (simp only [schur, shift_sub, shift, pow_succ, pow_zero, add_mul, mul_add,
    smul_mul_assoc, mul_smul_comm, one_mul, mul_one, tr_add, tr_real]; ring))

theorem shift_one (t : ℝ) (A B C : Mat ι) :
    tr (schur 1 (shift t A) (shift t B) (shift t C)) =
    tr (schur 1 A B C) + t * tr (schur 0 A B C) := by
  simp only [schur, shift_sub]
  expand_shift

theorem shift_two (t : ℝ) (A B C : Mat ι) :
    tr (schur 2 (shift t A) (shift t B) (shift t C)) =
    tr (schur 2 A B C) + 2 * t * tr (schur 1 A B C) + t^2 * tr (schur 0 A B C) := by
  simp only [schur, shift_sub]
  expand_shift

theorem shift_three (t : ℝ) (A B C : Mat ι) :
    tr (schur 3 (shift t A) (shift t B) (shift t C)) =
    tr (schur 3 A B C) + 3 * t * tr (schur 2 A B C) + 3 * t^2 * tr (schur 1 A B C) +
      t^3 * tr (schur 0 A B C) := by
  simp only [schur, shift_sub]
  expand_shift

/-- Equality when A=B and the third matrix is t I. -/
theorem equal_pair (t : ℝ) (A : Mat ι) (a : A.IsHermitian) (k : ℕ) :
    tr (schur k (shift t A) (shift t A) (t • (1 : Mat ι))) = t^k * energy A A 0 := by
  have hp : (t • (1 : Mat ι)) ^ k = t ^ k • (1 : Mat ι) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ih, smul_mul_assoc, one_mul, smul_smul, pow_succ]
  have h : t • (1 : Mat ι) - shift t A = -A := by unfold shift; abel
  simp only [schur, sub_self, zero_mul, mul_zero, zero_add, hp, h, neg_mul_neg, energy,
    sub_zero, zero_sub, conjTranspose_neg, a.eq, conjTranspose_zero, smul_mul_assoc, one_mul,
    neg_mul, mul_neg, neg_neg, tr_real, tr_add, tr]
  simp only [trace_zero, Complex.zero_re, trace_smul, Complex.smul_re, smul_eq_mul]
  ring

end
end TraceSchur
