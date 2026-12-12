import SemiBaxter.Walks

/-!
Operators for taking some letters from a block. B k is the multiplier
for a whole block, S (k+1) adds the multipliers of its k+1 possible tails.
-/

noncomputable section
namespace SemiBaxter

open Finset

def S : ℕ → Op
  | 0 => 0
  | i + 1 => X * S i + R ^ (i + 1) * X

def block (i : ℕ) : Op := X ^ (i + 1) + t * (S (i + 1) * C * X)

theorem powerR_step (k : ℕ) :
    t * (R ^ (k + 1) * X * C) = (R - 1) * R ^ k := by
  calc
    _ = R ^ k * (t * (R * X * C)) := by
      rw [t_move, pow_succ]
      simp only [mul_assoc]
    _ = _ := by
      rw [← R_sub, sub_mul, mul_sub, mul_one, one_mul, ← pow_succ, ← pow_succ']

theorem S_difference (k : ℕ) :
    S (k + 1) - t * (S (k + 1) * C * X) = X ^ (k + 1) + S k := by
  have term : ∀ i, R ^ (i + 1) * X - t * (R ^ (i + 1) * X * C * X) = R ^ i * X := by
    intro i
    rw [← mul_assoc t, powerR_step, sub_mul, one_mul, ← pow_succ']
    noncomm_ring
  have stepS : ∀ i, S (i + 1) - t * (S (i + 1) * C * X) =
      X * (S i - t * (S i * C * X)) + R ^ i * X := by
    intro i
    rw [S, add_mul, add_mul, mul_add t, add_sub_add_comm, term i, mul_sub X, t_move X]
    simp only [mul_assoc]
  induction k with
  | zero => rw [stepS 0]; simp [S]
  | succ k ih =>
    rw [stepS (k+1), ih, mul_add X, ← pow_succ', add_assoc, ← S]

theorem sum_block (k : ℕ) : ∑ i ∈ range (k + 1), block i = S (k + 1) := by
  suffices hh : ∀ j, ∑ i ∈ range j, block i = S j from hh _
  intro j
  induction j with
  | zero => simp [S]
  | succ j ih =>
    rw [sum_range_succ, ih, block, ← add_assoc, add_comm (S j),
      ← S_difference j, sub_add_cancel]

theorem C_col (k : ℕ) :
    C * X ^ k * e = X ^ k * e + t * (S (k + 1) * C * e) := by
  induction k with
  | zero =>
    rw [pow_zero, mul_one, one_mul, Ce, S, S, mul_zero, zero_add, pow_one,
      ← mul_assoc t, ← R_sub, sub_mul, one_mul, add_sub_cancel]
  | succ k ih =>
    have hd : D * X ^ k * e = t * (R ^ (k + 2) * X * C * e) := by
      rw [D, mul_assoc (R - 1), mul_assoc (R - 1), P, column_eq, ← mul_assoc t,
        powerR_step (k+1), mul_assoc]
    rw [pow_succ' X, ← mul_assoc C, CX, add_mul, add_mul, hd, mul_assoc X C,
      mul_assoc X, ih,
      show S (k+2) = X * S (k+1) + R ^ (k+2) * X from rfl, add_mul, add_mul, mul_add X, t_move X, mul_add t]
    simp only [mul_assoc, add_assoc]

end SemiBaxter
