import SemiBaxter.Blocks
import SemiBaxter.PairWalk

/-!
The stack starts empty. Z accumulates completed block contributions,
and W handles the choice of a gap after a prescribed number of pops.
-/

noncomputable section
namespace SemiBaxter

open Finset

def Z : Stack → Op
  | [] => R * X
  | k :: s => Z s * block k

def W : Stack → Op
  | [] => Z [] * C
  | k :: s => Z s * S (k + 1) * C + W s * X ^ (k + 1)

def answerB : Stack → Op
  | [] => C * e
  | k :: s => Z s * C * X ^ k * e

theorem Z_step (s : Stack) : Z s = X ^ (mass s + 1) + t * (W s * X) := by
  induction s with
  | nil =>
    rw [W, Z, mass, pow_one]
    nth_rw 1 [R_right]
    rw [add_mul, one_mul, mul_assoc t]
  | cons k s ih =>
    rw [Z, block, mul_add, t_move]
    nth_rw 1 [ih]
    rw [mass, show k + 1 + mass s + 1 = mass s + 1 + (k + 1) by omega,
      pow_add X (mass s + 1) (k + 1), W]
    rw [add_mul, mul_assoc t, add_mul, mul_add t, add_assoc, add_comm (t * _)]
    rw [mul_assoc (W s) X, show X * X ^ (k+1) = X ^ (k+1) * X from (pow_succ' X (k+1)).symm.trans
      (pow_succ X (k+1))]
    simp only [mul_assoc]

theorem W_sum (s : Stack) (d : ℕ) :
    ((picks d s).map answerB).sum = W s * X ^ d * e := by
  induction s generalizing d with
  | nil => simp only [picks, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, answerB, W]
  | cons k s ih =>
    simp only [picks, List.map_append, List.sum_append, List.map_map, List.map_reverse,
      List.sum_reverse, range_op, Function.comp_def, answerB, ih]
    rw [W, add_mul, add_mul]
    have eq1 : (∑ i ∈ range (k + 1), Z (i :: s) * C * X ^ d * e) =
        Z s * S (k + 1) * C * X ^ d * e := by
      rw [← sum_block, mul_sum, sum_mul, sum_mul, sum_mul]
      simp only [Z]
    rw [eq1, add_comm d (k+1), pow_add, ← mul_assoc (W s)]

theorem answerB_rule (s : Stack) :
    answerB s = X ^ mass s * e + t * ((nextB s).map answerB).sum := by
  rw [nextB, W_sum, pow_zero, mul_one]
  cases s with
  | nil =>
    rw [answerB, mass, pow_zero, one_mul, W, Z, ← mul_assoc t, ← R_sub, sub_mul, one_mul,
      add_sub_cancel, Ce]
  | cons k s =>
    rw [answerB, mul_assoc (Z s), mul_assoc (Z s), C_col, mul_add, t_move (Z s)]
    nth_rw 1 [Z_step s]
    rw [W, mass, show k + 1 + mass s = mass s + 1 + k by omega,
      pow_add X (mass s + 1) k, add_mul,
      mul_assoc t, add_mul, mul_add t, add_assoc, add_comm (t * _)]
    simp only [pow_succ' X k, mul_assoc]

theorem stack_walk (n : ℕ) : walk nextB mass n [] = output n (C * e) :=
  solution nextB mass answerB answerB_rule n []

/-- The refined equality for all depths, with multiplicity at every degree. -/
theorem equal_walks (n : ℕ) : walk nextA sizeA n (0,0) = walk nextB mass n [] :=
  (pair_walk n).trans (stack_walk n).symm

end SemiBaxter
