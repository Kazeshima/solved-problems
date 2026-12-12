import SemiBaxter.Walks

/-!
The response of the two-index tree at (h,k) is (RX)^h C applied
to the monomial of degree k. Here a response includes the empty walk.
-/

noncomputable section
namespace SemiBaxter

open Finset

def ZA (h : ℕ) : Op := (R * X) ^ h
def YA (h : ℕ) : Op := ZA h * C
def answerA (s : Pair) : Op := YA s.1 * X ^ s.2 * e

theorem ZA_step (h : ℕ) : ZA (h + 1) = ZA h * X + t * (YA (h + 1) * X) := by
  unfold YA ZA
  rw [pow_succ]
  calc
    _ = (R * X) ^ h * ((1 + t * (R * X * C)) * X) := by rw [← R_right]
    _ = _ := by
      rw [add_mul 1, one_mul, mul_add, mul_assoc t, t_move]
      simp only [mul_assoc]

theorem ZA_expand (h : ℕ) :
    ZA h = X ^ h + t * ∑ i ∈ range h, YA (i + 1) * X ^ (h - i) := by
  induction h with
  | zero => simp [ZA]
  | succ h ih =>
    rw [ZA_step, ih, add_mul, mul_assoc t, sum_range_succ, mul_add t,
      pow_succ X h, Nat.add_sub_cancel_left, pow_one, ← add_assoc, sum_mul]
    apply congrArg (fun z : Op => X ^ h * X + t * z + t * (YA (h + 1) * X))
    apply sum_congr rfl
    intro i hi
    rw [mul_assoc, ← pow_succ, show h + 1 - i = h - i + 1 by
      have := mem_range.mp hi
      omega]

theorem YA_step (h : ℕ) : YA h = ZA h + t * (YA (h + 1) * (1 + K)) := by
  unfold YA ZA
  rw [pow_succ]
  calc
    (R * X) ^ h * C = (R * X) ^ h * (1 + t * (R * X * C * (1 + K))) :=
      congrArg ((R * X) ^ h * ·) C_right
    _ = _ := by
      rw [mul_add, mul_one, t_move]
      simp only [mul_assoc]

theorem XA_tail (Y : Op) (k : ℕ) :
    Y * (1 + K) * X ^ k * e = ∑ i ∈ range (k + 1), Y * X ^ i * e := by
  rw [sum_range_succ, mul_assoc Y, mul_assoc Y, add_mul, one_mul, add_mul,
    K, column_eq, mul_add, ← mul_assoc Y, ← mul_assoc Y,
    mul_sum, sum_mul, add_comm]

theorem XA_head (h k : ℕ) :
    ZA h * X ^ k * e = X ^ (h + k) * e +
      t * ∑ i ∈ range h, YA (i + 1) * X ^ (k + (h - i)) * e := by
  rw [ZA_expand, add_mul, add_mul, mul_assoc t, mul_assoc t, sum_mul, sum_mul,
    pow_add]
  apply congrArg (fun z : Op => X ^ h * X ^ k * e + t * z)
  apply sum_congr rfl
  intro i _
  rw [mul_assoc (YA _), ← pow_add, add_comm (h - i)]

theorem answerA_rule (s : Pair) :
    answerA s = X ^ sizeA s * e + t * ((nextA s).map answerA).sum := by
  rcases s with ⟨h,k⟩
  simp only [answerA, sizeA, nextA, List.map_append, List.map_map,
    Function.comp_def, List.sum_append, List.map_reverse, List.sum_reverse,
    range_op]
  rw [YA_step, add_mul, add_mul, XA_head, mul_assoc t, mul_assoc t, XA_tail,
    mul_add t, add_assoc]

theorem pair_walk (n : ℕ) : walk nextA sizeA n (0,0) = output n (C * e) := by
  rw [solution nextA sizeA answerA answerA_rule]
  simp [answerA, YA, ZA]

end SemiBaxter
