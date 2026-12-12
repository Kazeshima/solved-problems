import StateMaximum.LossCriterion

/-!
Two exact geometric-sum estimates. Starting from a geometric sum,
one further summation gives the linearly weighted indicator loss.
-/

open Finset Real StateMaximum.Allocation
noncomputable section

namespace StateMaximum.RandomBlock

theorem exp_sum_bound (u v : ℝ) (T : ℕ) :
    u * (∑ s ∈ range T, exp (u*((s:ℝ)+1) - v)) ≤ exp (u*(T+1) - v) := by
  induction T with
  | zero => simp [exp_nonneg]
  | succ t ih =>
    rw [sum_range_succ,mul_add,Nat.cast_succ,
      show u*((t:ℝ)+1+1)-v = u + (u*(t+1)-v) by ring, exp_add]
    linarith only [ih,mul_le_mul_of_nonneg_right (add_one_le_exp u)
      (exp_nonneg (u*(t+1)-v))]

private theorem loss_rec (a u : ℝ) (t m : ℕ) :
    lossScale t (m+1) a u = lossScale t m a u +
      ∑ i ∈ range (m+1), exp (a*((i:ℝ)+1) - u*(t+1)) := by
  have he : lossScale t m a u =
      ∑ i ∈ range (m+1), ((m-i:ℕ):ℝ) * exp (a*((i:ℝ)+1) - u*(t+1)) := by
    simp [lossScale,sum_range_succ]
  rw [he,← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have hm := mem_range.mp hi
  rw [show m+1-i = (m-i)+1 by omega,Nat.cast_succ]
  ring

theorem loss_sum_bound {a : ℝ} (ha : 0 ≤ a) (u : ℝ) (t m : ℕ) :
    a^2 * lossScale t m a u ≤ exp (a*((m:ℝ)+2) - u*(t+1)) := by
  induction m with
  | zero => simp [lossScale,exp_nonneg]
  | succ m ih =>
    have hv := mul_le_mul_of_nonneg_left (exp_sum_bound a (u*(t+1)) (m+1)) ha
    rw [Nat.cast_succ,show (m:ℝ)+1+1 = m+2 by ring] at hv
    have hu := mul_le_mul_of_nonneg_right (add_one_le_exp a)
      (exp_nonneg (a*((m:ℝ)+2) - u*(t+1)))
    rw [loss_rec,Nat.cast_succ,show a*((m:ℝ)+1+2)-u*(t+1) =
      a + (a*((m:ℝ)+2)-u*(t+1)) by ring,exp_add]
    linarith only [ih,hv,hu]

end StateMaximum.RandomBlock
