import Finch.Average
import Mathlib.Tactic.FieldSimp

namespace Finch

noncomputable section

variable {q h i j r t : ℕ} {a : ℕ → ℕ}

theorem Cascade.tail_add (c : Cascade q a) (r i j : ℕ) :
    tail a r (i+j) ≤ tail a r i + tail a r j := by
  have he := c.window (x := 2^r-(i+j)) (y := 2^r-i) (t := j)
    (r := r) (Nat.sub_le _ _) (by omega)
  unfold tail at *
  omega

theorem Cascade.tail_mul (c : Cascade q a) (r k h : ℕ) :
    tail a r (k*h) ≤ k*tail a r h := by
  induction k with
  | zero => simp [tail]
  | succ k ih =>
    rw [Nat.succ_mul,Nat.succ_mul]
    exact (c.tail_add _ _ _).trans (Nat.add_le_add_right ih _)

theorem Cascade.quadratic (c : Cascade q a) (r i : ℕ) (hh : 0 < h) :
    (tail a r i:ℝ) ≤ tail a r h*(1+(i:ℝ)^2/(h:ℝ)^2) := by
  rcases Nat.le_total i h with hi | hi
  · have he : tail a r i ≤ tail a r h := c.tail_mono hi
    have hu : (1:ℝ) ≤ 1 + (i:ℝ)^2/(h:ℝ)^2 := le_add_of_nonneg_right (by positivity)
    exact le_trans (by exact_mod_cast he) (le_mul_of_one_le_right (by positivity) hu)
  have he : i ≤ (i/h+1)*h := by
    rw [Nat.add_mul,one_mul]
    have := Nat.mod_add_div i h
    rw [Nat.mul_comm h] at this
    have := Nat.mod_lt i hh
    omega
  have hk : i/h*h^2 ≤ i^2 := by
    rw [sq,sq,←Nat.mul_assoc]
    exact Nat.mul_le_mul (Nat.div_mul_le_self i h) hi
  have hl : ((i/h:ℕ):ℝ) ≤ (i:ℝ)^2/(h:ℝ)^2 := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast hk
  have hu := (c.tail_mono (r := r) he).trans (c.tail_mul _ _ _)
  rw [Nat.mul_comm (i/h+1)] at hu
  refine le_trans (b := (tail a r h:ℝ)*(((i/h:ℕ):ℝ)+1)) (by exact_mod_cast hu) ?_
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem Cascade.nearby (c : Cascade q a) (r i t : ℕ) (hh : 0 < h) :
    (tail a r (i-t):ℝ) ≤ tail a r h*(1+((i:ℝ)-t)^2/(h:ℝ)^2) := by
  rcases Nat.le_total t i with hi | hi
  · have he := c.quadratic r (i-t) hh
    rwa [Nat.cast_sub hi] at he
  · rw [Nat.sub_eq_zero_of_le hi,show tail a r 0 = 0 by simp [tail],Nat.cast_zero]
    positivity

end
end Finch
