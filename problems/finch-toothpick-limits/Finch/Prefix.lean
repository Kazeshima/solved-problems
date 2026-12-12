import Finch.Blocks
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Finch

theorem A_append (p : ℕ) {r j : ℕ} (hj : j ≤ 2^r) :
    A (2^r*p+j) = 4^r*A p + weight p*A j := by
  induction r generalizing j with
  | zero =>
    rw [pow_zero] at hj
    interval_cases j
    · simp
    · simp [A_succ p]
  | succ r ih =>
    rw [pow_succ'] at hj
    rw [pow_succ',pow_succ' 4,Nat.mul_assoc]
    rcases Nat.mod_two_eq_zero_or_one j with he | ho
    · rw [show 2*(2^r*p)+j = 2*(2^r*p+j/2) by omega,A_even,ih (by omega)]
      have hh := A_even (j/2)
      rw [show 2*(j/2) = j by omega] at hh
      rw [hh]
      ring
    · rw [show 2*(2^r*p)+j = 2*(2^r*p+j/2)+1 by omega,A_odd,Nat.add_assoc,
        ih (by omega),ih (by omega)]
      have hh := A_odd (j/2)
      rw [show 2*(j/2)+1 = j by omega] at hh
      rw [hh]
      ring

theorem weight_power (r : ℕ) : weight (2^r) = 3 := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ',weight_even,ih]

theorem weight_step (n : ℕ) : weight (n+1) ≤ 3*weight n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.mod_two_eq_zero_or_one n with he | ho
    · rw [show n = 2*(n/2) by omega,weight_even,weight_odd]
    · have h := ih (n/2) (by omega)
      rw [show n = 2*(n/2)+1 by omega,weight_odd,
        show 2*(n/2)+1+1 = 2*(n/2+1) by omega,weight_even]
      omega

theorem even_valley (k : ℕ) :
    A (2*(k+1)+1) + A (2*k+1) ≤ 2*A (2*(k+1)) := by
  have hh := weight_step k
  rw [A_succ (2*(k+1)),weight_even,
    show 2*(k+1) = 2*k+1+1 by omega,A_succ (2*k+1),weight_odd]
  omega

end Finch
