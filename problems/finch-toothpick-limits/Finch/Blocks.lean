import Finch.Digital

namespace Finch

noncomputable section

def weight (n : ℕ) := A (n+1)-A n

theorem A_succ (n : ℕ) : A (n+1) = A n + weight n := by
  have hh : A n ≤ A (n+1) := A_mono (by omega)
  unfold weight
  omega

@[simp] theorem weight_zero : weight 0 = 1 := by simp [weight]
@[simp] theorem weight_one : weight 1 = 3 := by
  unfold weight
  rw [show 1+1 = 2*1 by rfl,A_even,A_one]

theorem weight_even (n : ℕ) : weight (2*n) = weight n := by
  unfold weight
  rw [A_even,A_odd]
  omega

theorem weight_odd (n : ℕ) : weight (2*n+1) = 3*weight n := by
  unfold weight
  rw [show 2*n+1+1 = 2*(n+1) by omega,A_even,A_odd]
  omega

theorem A_block {r j : ℕ} (hj : j ≤ 2^r) :
    A (2^r+j) = 4^r+3*A j := by
  induction r generalizing j with
  | zero =>
    rw [pow_zero] at hj
    interval_cases j
    · simp
    · rw [pow_zero,pow_zero,show 1+1 = 2*1 by rfl,A_even,A_one]
  | succ r ih =>
    rw [pow_succ'] at hj
    rw [pow_succ',pow_succ']
    rcases Nat.mod_two_eq_zero_or_one j with he | ho
    · rw [show 2*2^r+j = 2*(2^r+j/2) by omega, A_even, ih (by omega)]
      have hh := A_even (j/2)
      rw [show 2*(j/2) = j by omega] at hh
      omega
    · rw [show 2*2^r+j = 2*(2^r+j/2)+1 by omega, A_odd, Nat.add_assoc,
        ih (by omega),ih (by omega)]
      have hh := A_odd (j/2)
      rw [show 2*(j/2)+1 = j by omega] at hh
      omega

theorem weight_bound {r j : ℕ} (hj : j < 2^r) : weight j ≤ 3^r := by
  induction r generalizing j with
  | zero =>
    rw [pow_zero] at hj
    simp [show j = 0 by omega]
  | succ r ih =>
    rw [pow_succ'] at hj
    have hh := ih (j := j/2) (by omega)
    rw [pow_succ']
    rcases Nat.mod_two_eq_zero_or_one j with he | ho
    · rw [show j = 2*(j/2) by omega,weight_even]
      omega
    · rw [show j = 2*(j/2)+1 by omega,weight_odd]
      omega

end
end Finch
