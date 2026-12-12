import Finch.Square

namespace Finch

noncomputable section

/-- Integer profile of the unshifted digital cascade. -/
def A (n : ℕ) := (3*U n + 1)/4

@[simp] theorem U_zero : U 0 = 0 := rfl
@[simp] theorem U_one : U 1 = 1 := square.count_one
@[simp] theorem A_zero : A 0 = 0 := rfl
@[simp] theorem A_one : A 1 = 1 := by simp [A]

theorem U_even {n : ℕ} (h : 0 < n) : U (2*n) = 4*U n + 1 := by
  unfold U
  rw [square.count_even h, square_degree, Nat.mul_comm]

theorem U_odd {n : ℕ} (h : 0 < n) : U (2*n+1) = 3*U n + U (n+1) + 1 := by
  unfold U
  have hh := square.count_odd h
  rw [square_degree] at hh
  omega

theorem profile {n : ℕ} (h : 0 < n) : 4*A n = 3*U n+1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    unfold A
    by_cases hn : n ≤ 1
    · rw [show n = 1 by omega,U_one]
    rcases Nat.mod_two_eq_zero_or_one n with he | ho
    · rw [show n = 2*(n/2) by omega,U_even (by omega)]
      omega
    · have h₁ := ih (n/2) (by omega) (by omega)
      have h₂ := ih (n/2+1) (by omega) (by omega)
      rw [show n = 2*(n/2)+1 by omega,U_odd (by omega)]
      omega

theorem A_mono : Monotone A := by
  intro m n h
  have hu : U m ≤ U n := square.count_mono h
  unfold A
  omega

theorem A_even (n : ℕ) : A (2*n) = 4*A n := by
  by_cases hn : 0 < n
  · have hh := profile (n := 2*n) (by omega)
    rw [U_even hn] at hh
    have := profile hn
    omega
  · simp [show n = 0 by omega]

theorem A_odd (n : ℕ) : A (2*n+1) = 3*A n + A (n+1) := by
  by_cases hn : 0 < n
  · have hh := profile (n := 2*n+1) (by omega)
    rw [U_odd hn] at hh
    have := profile hn
    have := profile (n := n+1) (by omega)
    omega
  · simp [show n = 0 by omega]

theorem A_scale (r n : ℕ) : A (2^r*n) = 4^r*A n := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ',pow_succ',Nat.mul_assoc,A_even,ih,Nat.mul_assoc]

theorem A_pow (r : ℕ) : A (2^r) = 4^r := by simpa using A_scale r 1

end
end Finch
