import Finch.Recurrence
import Mathlib.Tactic.Positivity

namespace Finch

noncomputable section

/-- Normalized integer totals for the toothpick process. -/
def B (n : ℕ) := 3*T n / 2

@[simp] theorem B_zero : B 0 = 0 := by simp [B]
@[simp] theorem B_one : B 1 = 1 := by simp [B]

theorem B_mono : Monotone B := by
  intro i j h
  have := T_mono h
  unfold B
  omega

theorem toothpick_profile {n : ℕ} (hn : 0 < n) :
    3*T n = 2*B n + 1 := by
  unfold B T
  rw [sites_card, if_pos (by omega : 1 ≤ (n:ℤ))]
  split <;> omega

theorem B_pow (r : ℕ) : B (2^r) = 4^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h := T_double r
    have := toothpick_profile (n := 2^r) (by positivity)
    have := toothpick_profile (n := 2^(r+1)) (by positivity)
    rw [pow_succ' 4]
    omega

theorem B_block {r j : ℕ} (ho : 0 < j) (hj : j < 2^r) :
    B (2^r+j) = 4^r + 2*B j + B (j+1) := by
  have hh : T (2^r+j)+1 = T (2^r) + 2*T j + T (j+1) := by
    cases r with
    | zero => rw [pow_zero] at hj; omega
    | succ r => rw [T_recur hj.le,min_eq_left (by omega)]
  have he := toothpick_profile (n := 2^r) (by positivity)
  rw [B_pow] at he
  have := toothpick_profile ho
  have := toothpick_profile (n := j+1) (by omega)
  have := toothpick_profile (n := 2^r+j) (by omega)
  omega

end
end Finch
