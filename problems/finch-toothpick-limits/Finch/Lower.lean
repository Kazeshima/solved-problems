import Finch.Cover
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Positivity

namespace Finch

variable {m l p r n k : ℕ}

theorem cut_sound (h : cut m l k p (A p) (weight p) = true)
    (hk : k ≤ r) (hl : 2^r*p ≤ n) (hu : n ≤ 2^r*(p+1)) :
    3*m*n^2 ≤ 2*l*A n := by
  induction k generalizing r p with
  | zero =>
    simp [cut] at h
    exact prefix_bound h hl hu
  | succ k ih =>
    rw [cut] at h
    split at h
    · exact prefix_bound (by assumption) hl hu
    rw [Bool.and_eq_true] at h
    cases r with
    | zero => omega
    | succ r =>
      have he : 2^(r+1)*p = 2^r*(2*p) := by rw [pow_succ,Nat.mul_assoc]
      have he' : 2^(r+1)*(p+1) = 2^r*(2*p+1+1) := by
        rw [pow_succ,Nat.mul_assoc,show 2*(p+1) = 2*p+1+1 by omega]
      rw [he] at hl
      rw [he'] at hu
      rcases le_total n (2^r*(2*p+1)) with hw | hw
      · apply ih (by rw [A_even,weight_even]; exact h.1) (by omega) hl hw
      · apply ih _ (by omega) hw hu
        rw [weight_odd,A_odd,A_succ, show 3*A p+(A p+weight p) = 4*A p+weight p by omega]
        exact h.2

theorem global_lower (h : cut m l k 1 1 3 = true) (hn : 0 < n) :
    3*m*n^2 ≤ 2*l*A n := by
  let r := Nat.log 2 n
  have hl : 2^r ≤ n := Nat.pow_log_le_self _ hn.ne'
  have hu : n ≤ 2^(r+1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  have h₁ : 2^(k+r)*1 ≤ 2^k*n := by
    rw [Nat.mul_one,pow_add]
    exact Nat.mul_le_mul_left _ hl
  have h₂ : 2^k*n ≤ 2^(k+r)*(1+1) := by
    rw [pow_add,Nat.mul_assoc,←pow_succ]
    exact Nat.mul_le_mul_left _ hu
  have hh := cut_sound (m := m) (l := l) (k := k)
    (by simpa using h) (by omega : k ≤ k+r) h₁ h₂
  rw [A_scale,mul_pow,←pow_mul,Nat.mul_comm k,pow_mul,
    show (2:ℕ)^2 = 4 by decide] at hh
  rw [Nat.mul_left_comm,Nat.mul_left_comm (2*l)] at hh
  exact Nat.le_of_mul_le_mul_left hh (by positivity)

end Finch
