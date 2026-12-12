import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A purely integer estimate for sparse positional records.
This suffices for arbitrary precision, with no use of Stirling's formula. -/
namespace ConvexGrowth

variable {m q n C d r N : ℕ}

theorem power_gap (q m : ℕ) :
    (q+1)^(m+1) ≤ q^(m+1) + (m+1)*(q+1)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := Nat.mul_le_mul_right (q+1) ih
    have hu := Nat.pow_le_pow_left (show q ≤ q+1 by omega) (m+1)
    rw [pow_succ (q+1) (m+1),pow_succ q (m+1)]
    simp only [pow_succ] at *
    nlinarith

theorem small_ratio (hq : 2*m ≤ q) :
    (q+1)^m ≤ 2*q^m := by
  cases m with
  | zero => simp
  | succ m =>
    have hl := Nat.mul_le_mul_right ((q+1)^m) hq
    have hh := power_gap q m
    rw [pow_succ] at hh ⊢
    linarith only [hl,hh,Nat.zero_le ((q+1)^m)]

theorem choose_weight (N q d : ℕ) :
    N.choose d * q^N ≤ (q+1)^N * q^d := by
  by_cases hd : d ≤ N
  · have hs := Finset.single_le_sum (f:=fun i => (1:ℕ)^i * q^(N-i) * N.choose i)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega : d < N+1))
    have hh : N.choose d * q^(N-d) ≤ (q+1)^N := by
      rw [Nat.add_comm q 1,add_pow,Nat.mul_comm]
      simpa only [one_pow,one_mul,Nat.cast_id] using hs
    have := Nat.mul_le_mul_right (q^d) hh
    rwa [Nat.mul_assoc,← pow_add,Nat.sub_add_cancel hd] at this
  · simp [Nat.choose_eq_zero_of_lt (by omega : N < d)]

theorem sparse_bytes (hq : 2*(2*r*C+1) ≤ q)
    (hd : q*(2*r)*d ≤ n) (hN : N ≤ C*n) :
    (N.choose d)^r ≤ 2^n := by
  have hp : q > 0 := by omega
  have hh := Nat.pow_le_pow_left (choose_weight (C*n) q d) (2*r)
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul] at hh
  have h₁ : (q+1)^(C*n*(2*r)) ≤ 2^n * q^(C*n*(2*r)) := by
    rw [show C*n*(2*r) = 2*r*C*n by ring, pow_mul (q+1) _ n,pow_mul q _ n,← mul_pow]
    exact Nat.pow_le_pow_left (small_ratio (by omega)) _
  have h₂ : q^(d*(2*r)) ≤ 2^n := by
    apply le_trans (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=q)).le _)
    rw [← pow_mul,show q*(d*(2*r))=q*(2*r)*d by ring]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) hd
  apply le_trans (Nat.pow_le_pow_left (Nat.choose_le_choose d hN) _)
  apply (pow_le_pow_iff_left₀ (by omega) (by omega) (by decide : (2:ℕ) ≠ 0)).mp
  rw [← pow_mul,Nat.mul_comm r]
  apply le_of_mul_le_mul_right _ (pow_pos hp (C*n*(2*r)))
  exact hh.trans ((Nat.mul_le_mul h₁ h₂).trans (by ring_nf; omega))

end ConvexGrowth
