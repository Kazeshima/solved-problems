import Finch.Blocks
import Mathlib.Tactic.Ring

namespace Finch

/-- A binary prefix of all arguments has labels `p`, `A p`, `weight p`.
Accept the whole prefix if its lower bound suffices, otherwise split it. -/
def cut (m l : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, p, a, _ => decide (3*m*(p+1)^2 ≤ 2*l*a)
  | k+1, p, a, w =>
    if 3*m*(p+1)^2 ≤ 2*l*a then true
    else cut m l k (2*p) (4*a) w && cut m l k (2*p+1) (4*a+w) (3*w)

def sample : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (0,1)
  | k+1, p =>
    let (a,w) := sample k (p/2)
    if p%2 = 0 then (4*a,w) else (4*a+w,3*w)

theorem sample_eq {k p : ℕ} (h : p < 2^k) : sample k p = (A p,weight p) := by
  induction k generalizing p with
  | zero =>
    rw [pow_zero] at h
    simp [sample,show p = 0 by omega]
  | succ k ih =>
    rw [pow_succ'] at h
    rw [sample,ih (by omega)]
    rcases Nat.mod_two_eq_zero_or_one p with he | ho
    · simp [he]
      have h₁ := A_even (p/2)
      have h₂ := weight_even (p/2)
      rw [show 2*(p/2) = p by omega] at h₁ h₂
      simp [h₁,h₂]
    · simp [ho]
      have h₁ := A_odd (p/2)
      have h₂ := weight_odd (p/2)
      rw [show 2*(p/2)+1 = p by omega] at h₁ h₂
      rw [A_succ] at h₁
      omega

variable {m l p r n k : ℕ}

theorem prefix_bound (h : 3*m*(p+1)^2 ≤ 2*l*A p)
    (hl : 2^r*p ≤ n) (hu : n ≤ 2^r*(p+1)) :
    3*m*n^2 ≤ 2*l*A n := by
  calc
    _ ≤ 3*m*(2^r*(p+1))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu _)
    _ = 4^r*(3*m*(p+1)^2) := by
      rw [mul_pow,←pow_mul,Nat.mul_comm r,pow_mul,show (2:ℕ)^2 = 4 by decide]
      ring
    _ ≤ 4^r*(2*l*A p) := Nat.mul_le_mul_left _ h
    _ = 2*l*A (2^r*p) := by rw [A_scale]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (A_mono hl)

end Finch
