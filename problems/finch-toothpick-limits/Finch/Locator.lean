import Finch.Lower
import Mathlib.Tactic.Linarith

namespace Finch

/-- Prefix cylinders with small possible objective value are covered by
a single rational interval. The parameter f is the prefix denominator. -/
def safe (m l t d f p a : ℕ) : Prop :=
  m*(p+1)^2 ≤ l*a ∨ t*f ≤ p*d ∧ (p+1)*d ≤ (t+1)*f

instance (m l t d f p a : ℕ) : Decidable (safe m l t d f p a) := by
  unfold safe
  infer_instance

def locate (m l t d : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, f, p, a, _ => decide (safe m l t d f p a)
  | k+1, f, p, a, w =>
    if safe m l t d f p a then true
    else locate m l t d k (2*f) (2*p) (4*a) w &&
      locate m l t d k (2*f) (2*p+1) (4*a+w) (3*w)

variable {m l t d k f p r n : ℕ}

theorem safe_sound (hs : safe m l t d f p (A p))
    (hl : 2^r*p ≤ n) (hu : n ≤ 2^r*(p+1)) (h : l*A n < m*n^2) :
    t*(2^r*f) ≤ n*d ∧ n*d ≤ (t+1)*(2^r*f) := by
  rcases hs with he | ⟨ha,hb⟩
  · have hh : 3*(2*m)*(p+1)^2 ≤ 2*(3*l)*A p := by
      nlinarith only [he]
    have hi := prefix_bound hh hl hu
    nlinarith only [hi,h]
  · have h₁ := Nat.mul_le_mul_left (2^r) ha
    have h₂ := Nat.mul_le_mul_left (2^r) hb
    constructor
    · nlinarith only [h₁,Nat.mul_le_mul_right d hl]
    · nlinarith only [h₂,Nat.mul_le_mul_right d hu]

theorem locate_sound (h : locate m l t d k f p (A p) (weight p) = true)
    (hk : k ≤ r) (hl : 2^r*p ≤ n) (hu : n ≤ 2^r*(p+1)) (he : l*A n < m*n^2) :
    t*(2^r*f) ≤ n*d ∧ n*d ≤ (t+1)*(2^r*f) := by
  induction k generalizing r f p with
  | zero =>
    rw [locate,decide_eq_true_eq] at h
    exact safe_sound h hl hu he
  | succ k ih =>
    rw [locate] at h
    split at h
    · exact safe_sound (by assumption) hl hu he
    rw [Bool.and_eq_true] at h
    cases r with
    | zero => omega
    | succ r =>
      rw [pow_succ 2 r,Nat.mul_assoc] at hl
      rw [pow_succ 2 r,Nat.mul_assoc,show 2*(p+1) = 2*p+1+1 by omega] at hu
      rw [pow_succ 2 r,Nat.mul_assoc (2^r) 2 f]
      rcases le_total n (2^r*(2*p+1)) with hw | hw
      · apply ih (by rw [A_even,weight_even]; exact h.1) (by omega) hl hw
      · apply ih _ (by omega) hw hu
        rw [weight_odd,A_odd,A_succ, show 3*A p+(A p+weight p) = 4*A p+weight p by omega]
        exact h.2

end Finch
