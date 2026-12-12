import PauliPeriod.Difference
import Mathlib.Tactic.Positivity

/-! A multiplication rule for complementary binary degrees, without any
assumptions on the initial values of the streams. -/

namespace PauliPeriod.Lead

variable {s u : Stream} {a b d : ℕ}

theorem strip (h : Lead s a) (l : d ≤ a) : Lead (diff^[d] s) (a-d) := by
  unfold Lead
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel l]
  exact h

theorem strip_mul (h : Lead u b) (l : b < 2^d) :
    diff^[2^d] (s * u) = (diff^[2^d] s) * u := by
  funext t
  rw [dyadic, Pi.mul_apply, Pi.mul_apply, Pi.mul_apply, dyadic, h.period l, add_mul]

theorem top_mul (h : Lead s (2^d)) (g : Lead u b) (l : b < 2^d) :
    Lead (s * u) (2^d+b) := by
  rw [Nat.add_comm]
  apply g.integrate
  rw [g.strip_mul l, show diff^[2^d] s = 1 from h, one_mul]

theorem complement (a b : ℕ) {r : ℕ}
    (h : Lead s (2^r*a)) (g : Lead u (2^r*b)) (eq : a+b+1 = 2^d) :
    Lead (s * u) (2^r*a+2^r*b) := by
  induction d generalizing a b s u with
  | zero =>
    rw [pow_zero] at eq
    obtain rfl : a = 0 := by omega
    obtain rfl : b = 0 := by omega
    rw [mul_zero] at h g ⊢
    change s = 1 at h
    change u = 1 at g
    rw [h, g, one_mul]
    exact flat
  | succ d ih =>
    rw [pow_succ, mul_two] at eq
    have low (x : ℕ) (l : x < 2^d) : 2^r*x < 2^(r+d) := by
      rw [pow_add]
      exact Nat.mul_lt_mul_of_pos_left l (by positivity)
    have split (x : ℕ) (l : 2^d ≤ x) : 2^r*x = 2^r*(x-2^d)+2^(r+d) := by
      rw [pow_add, ← mul_add, Nat.sub_add_cancel l]
    by_cases l : 2^d ≤ a
    · have l' : b < 2^d := by omega
      have hh := split _ l
      rw [hh] at h ⊢
      have t := h.strip (Nat.le_add_left _ _)
      rw [Nat.add_sub_cancel] at t
      have e := ih (a-2^d) b t g (by omega)
      rw [Nat.add_right_comm]
      exact e.integrate _ (g.strip_mul (low _ l'))
    have r' : 2^d ≤ b := by omega
    have hh := split _ r'
    rw [hh] at g ⊢
    have t := g.strip (Nat.le_add_left _ _)
    rw [Nat.add_sub_cancel] at t
    have e := ih (b-2^d) a t h (by omega)
    rw [mul_comm, Nat.add_comm, Nat.add_right_comm]
    exact e.integrate _ (h.strip_mul (low _ (by omega)))

end PauliPeriod.Lead
