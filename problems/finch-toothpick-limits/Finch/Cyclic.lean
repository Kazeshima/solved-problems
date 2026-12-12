import Finch.Cascade

/-! Any interval of a given length has mass at most that of the final
interval of this length in the same complete binary block. -/

namespace Finch

variable {q x y r : ℕ} {a : ℕ → ℕ}

theorem amplify (hq : 1 ≤ q) (h : x ≤ y) : y+q*x ≤ x+q*y := by
  obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  rw [Nat.succ_mul,Nat.succ_mul]
  have := Nat.mul_le_mul_left p h
  omega

def Wrap (a : ℕ → ℕ) (m : ℕ) := ∀ {x y : ℕ}, x ≤ m → y ≤ m →
    (x+y ≤ m → a x+a y ≤ a (x+y)) ∧
    (m ≤ x+y → a x+a y ≤ a m+a (x+y-m))

theorem Cascade.mixed (c : Cascade q a) (ih : Wrap a (2^r)) (hx : x ≤ 2^r) (hy : y ≤ 2^r) :
    (x+(2^r+y) ≤ 2*2^r → a x+a (2^r+y) ≤ a (x+(2^r+y))) ∧
    (2*2^r ≤ x+(2^r+y) → a x+a (2^r+y) ≤ a (2*2^r)+a (x+(2^r+y)-2*2^r)) := by
  rw [c.block hy,show x+(2^r+y) = 2^r+(x+y) by omega]
  constructor
  · intro h
    have hm : x+y ≤ 2^r := by omega
    rw [c.block hm]
    have ht := Nat.mul_le_mul_left q ((ih hx hy).1 hm)
    have hh := Nat.mul_le_mul_right (a x) c.positive
    rw [one_mul] at hh
    rw [Nat.mul_add] at ht
    omega
  · intro h
    have he := (ih hx hy).2 (by omega)
    have ha := amplify c.positive (c.mono hy)
    rw [show 2^r+(x+y)-2*2^r = x+y-2^r by omega, ← pow_succ',c.pow,pow_succ]
    rw [c.pow] at he ha
    rw [mul_add,mul_one,mul_comm ((q+1)^r) q]
    omega

theorem Cascade.right (c : Cascade q a) (ih : Wrap a (2^r)) (hx : x ≤ 2^r) (hy : y ≤ 2^r) :
    a (2^r+x)+a (2^r+y) ≤ a (2*2^r)+a (x+y) := by
  rw [c.block hx,c.block hy,← pow_succ',c.pow,pow_succ',add_mul,one_mul]
  rcases Nat.le_total (x+y) (2^r) with h | h
  · have hh := Nat.mul_le_mul_left q ((ih hx hy).1 h)
    rw [Nat.mul_add] at hh
    have ha := amplify c.positive (c.mono h)
    rw [c.pow] at ha
    omega
  · have hh := Nat.mul_le_mul_left q ((ih hx hy).2 h)
    rw [Nat.mul_add,Nat.mul_add,c.pow] at hh
    have he := c.block (r := r) (j := x+y-2^r) (by omega)
    rw [show 2^r+(x+y-2^r) = x+y by omega] at he
    omega

end Finch
