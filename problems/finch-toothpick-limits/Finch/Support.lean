import Finch.Quarter

namespace Finch

/-- The suffix of length k is free, while p fixes the leading bits. -/
def Cell (k p n : ℕ) := 2^k*p ≤ n ∧ n < 2^k*(p+1)

/-- Strict supporting line with slope a/b for the grid profile. -/
def Supported (a b k p n : ℕ) : Prop :=
  ∀ m : ℕ, Cell k p m → m ≠ n → b*A n + a*m < b*A m + a*n

variable {a b k p n m c r : ℕ}

theorem cell_bounds : Cell r 1 n ↔ 2^r ≤ n ∧ n < 2^(r+1) := by
  unfold Cell
  rw [Nat.mul_one,pow_succ]

theorem Cell.pos (h : Cell r 1 n) : 0 < n :=
  lt_of_lt_of_le (by positivity) (cell_bounds.mp h).1

theorem Supported.right (h : Supported a b k p n)
    (hm : Cell k p (n+m)) (ho : 0 < m) (hu : A (n+m) ≤ A n + c*m) : a < b*c := by
  have he := h (n+m) hm (by omega)
  have hh := Nat.mul_le_mul_left b hu
  rw [Nat.mul_add,←Nat.mul_assoc b c m] at hh
  rw [Nat.mul_add a] at he
  exact Nat.lt_of_mul_lt_mul_right (show a*m < b*c*m by omega)

theorem Supported.left (h : Supported a b k p (n+m))
    (hn : Cell k p n) (ho : 0 < m) (hl : A n + c*m ≤ A (n+m)) : b*c < a := by
  have he := h n hn (by omega)
  have hh := Nat.mul_le_mul_left b hl
  rw [Nat.mul_add,←Nat.mul_assoc b c m] at hh
  rw [Nat.mul_add a] at he
  exact Nat.lt_of_mul_lt_mul_right (show b*c*m < a*m by omega)

theorem step_test (hc : Cell (k+2) p n) (h : Supported a b (k+2) p n) :
    (n < 2^(k+1)*(2*p+1) → a < b*threshold p k) ∧
    (2^(k+1)*(2*p+1) ≤ n → b*threshold p k < a) := by
  have h₁ : 2^(k+1)*(2*p+1) = 2^(k+2)*p+2*2^k := by
    rw [pow_succ 2 k,pow_succ 2 (k+1),pow_succ 2 k]
    ring
  have h₂ : 2^(k+2)*(p+1) = 2^(k+2)*p+4*2^k := by
    rw [pow_succ 2 (k+1),pow_succ 2 k]
    ring
  have ho : 0 < (2:ℕ)^k := by positivity
  unfold Cell at hc
  constructor
  · intro hn
    have hh := (quarter (r := k) hc.1 (by omega)).1 (by omega)
    exact h.right ⟨by omega,by omega⟩ ho hh
  · intro hn
    obtain ⟨i,rfl⟩ : ∃ i, n = i+2^k := ⟨n-2^k,by omega⟩
    have hh := (quarter (r := k) (p := p) (n := i) (by omega) (by omega)).2 (by omega)
    exact h.left ⟨by omega,by omega⟩ ho hh

end Finch
