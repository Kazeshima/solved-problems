import Finch.Support

namespace Finch

/-- The suffix length is r+1. The final digit is 1. -/
def greedy (a b : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, p, _ => 2*p+1
  | r+1, p, w =>
    if a < b*(3*w*2^r) then greedy a b r (2*p) w
    else greedy a b r (2*p+1) (3*w)

theorem split_cell (p k n : ℕ) :
    (Cell (k+1) (2*p) n ↔ Cell (k+2) p n ∧ n < 2^(k+1)*(2*p+1)) ∧
    (Cell (k+1) (2*p+1) n ↔ Cell (k+2) p n ∧ 2^(k+1)*(2*p+1) ≤ n) := by
  unfold Cell
  rw [pow_succ 2 (k+1),Nat.mul_assoc,Nat.mul_assoc,
    show 2*(p+1) = 2*p+1+1 by omega]
  have h₁ := Nat.mul_le_mul_left (2^(k+1)) (Nat.le_succ (2*p))
  have h₂ := Nat.mul_le_mul_left (2^(k+1)) (Nat.le_succ (2*p+1))
  simp only [Nat.succ_eq_add_one] at h₁ h₂
  omega

theorem greedy_cell (a b k p w : ℕ) : Cell (k+1) p (greedy a b k p w) := by
  induction k generalizing p w with
  | zero =>
    simp [Cell,greedy]
    omega
  | succ k ih =>
    rw [greedy]
    split
    · exact ((split_cell _ _ _).1.mp (ih _ _)).1
    · exact ((split_cell _ _ _).2.mp (ih _ _)).1

theorem greedy_eq {a b k p n : ℕ} (hc : Cell (k+1) p n)
    (h : Supported a b (k+1) p n) (ho : n%2 = 1) :
    greedy a b k p (weight p) = n := by
  induction k generalizing p with
  | zero =>
    unfold Cell at hc
    change 2*p ≤ n ∧ n < 2*(p+1) at hc
    rw [greedy]
    omega
  | succ k ih =>
    have hh := step_test hc h
    unfold threshold at hh
    rw [greedy]
    rcases lt_or_ge n (2^(k+1)*(2*p+1)) with hl | hr
    · rw [if_pos (hh.1 hl),←weight_even p]
      apply ih ((split_cell _ _ _).1.mpr ⟨hc,hl⟩)
      exact fun m hm => h m ((split_cell _ _ _).1.mp hm).1
    · rw [if_neg (not_lt.mpr (hh.2 hr).le),←weight_odd p]
      apply ih ((split_cell _ _ _).2.mpr ⟨hc,hr⟩)
      exact fun m hm => h m ((split_cell _ _ _).2.mp hm).1

end Finch
