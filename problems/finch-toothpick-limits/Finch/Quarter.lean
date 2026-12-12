import Finch.Prefix

namespace Finch

variable {r n p j : ℕ}

theorem first_half (hj : j < 2*2^r) : A (j+2^r) ≤ A j + 3*4^r := by
  rcases Nat.le_total j (2^r) with hi | hi
  · have hh := A_mono hi
    rw [A_pow] at hh
    rw [add_comm,A_block hi]
    omega
  · obtain ⟨i,hi',rfl⟩ : ∃ i, i ≤ 2^r ∧ j = 2^r+i := ⟨j-2^r,by omega,by omega⟩
    rw [show 2^r+i+2^r = 2^(r+1)+i by rw [pow_succ']; omega,
      A_block (show i ≤ 2^(r+1) by rw [pow_succ']; omega),A_block hi',pow_succ' 4]
    omega

theorem second_half (hl : 2^r ≤ j) (hu : j < 3*2^r) : A j + 3*4^r ≤ A (j+2^r) := by
  by_cases hh : j ≤ 2*2^r
  · obtain ⟨i,hi,rfl⟩ : ∃ i, i ≤ 2^r ∧ j = 2^r+i := ⟨j-2^r,by omega,by omega⟩
    rw [show 2^r+i+2^r = 2^(r+1)+i by rw [pow_succ']; omega,
      A_block (show i ≤ 2^(r+1) by rw [pow_succ']; omega),A_block hi,pow_succ' 4]
    omega
  · obtain ⟨i,hi,rfl⟩ : ∃ i, i ≤ 2^r ∧ j = 2^(r+1)+i :=
      ⟨j-2^(r+1),by rw [pow_succ']; omega,by rw [pow_succ']; omega⟩
    rw [Nat.add_assoc,A_block (show i ≤ 2^(r+1) by rw [pow_succ']; omega),
      A_block (show i+2^r ≤ 2^(r+1) by rw [pow_succ']; omega),
      Nat.add_comm i,A_block hi]
    omega

noncomputable def threshold (p r : ℕ) := 3*weight p*2^r

theorem quarter (hp : 2^(r+2)*p ≤ n) (hu : n < 2^(r+2)*p+3*2^r) :
    (n < 2^(r+2)*p+2*2^r → A (n+2^r) ≤ A n + threshold p r * 2^r) ∧
    (2^(r+2)*p+2^r ≤ n → A n + threshold p r * 2^r ≤ A (n+2^r)) := by
  obtain ⟨i,rfl⟩ : ∃ i, n = 2^(r+2)*p+i := ⟨n-2^(r+2)*p,by omega⟩
  have hh : 2^(r+2) = 4*2^r := by rw [pow_succ',pow_succ']; ring
  have he : threshold p r * 2^r = weight p*(3*4^r) := by
    unfold threshold
    rw [Nat.mul_assoc _ (2^r),←sq,←pow_mul,Nat.mul_comm r,pow_mul,show (2:ℕ)^2 = 4 by decide]
    ring
  rw [Nat.add_assoc _ i, A_append p (r := r+2) (j := i+2^r) (by omega),
    A_append p (r := r+2) (j := i) (by omega),he,Nat.add_assoc (4^(r+2)*A p),
    ←Nat.mul_add]
  constructor
  · intro hl
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (first_half (by omega))) _
  · intro hl
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (second_half (by omega) (by omega))) _

end Finch
