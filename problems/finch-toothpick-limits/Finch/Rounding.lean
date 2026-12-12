import Finch.Searcher

namespace Finch

theorem grid_round {m : ℕ} (hm : 0 < m) (r : ℕ) :
    ∃ i : ℕ, Cell r 1 i ∧ 2^(Nat.log 2 m)*i ≤ 2^r*m ∧
      2^r*m ≤ 2^(Nat.log 2 m)*(i+1) := by
  let k := Nat.log 2 m
  have hl : 2^k ≤ m := Nat.pow_log_le_self _ hm.ne'
  have hu : m < 2^(k+1) := Nat.lt_pow_succ_log_self (by decide) m
  have hk : 0 < (2:ℕ)^k := by positivity
  let i := 2^r*m/2^k
  have hh : Cell r 1 i := by
    rw [cell_bounds]
    unfold i
    rw [Nat.le_div_iff_mul_le hk,Nat.div_lt_iff_lt_mul hk,pow_succ 2 r,
      Nat.mul_assoc (2^r) 2 (2^k),←pow_succ' 2 k]
    exact ⟨Nat.mul_le_mul_left _ hl,Nat.mul_lt_mul_of_pos_left hu (by positivity)⟩
  refine ⟨i,hh,Nat.mul_div_le _ _,?_⟩
  rw [Nat.mul_comm _ (i+1)]
  exact (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self i) |>.le

theorem grid_approximation {r n : ℕ} (hn : Winner 0 r n) {m : ℕ} (hm : 0 < m) :
    A n*m^2*(2^r)^2 ≤ A m*n^2*(2^r+1)^2 := by
  let k := Nat.log 2 m
  obtain ⟨i,hi,hl,hu⟩ := grid_round hm r
  have h₁ := hn.2 i hi
  unfold Wins at h₁
  rw [cost_A,cost_A,Nat.mul_assoc,Nat.mul_assoc,
    Nat.mul_le_mul_left_iff (by decide : 0 < 4)] at h₁
  have h₂ := A_mono hl
  rw [A_scale,A_scale] at h₂
  have he (t : ℕ) : 4^t = ((2:ℕ)^t)^2 := by
    rw [←pow_mul,Nat.mul_comm,pow_mul,show (2:ℕ)^2 = 4 by decide]
  rw [he,he] at h₂
  have hh : (i+1)*2^r ≤ i*(2^r+1) := by
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_add i,Nat.mul_one]
    exact Nat.add_le_add_left (cell_bounds.mp hi).1 _
  apply Nat.le_of_mul_le_mul_left (c := (2^r)^2) _ (by positivity)
  calc
    _ = A n*(2^r*m)^2*(2^r)^2 := by ring
    _ ≤ A n*(2^k*(i+1))^2*(2^r)^2 := by
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu _))
    _ = A n*(2^k)^2*((i+1)*2^r)^2 := by ring
    _ ≤ A n*(2^k)^2*(i*(2^r+1))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hh _)
    _ = (A n*i^2)*(2^k)^2*(2^r+1)^2 := by ring
    _ ≤ (A i*n^2)*(2^k)^2*(2^r+1)^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h₁)
    _ = ((2^k)^2*A i)*n^2*(2^r+1)^2 := by ring
    _ ≤ ((2^r)^2*A m)*n^2*(2^r+1)^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h₂)
    _ = _ := by ring

end Finch
