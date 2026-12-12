import Finch.Objective

namespace Finch

variable {c r n : ℕ}

theorem even_interior {a b k : ℕ} (h : Supported a b r 1 (2*(k+1)))
    (hl : Cell r 1 (2*k+1)) (hu : Cell r 1 (2*(k+1)+1)) : False := by
  have h₁ := h _ hl (by omega)
  have h₂ := h _ hu (by omega)
  have hh := Nat.mul_le_mul_left b (even_valley k)
  nlinarith only [h₁,h₂,hh]

theorem Winner.interior (hc : c ≤ 1) (h : Winner c (r+1) n) :
    2^(r+1) < n := by
  have hh := h.support hc
  rcases (cell_bounds.mp h.1).1.eq_or_lt with he | ho
  · subst n
    have hl : 2 ≤ (2:ℕ)^(r+1) := by
      rw [pow_succ]
      have : 0 < (2:ℕ)^r := by positivity
      omega
    have hu : Cell (r+1) 1 (2^(r+1)+1) := by
      rw [cell_bounds,pow_succ 2 (r+1)]
      omega
    have he : A (2^(r+1)+1) ≤ A (2^(r+1)) + 3*1 := by
      rw [A_succ,weight_power]
    have hi := hh.right hu (by decide : 0 < 1) he
    have hx : 4^(r+1) = ((2:ℕ)^(r+1))^2 := by
      rw [←pow_mul,Nat.mul_comm,pow_mul,show (2:ℕ)^2 = 4 by decide]
    unfold cost at hi
    rw [A_pow,hx] at hi
    have hd : 2*2^(r+1)*3 + 1 ≤ 4*((2:ℕ)^(r+1))^2 := by nlinarith
    omega
  · exact ho

theorem Winner.odd (hc : c ≤ 1) (h : Winner c (r+1) n) : n%2 = 1 := by
  rcases Nat.mod_two_eq_zero_or_one n with he | ho
  · have hl := h.interior hc
    have hu := (cell_bounds.mp h.1).2
    have hp := h.1.pos
    obtain ⟨k,rfl⟩ : ∃ k, n = 2*(k+1) := ⟨n/2-1,by omega⟩
    rw [pow_succ 2 (r+1)] at hu
    have hh := h.support hc
    exact False.elim (even_interior hh (cell_bounds.mpr ⟨by omega,by rw [pow_succ 2 (r+1)]; omega⟩)
      (cell_bounds.mpr ⟨by omega,by rw [pow_succ 2 (r+1)]; omega⟩))
  · exact ho

/-- Price's observed oddness in A260239, including ties. -/
theorem ulam_odd (hn : Cell (r+1) 1 n)
    (h : ∀ m : ℕ, Cell (r+1) 1 m → U n*m^2 ≤ U m*n^2) : n%2 = 1 := by
  apply Winner.odd (by decide : 1 ≤ 1) (r := r)
  refine ⟨hn,fun m hm => ?_⟩
  unfold Wins
  rw [cost_U hn.pos,cost_U hm.pos,Nat.mul_assoc,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (h m hm)

end Finch
