import Finch.Computable

namespace Finch

noncomputable section

open Filter Topology

/-- No positive finite digital sample attains the infimum. -/
theorem strict_min {n : ℕ} (hn : 0 < n) :
    digitalMin < scaled A n := by
  by_contra! h
  let r := Nat.log 2 n
  have hc : Cell (r+1) 1 (2*n) := by
    have hl : 2^r ≤ n := Nat.pow_log_le_self _ hn.ne'
    have hu : n < 2^(r+1) := Nat.lt_pow_succ_log_self (by decide) _
    rw [cell_bounds,pow_succ' 2 (r+1),pow_succ' 2 r]
    rw [pow_succ'] at hu
    omega
  have hw : Winner 0 (r+1) (2*n) := by
    refine ⟨hc,fun m hm => ?_⟩
    have hh := h.trans (digitalMin_le hm.pos)
    rw [←self_similar 1 n,pow_one] at hh
    unfold scaled at hh
    rw [div_le_div_iff₀ (by positivity) (by exact pow_pos (by exact_mod_cast hm.pos) _)] at hh
    unfold Wins
    rw [cost_A,cost_A,Nat.mul_assoc,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by exact_mod_cast hh)
  have := hw.odd (by omega)
  omega

end
end Finch
