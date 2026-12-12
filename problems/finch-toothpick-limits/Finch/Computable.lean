import Finch.Rounding
import Finch.Limits

namespace Finch

noncomputable section

open Filter Topology

theorem grid_interval {r n : ℕ} (hn : Winner 0 r n) :
    scaled A n * (2^r:ℝ)^2/(2^r+1)^2 ≤ digitalMin ∧
    digitalMin ≤ scaled A n ∧ scaled A n ≤ 1 := by
  refine ⟨le_digitalMin ?_,digitalMin_le hn.1.pos,?_⟩
  · intro m hm
    have hh : (A n:ℝ)*m^2*(2^r:ℝ)^2 ≤ (A m:ℝ)*n^2*(2^r+1:ℝ)^2 := by
      exact_mod_cast grid_approximation hn hm
    have hp := hn.1.pos
    unfold scaled
    rw [div_mul_eq_mul_div,div_div,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  · have hh : Cell r 1 (2^r) := cell_bounds.mpr
      ⟨le_rfl,pow_lt_pow_right₀ (by decide : 1 < (2:ℕ)) (by omega)⟩
    have he := hn.2 _ hh
    unfold Wins at he
    rw [cost_A,cost_A,Nat.mul_assoc,Nat.mul_assoc,
      Nat.mul_le_mul_left_iff (by decide : 0 < 4),A_pow] at he
    have hp := hn.1.pos
    have hs : (A n:ℝ)*(2^r:ℝ)^2 ≤ 4^r*(n:ℝ)^2 := by exact_mod_cast he
    rw [←pow_mul,Nat.mul_comm,pow_mul,show (2:ℝ)^2 = 4 by norm_num,mul_comm (4^r)] at hs
    unfold scaled
    rw [div_le_one (by positivity)]
    exact le_of_mul_le_mul_right hs (by positivity)

/-- The finite list search has a certified uniform precision for every
binary grid. Only natural-number computation is required for its endpoints. -/
theorem effective {r n : ℕ} (hn : n ∈ gridSearch 0 r) :
    0 ≤ scaled A n - digitalMin ∧ scaled A n - digitalMin ≤ 1/(2:ℝ)^r := by
  obtain ⟨hl,hu,hh⟩ := grid_interval ((gridSearch_spec (by decide : 0 ≤ 1)).mp hn)
  refine ⟨sub_nonneg.mpr hu,?_⟩
  apply le_trans (sub_le_sub_left hl _)
  rw [sub_div' (by positivity),div_le_div_iff₀ (by positivity) (by positivity),pow_succ 2 r]
  have h : 0 < (2:ℝ)^r := by positivity
  have he := mul_le_mul_of_nonneg_right hh (show 0 ≤ (2:ℝ)^r*(4*2^r+1) by positivity)
  linarith

end
end Finch
