import Finch.Limits

namespace Finch

noncomputable section

open Filter Topology

theorem difference {n : ℕ} (hn : 0 < n) :
    4*(B n - A n) + 3 + 3*U n = 6*T n := by
  have := A_le_B n
  have := toothpick_profile hn
  have := profile hn
  omega

theorem ratio_bounds {n : ℕ} (hn : 0 < n) :
    6*(scaled U n - 2*scaled T n)+2 ≤ (U n:ℝ)/T n ∧ (U n:ℝ)/T n ≤ 2 := by
  have h₁ := (A_bounds hn).1
  have h₂ := A_le_B n
  have h₃ := toothpick_profile hn
  have h₄ := profile hn
  have h₅ : (n:ℝ)^2 ≤ 6*T n := by
    exact_mod_cast (show n^2 ≤ 6*T n by omega)
  have ht : 0 < (T n:ℝ) := by exact_mod_cast (show 0 < T n by omega)
  have hu : (U n:ℝ) ≤ 2*T n := by exact_mod_cast (show U n ≤ 2*T n by omega)
  refine ⟨?_,(div_le_iff₀ ht).2 hu⟩
  rw [←le_sub_iff_add_le,div_sub' ht.ne']
  unfold scaled
  have he := mul_le_mul_of_nonpos_left h₅ (sub_nonpos.2 hu)
  field_simp
  rw [div_le_div_iff₀ (by positivity) ht]
  linarith

theorem ratio : Tendsto (fun n => (U n:ℝ)/T n) atTop (𝓝 2) := by
  have hl := (difference_limit.const_mul 6).add_const 2
  rw [mul_zero,zero_add] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · exact eventually_atTop.2 ⟨1,fun n h => (ratio_bounds h).1⟩
  · exact eventually_atTop.2 ⟨1,fun n h => (ratio_bounds h).2⟩

end
end Finch
