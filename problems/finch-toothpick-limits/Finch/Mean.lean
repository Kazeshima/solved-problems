import Finch.Ratio

namespace Finch

noncomputable section

open Filter Topology

/-- The arithmetic mean in OEIS A390468. -/
def mean (n : ℕ) := (U n + T n)/2

theorem mean_spec (n : ℕ) : 2*mean n = U n + T n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [mean]
  have := profile hn
  have := toothpick_profile hn
  unfold mean
  omega

theorem mean_error (n : ℕ) : 3*(mean n-A n) = B n-A n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [mean]
  have := mean_spec n
  have := profile hn
  have := toothpick_profile hn
  omega

theorem mean_pow (r : ℕ) : mean (2^r) = 4^r := by
  have hn : 0 < (2:ℕ)^r := by positivity
  have hh := profile hn
  have ht := toothpick_profile hn
  rw [A_pow] at hh
  rw [B_pow] at ht
  have := mean_spec (2^r)
  omega

theorem mean_limit : Tendsto (fun n => scaled mean n-1*scaled A n) atTop (𝓝 0) := by
  have hh := (U_limit.add T_limit).div_const 2
  rw [zero_add,zero_div] at hh
  apply hh.congr'
  apply Eventually.of_forall
  intro n
  have he : (mean n:ℝ) = ((U n:ℝ)+T n)/2 := by
    have hi : 2*(mean n:ℝ) = U n + (T n:ℝ) := by exact_mod_cast mean_spec n
    linarith
  simp only [scaled,he]
  ring

theorem mean_liminf : liminf (scaled mean) atTop = digitalMin := by
  simpa using scale_liminf (by norm_num) mean_limit

end
end Finch
