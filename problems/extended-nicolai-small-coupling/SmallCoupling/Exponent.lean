import SmallCoupling.Thermodynamic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The logarithmic exponent, also along arbitrary paths of ring sizes. -/

noncomputable section
namespace SmallCoupling
open Filter Topology Real

private theorem scale_log {c : ℝ} (hc : 0 < c) :
    Tendsto (fun g : ℝ => log (c*g^4) / log |g|) (𝓝[≠] 0) (𝓝 4) := by
  have t := tendsto_neg_atBot_atTop.comp tendsto_log_nhdsNE_zero
  have u : Tendsto (fun g => -log c / -log g) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_const_nhds.div_atTop t
  have w : Tendsto (fun g => log c / log g + 4) (𝓝[≠] 0) (𝓝 4) := by
    simpa only [neg_div_neg_eq,zero_add] using u.add_const 4
  apply w.congr'
  filter_upwards [show ∀ᶠ g : ℝ in 𝓝[≠] 0, g ≠ 0 from self_mem_nhdsWithin,
    tendsto_log_nhdsNE_zero.eventually (eventually_lt_atBot 0)] with g h k
  rw [log_mul hc.ne' (pow_ne_zero _ h), log_pow, log_abs, add_div, mul_div_cancel_right₀ _ k.ne]
  norm_num

private theorem reverse_log {a b d : ℝ} (h : 0 < a) (j : a ≤ b) (k : d < 0) :
    log b / d ≤ log a / d := by
  simpa only [neg_div_neg_eq] using
    (div_le_div_of_nonneg_right (neg_le_neg (log_le_log h j)) (neg_nonneg.mpr k.le))

theorem log_four {e : ℝ → ℝ}
    (h : ∀ g, g^4 / (10*(|g|+4)^2) ≤ e g ∧ e g ≤ min (g^2) (83000000 * g^4)) :
    Tendsto (fun g => log (e g) / log |g|) (𝓝[≠] 0) (𝓝 4) := by
  have ev : ∀ᶠ g : ℝ in 𝓝[≠] 0, g ≠ 0 ∧ |g| < 1 := by
    refine (show ∀ᶠ g : ℝ in 𝓝[≠] 0, g ≠ 0 from self_mem_nhdsWithin).and ?_
    exact eventually_nhdsWithin_of_eventually_nhds
      (continuous_abs.continuousAt.eventually (gt_mem_nhds (by norm_num : |(0:ℝ)| < 1)))
  apply (scale_log (show (0:ℝ) < 83000000 by norm_num)).squeeze'
      (scale_log (show (0:ℝ) < 1/250 by norm_num))
  · filter_upwards [ev] with g hg
    have d := hg.1
    exact reverse_log (lt_of_lt_of_le (by positivity) (h g).1) (le_min_iff.mp (h g).2).2
      (log_neg (abs_pos.mpr d) hg.2)
  filter_upwards [ev] with g hg
  have d := hg.1
  apply reverse_log (by positivity) _ (log_neg (abs_pos.mpr d) hg.2)
  apply le_trans _ (h g).1
  rw [one_div, inv_mul_eq_div]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (by nlinarith [hg.2,abs_nonneg g])

theorem thermo_exponent :
    Tendsto (fun g => log (thermo g) / log |g|) (𝓝[≠] 0) (𝓝 4) :=
  log_four thermo_bounds

theorem finite_exponent (n : ℝ → ℕ) (h : ∀ g, 2 ≤ n g) :
    Tendsto (fun g => log (perCell g (n g)) / log |g|) (𝓝[≠] 0) (𝓝 4) :=
  log_four (e := fun g => perCell g (n g)) (fun g => cell_bounds g (h g))

end SmallCoupling
