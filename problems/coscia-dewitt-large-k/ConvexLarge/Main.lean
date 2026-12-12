import ConvexLarge.Limits

/-! The leading asymptotic is independent of whether the fixed-k
growth limits are known to exist. -/
namespace ConvexLarge
open Filter Topology ConvexGrowth ConvexPatterns Real

theorem between_rates {f : ℕ → ℝ} (hf : ∀ᶠ k in atTop, rate k ≤ f k ∧ f k ≤ upper k) :
    Tendsto (fun k : ℕ => f k/k) atTop (𝓝 1) := by
  have hp : ∀ᶠ k in atTop, 0 < rate k/(k:ℝ) ∧ rate k/(k:ℝ) ≤ f k/k ∧ f k/k ≤ upper k/k := by
    filter_upwards [hf,eventually_ge_atTop (3:ℕ)] with k h hk
    have hh : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    exact ⟨div_pos (rate_pos hk) hh,div_le_div_of_nonneg_right h.1 hh.le,
      div_le_div_of_nonneg_right h.2 hh.le⟩
  have hl : Tendsto (fun k : ℕ => log (f k/k)) atTop (𝓝 0) := by
    apply tendsto_order.mpr
    constructor
    · intro a ha
      filter_upwards [eventually_lower a ha,hp] with k h hk
      exact h.trans_le (log_le_log hk.1 hk.2.1)
    intro a ha
    filter_upwards [eventually_upper a ha,hp] with k h hk
    exact (log_le_log (hk.1.trans_le hk.2.1) hk.2.2).trans_lt h
  have he := hl.rexp
  rw [exp_zero] at he
  refine he.congr' ?_
  filter_upwards [hp] with k h
  exact exp_log (h.1.trans_le h.2.1)

/-- The lower and upper exponential rates have the same leading term. -/
theorem large_k :
    Tendsto (fun k : ℕ => liminf (rootCount k) atTop / k) atTop (𝓝 1) ∧
    Tendsto (fun k : ℕ => limsup (rootCount k) atTop / k) atTop (𝓝 1) := by
  constructor
  · apply between_rates (f:=rate)
    filter_upwards [eventually_gt_atTop (0:ℕ)] with k hk
    exact ⟨le_rfl,rate_le_upper hk⟩
  apply between_rates (f:=upper)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with k hk
  exact ⟨rate_le_upper hk,le_rfl⟩

theorem growth_constants {c : ℕ → ℝ}
    (hc : ∀ᶠ k in atTop, Tendsto (rootCount k) atTop (𝓝 (c k))) :
    Tendsto (fun k : ℕ => c k/k) atTop (𝓝 1) := by
  refine large_k.1.congr' ?_
  filter_upwards [hc] with k h
  exact congrArg (· / (k:ℝ)) h.liminf_eq

end ConvexLarge
