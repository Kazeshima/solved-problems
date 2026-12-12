import ConvexLarge.Uniform

/-! The integer thresholds suffice for the qualitative limits. -/
namespace ConvexLarge
open Filter Topology ConvexGrowth Real

theorem over_nat (a : ℝ) : Tendsto (fun n : ℕ => a/n) atTop (𝓝 0) :=
  tendsto_natCast_atTop_atTop.const_div_atTop a

theorem eventually_lower (a : ℝ) (ha : a < 0) :
    ∀ᶠ k : ℕ in atTop, a < log (rate k/k) := by
  obtain ⟨t,ht,hs⟩ := ((eventually_ge_atTop (2:ℕ)).and
    ((over_nat 23).eventually (gt_mem_nhds (neg_pos.mpr ha)))).exists
  have hh : ∀ᶠ k : ℕ in atTop, 48*(t:ℝ)^4*log t ≤ k :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [hh,eventually_ge_atTop (3:ℕ)] with k hb hk
  apply lt_of_lt_of_le _ (lower_scale ht hk hb)
  change 23/(t:ℝ) < -a at hs
  linarith

theorem eventually_upper (a : ℝ) (ha : 0 < a) :
    ∀ᶠ k : ℕ in atTop, log (upper k/k) < a := by
  obtain ⟨t,ht,hs⟩ := ((eventually_ge_atTop (2:ℕ)).and
    ((over_nat 14).eventually (gt_mem_nhds ha))).exists
  have hh : ∀ᶠ k : ℕ in atTop, (t:ℝ)^2*log t ≤ k :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [hh,eventually_ge_atTop (3:ℕ)] with k hb hk
  exact (upper_scale ht hk hb).trans_lt hs

end ConvexLarge
