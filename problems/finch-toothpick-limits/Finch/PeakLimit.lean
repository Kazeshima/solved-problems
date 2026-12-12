import Finch.RelPeak

namespace Finch

noncomputable section

open Filter Topology

/-- The maximal discrepancy has the same first-order term as the
terminal mass in a window of width floor(r/3). -/
theorem peak_limit :
    Tendsto (fun r : ℕ => (peak r:ℝ)/(tail A r (r/3):ℝ)) atTop (𝓝 1) := by
  have hh := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)).const_mul 3
  rw [mul_zero] at hh
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨k,hk⟩ := (hh.eventually (gt_mem_nhds hε)).exists
  refine eventually_atTop.2 ⟨3*2^(2*k+3),fun r hr => ?_⟩
  rw [Real.dist_eq]
  exact (peak_relative hr).trans_lt hk

end
end Finch
