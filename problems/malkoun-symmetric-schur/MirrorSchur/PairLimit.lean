import MirrorSchur.Pair

/-! Endpoint of the signed ratio in two dimensions. -/

open Matrix Finset
open scoped Matrix ComplexOrder

namespace MirrorSchur
noncomputable section
namespace Two
open Filter Topology

theorem negative : approaches 2 (-(K^2)) := by
  let l := fun t : ℝ => 24+772*t+96*t^2
  let r := fun t : ℝ => -25+300*t-100*t^2
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
  refine ⟨fun _ => a,fun t => b t,fun _ => 0, ?_, ?_⟩
  · filter_upwards [hp] with t ht
    refine ⟨psd_a,psd_b ht.le,PosSemidef.zero,?_,?_,?_,real_zero⟩
    · rw [l_re]; positivity
    · intro i j; fin_cases i <;> fin_cases j <;> simp [a]
    · intro i j; fin_cases i <;> fin_cases j <;> simp [b]
  have e : -(K^2) = r 0 / l 0 := by rw [K_sq]; norm_num [r,l]
  have hc : ContinuousAt (fun t => r t / l t) 0 :=
    (show Continuous r by unfold r; fun_prop).continuousAt.div
    (show Continuous l by unfold l; fun_prop).continuousAt (by norm_num [l])
  rw [e]
  refine (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [hp] with t ht
  rw [ratio, r_re, l_re, mul_div_mul_left _ _ (pow_pos ht 2).ne']

end Two

end
end MirrorSchur
