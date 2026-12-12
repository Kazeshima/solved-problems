import MirrorSchur.FourCont

/-! A negative endpoint in dimension four. -/

open Matrix Finset
open scoped Matrix ComplexOrder

namespace MirrorSchur
noncomputable section
namespace Four
open Filter Topology

theorem limits (c z : ℝ) :
    approaches 4 ((-25 * (-20*(c-1)) * (-10*(c^2+2)*(z-1))) /
        (24 * (48+2*(c-1)^2) * (12*(c^2+2)^2+2*(z-1)^2))) := by
  have ll : (left 0 c z).det.re =
      24 * (48+2*(c-1)^2) * (12*(c^2+2)^2+2*(z-1)^2) := by
    rw [left_zero]
    norm_cast
  have rr : (right 0 c z).det.re = -25 * (-20*(c-1)) * (-10*(c^2+2)*(z-1)) := by
    rw [right_zero]
    norm_cast
  have hl : 0 < (left 0 c z).det.re := by rw [ll]; positivity
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ 0 < (left t c z).det.re :=
    (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from eventually_mem_nhdsWithin).and
      (((cont_l c z).continuousAt (x := (0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds |>.eventually
        (lt_mem_nhds hl))
  refine ⟨fun t => A t c z,fun t => B t c z,fun t => E t c z, ?_, ?_⟩
  · filter_upwards [pos] with t ht
    obtain ⟨a,b,e⟩ := psd ht.1.le c z
    refine ⟨a,b,e,?_,real_inputs t c z⟩
    rw [l_eq]; exact mul_pos (pow_pos ht.1 _) ht.2
  rw [← ll, ← rr]
  have h : Tendsto (fun t => (right t c z).det.re / (left t c z).det.re)
      (𝓝[>] 0) (𝓝 ((right 0 c z).det.re / (left 0 c z).det.re)) :=
    ((cont_r c z).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).div
      ((cont_l c z).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hl.ne'
  refine h.congr' ?_
  filter_upwards [pos] with t ht
  rw [ratio, r_eq, l_eq, mul_div_mul_left _ _ (pow_pos ht.1 15).ne']

theorem negative : approaches 4 (-(K^4)) := by
  let c := 1 + 2 * Real.sqrt 6
  have hs : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have he : c - 1 = 2 * Real.sqrt 6 := add_sub_cancel_left _ _
  have g : (c^2+2) ≠ 0 := by positivity
  have h := limits c (1 + Real.sqrt 6 * (c^2+2))
  rw [he, add_sub_cancel_left] at h
  convert h using 1
  rw [show K^4 = (K^2)^2 by ring, K_sq, mul_pow (2:ℝ), mul_pow (Real.sqrt 6), hs]
  field_simp
  ring_nf
  rw [hs]
  ring

end Four

end
end MirrorSchur
