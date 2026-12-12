import StarCover.Row
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Real.Pi.Bounds

/-!
Angle estimates for seven vertices. They use just finite sums and the
facts that at most seven sites carry a positive field initially, and at
most four remain after dropping three fields.
-/

namespace StarCover
noncomputable section
open Real

theorem angle_floor {α : Type*} [Fintype α] [Nonempty α]
    {θ : ℝ} (hθ : 0 ≤ θ) (hlt : θ < π/2)
    (w f : α → ℝ) (hw : ∀ a, 0 < w a) (hf : ∀ a, |f a| ≤ 7*θ)
    (hzero : ∑ a, w a * cos (f a) = 0) : 157/800 ≤ tan θ := by
  by_contra! h
  have ht : 7*θ < π/2 := by linarith only [h,le_tan hθ hlt,pi_gt_three]
  have hpos : ∀ a, 0 < w a * cos (f a) := by
    intro a
    exact mul_pos (hw a) (cos_pos_of_mem_Ioo (abs_lt.mp ((hf a).trans_lt ht)))
  exact (Finset.sum_pos (fun a _ => hpos a) Finset.univ_nonempty).ne' hzero

theorem angle_small {θ : ℝ} (hθ : 0 ≤ θ) (hlt : θ < π/2)
    (h : 8*(tan θ)^2 < 1) : 4*θ < π/2 := by
  nlinarith only [h,le_tan hθ hlt,pi_gt_three,hθ]

theorem four_tan {θ : ℝ} (h : 8*(tan θ)^2 < 1) : tan θ * tan (4*θ) < 2 := by
  have ha : 0 < 1 - (tan θ)^2 := by linarith
  have hb : 0 < 1 - 6*(tan θ)^2 + (tan θ)^4 := by linarith only [h,sq_nonneg ((tan θ)^2)]
  have he : tan θ * tan (4*θ) =
      4*(tan θ)^2*(1-(tan θ)^2) / (1 - 6*(tan θ)^2 + (tan θ)^4) := by
    rw [show 4*θ = 2*(2*θ) by ring, tan_two_mul, tan_two_mul]
    have hc : (1 - (tan θ)^2)^2 - (2*tan θ)^2 ≠ 0 := by
      exact ne_of_gt (by linarith only [hb])
    field_simp
    ring
  rw [he, div_lt_iff₀ hb]
  linarith only [h, sq_nonneg ((tan θ)^2)]

/-- Bound a magnetization directly from a finite spin sum with absolute
phases at most ψ. This removes any need for an infinite-coupling limit. -/
theorem phase_bound {α : Type*} [Fintype α]
    {ψ : ℝ} (hlt : ψ < π/2) (w f σ : α → ℝ) (hw : ∀ a, 0 ≤ w a)
    (hf : ∀ a, |f a| ≤ ψ) (hs : ∀ a, |σ a| ≤ 1)
    (hz : 0 < ∑ a, w a * cos (f a)) :
    (∑ a, w a * (σ a * sin (f a))) / (∑ a, w a * cos (f a)) ≤ tan ψ := by
  rw [div_le_iff₀ hz, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  rw [mul_left_comm (tan ψ)]
  apply mul_le_mul_of_nonneg_left _ (hw a)
  have he := (hf a).trans_lt hlt
  have hp := cos_pos_of_mem_Ioo (abs_lt.mp he)
  have hs' := (abs_nonneg (f a)).trans (hf a)
  have hg : tan |f a| ≤ tan ψ := Real.strictMonoOn_tan.monotoneOn
    ⟨by linarith [pi_pos,abs_nonneg (f a)],he⟩ ⟨by linarith [pi_pos],hlt⟩ (hf a)
  have he' : |sin (f a)| = tan |f a| * cos (f a) := by
    rw [tan_eq_sin_div_cos,cos_abs, div_mul_cancel₀ _ hp.ne']
    have hv := sin_nonneg_of_nonneg_of_le_pi (abs_nonneg (f a)) (by linarith [pi_pos])
    have hu : |sin (f a)| = |sin (abs (f a))| := by
      rcases le_total 0 (f a) with h|h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h,sin_neg,abs_neg]
    exact hu.trans (abs_of_nonneg hv)
  calc
    _ ≤ |σ a * sin (f a)| := le_abs_self _
    _ ≤ 1 * |sin (f a)| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hs a) (abs_nonneg _)
    _ = tan |f a| * cos (f a) := by rw [one_mul, he']
    _ ≤ _ := mul_le_mul_of_nonneg_right hg hp.le

end
end StarCover
