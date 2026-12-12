import MirrorSchur.Continuity
import MirrorSchur.Approach

/-! Either sign of the extremal cubic ratio in three dimensions. -/

open Matrix Finset
open scoped Matrix ComplexOrder

namespace MirrorSchur
noncomputable section
namespace Three
open Filter Topology

theorem ray_real (c : ℝ) (i : Fin 3) (x : ℝ) : isReal (ray c i x) := by
  have v (j k) : ((V c) j k).im = 0 := by
    fin_cases j <;> fin_cases k <;> simp [V]
  intro j k
  unfold ray
  rw [Matrix.mul_apply, Complex.im_sum]
  apply Finset.sum_eq_zero
  intro l _
  rw [mul_diagonal, conjTranspose_apply, Complex.star_def]
  split <;> simp [Complex.mul_im, v]

theorem limits (c : ℝ) :
    approaches 3 (500*(c-1) / (48*((c-1)^2+24))) := by
  have hl : 0 < ln 0 c := by rw [ln_zero]; positivity
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ 0 < ln t c :=
    (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from eventually_mem_nhdsWithin).and
      (((cont_l c).continuousAt (x := (0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds |>.eventually
        (lt_mem_nhds hl))
  refine ⟨fun _ => A c,fun t => B c t, fun t => E c t, ?_, ?_⟩
  · filter_upwards [pos] with t ht
    refine ⟨?_, ray_psd c 1 ht.1.le, ?_, ?_, ?_, ray_real c 1 t, ?_⟩
    · simpa only [Complex.ofReal_one] using ray_psd c 0 (zero_le_one' ℝ)
    · simpa only [Complex.ofReal_pow] using ray_psd c 2 (sq_nonneg t)
    · rw [l_eq]; exact mul_pos (pow_pos ht.1 _) ht.2
    · change isReal (ray c 0 1)
      rw [← Complex.ofReal_one]
      exact ray_real c 0 1
    · change isReal (ray c 2 ((t:ℂ)^2))
      rw [← Complex.ofReal_pow]
      exact ray_real c 2 (t^2)
  rw [← ln_zero, ← rn_zero]
  have h : Tendsto (fun t => rn t c / ln t c) (𝓝[>] 0) (𝓝 (rn 0 c / ln 0 c)) :=
    ((cont_r c).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).div
      ((cont_l c).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hl.ne'
  refine h.congr' ?_
  filter_upwards [pos] with t ht
  rw [ratio, r_eq, l_eq, mul_div_mul_left _ _ (pow_pos ht.1 7).ne']

theorem K_cube : K^3 = 1000 * Real.sqrt 6 / (48*(24+24)) := by
  rw [pow_succ, K_sq]
  unfold K
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)
  field_simp
  nlinarith

theorem positive : approaches 3 (K^3) := by
  have h := limits (1 + 2 * Real.sqrt 6)
  rw [add_sub_cancel_left, mul_pow, Real.sq_sqrt (by norm_num),
    show (2:ℝ)^2*6 = 24 by norm_num, ← mul_assoc, show (500:ℝ)*2 = 1000 by norm_num,
    ← K_cube] at h
  exact h

theorem negative : approaches 3 (-(K^3)) := by
  have h := limits (1 + -(2 * Real.sqrt 6))
  rw [add_sub_cancel_left, neg_sq, mul_pow, Real.sq_sqrt (by norm_num),
    show (2:ℝ)^2*6 = 24 by norm_num, mul_neg, ← mul_assoc, show (500:ℝ)*2 = 1000 by norm_num,
    neg_div, ← K_cube] at h
  exact h

end Three

end
end MirrorSchur
