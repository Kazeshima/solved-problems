import SmallCoupling.Band

/-! First-order preservation of dimension under a bounded change of variables. -/

noncomputable section
namespace SmallCoupling

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]


open Filter Topology ContinuousLinearMap

omit [CompleteSpace V]

theorem near_zero (c : ℝ) :
    ∀ᶠ g : ℝ in 𝓝[≠] 0, |g| * c ≤ 1/2 := by
  have t : Continuous (fun g : ℝ => |g| * c) := by fun_prop
  exact eventually_nhdsWithin_of_eventually_nhds
    ((t.continuousAt.eventually (gt_mem_nhds (by norm_num : |(0:ℝ)| * c < 1/2))).mono
      fun _ h => le_of_lt h)

theorem half_bound {b : Op V} {g : ℝ} (h : |g| * ‖b‖ ≤ 1/2) (v : V) :
    ‖v‖ ≤ 2 * ‖(1 - g • b) v‖ := by
  have d : ‖g • b v‖ ≤ 1/2 * ‖v‖ := by
    rw [norm_smul g, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (b.le_opNorm _) (abs_nonneg _)).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h (norm_nonneg _))
  have a := norm_add_le (v - g • b v) (g • b v)
  rw [sub_add_cancel] at a
  rw [sub_apply,one_apply,smul_apply]
  linarith

theorem near_inj {b : Op V} {g : ℝ} (h : |g| * ‖b‖ ≤ 1/2) :
    Function.Injective (1 - g • b : Op V) := by
  intro u v e
  have d := half_bound h (u-v)
  rw [map_sub,e,sub_self,norm_zero,mul_zero] at d
  exact sub_eq_zero.mp (norm_le_zero_iff.mp d)

theorem half_plus {b : Op V} {g : ℝ} (h : |g| * ‖b‖ ≤ 1/2) (v : V) :
    ‖v‖ ≤ 2 * ‖(1 + g • b) v‖ := by
  simpa only [smul_neg,sub_neg_eq_add] using
    half_bound (b := -b) (g := g) (by rwa [norm_neg]) v

theorem lin_le {a b : Op V} {g : ℝ} (h : |g| ≤ 1) (v : V) :
    ‖(g • a + g^2 • b) v‖ ≤ |g| * (‖a‖+‖b‖) * ‖v‖ := by
  rw [add_apply,smul_apply,smul_apply]
  apply (norm_add_le _ _).trans
  rw [norm_smul g (a v), norm_smul (g^2) (b v), Real.norm_eq_abs, Real.norm_eq_abs, abs_pow,
    mul_add, add_mul, mul_assoc, mul_assoc]
  apply add_le_add (mul_le_mul_of_nonneg_left (a.le_opNorm _) (abs_nonneg _))
  exact mul_le_mul (show |g|^2 ≤ |g| by nlinarith [abs_nonneg g]) (b.le_opNorm _) (norm_nonneg _) (abs_nonneg _)

end SmallCoupling
