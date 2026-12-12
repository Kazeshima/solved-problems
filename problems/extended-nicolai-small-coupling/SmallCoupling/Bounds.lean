import SmallCoupling.Laurent

/-! The scaled ground energy as a reciprocal squared operator norm. -/

noncomputable section
namespace SmallCoupling

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]


open Filter Topology ContinuousLinearMap

namespace Chain

variable {n : ℕ} [NeZero n] (L : Chain n V)
  [FiniteDimensional ℂ V] [Nontrivial V]

theorem norm_le_product (g : ℝ) (R : Op V) :
    Real.sqrt (total g n) * ‖R‖ ≤ ‖dirac (L.Q g) * R‖ := by
  let c := Real.sqrt (total g n)
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have t : ‖c • R‖ ≤ ‖dirac (L.Q g) * R‖ := by
    refine opNorm_le_bound _ (norm_nonneg _) fun v => ?_
    apply le_trans _ ((dirac (L.Q g) * R).le_opNorm v)
    rw [smul_apply,norm_smul c,Real.norm_eq_abs,abs_of_nonneg hc,mul_apply]
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [mul_pow, L.identity_energy]
    unfold c
    rw [Real.sq_sqrt (total_range g n).1]
    exact (total_spec L g).lower _
  rwa [norm_smul c R, Real.norm_eq_abs,abs_of_nonneg hc] at t

theorem product_upper (g : ℝ) :
    Real.sqrt (total g n) * ‖L.expansion g‖ ≤ g^2 * (1 + |g| * ‖L.residual‖) := by
  apply (L.norm_le_product g _).trans
  rw [L.expansion_identity,norm_smul (g^2) (1 + g • L.residual),Real.norm_eq_abs (g^2),abs_of_nonneg (sq_nonneg g)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply (norm_add_le _ _).trans
  rw [norm_one,norm_smul g L.residual,Real.norm_eq_abs]

theorem product_lower (g : ℝ) :
    g^2 * (1 - |g| * ‖L.residual‖) ≤ Real.sqrt (total g n) * ‖L.expansion g‖ := by
  obtain ⟨v,hv,h⟩ := (total_spec L g).1
  have t : Real.sqrt (total g n) = ‖dirac (L.Q g) v‖ := by
    rw [← h, ← L.identity_energy, Real.sqrt_sq (norm_nonneg _)]
  rw [t,mul_comm _ ‖L.expansion g‖,← star_norm (L.expansion g)]
  apply le_trans _ ((star (L.expansion g)).le_opNorm _)
  rw [← mul_apply,L.adj_expansion,smul_apply,norm_smul (g^2) ((1 + g • star L.residual) v),Real.norm_eq_abs (g^2),
    abs_of_nonneg (sq_nonneg g),add_apply,one_apply,smul_apply]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have reverse (x y : V) : ‖x‖ - ‖y‖ ≤ ‖x+y‖ := by
    apply sub_le_iff_le_add.mpr
    simpa only [add_sub_cancel_right] using norm_sub_le (x+y) y
  apply le_trans _ (reverse _ _)
  rw [hv, norm_smul g, Real.norm_eq_abs]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left
    (by simpa only [hv,mul_one,star_norm] using (star L.residual).le_opNorm v) (abs_nonneg _)) _

theorem product_limit :
    Tendsto (fun g : ℝ => Real.sqrt (total g n) / g^2 * ‖L.expansion g‖)
      (𝓝[≠] 0) (𝓝 1) := by
  have e : ∀ᶠ g : ℝ in 𝓝[≠] 0, g ≠ 0 := self_mem_nhdsWithin
  have t : Tendsto (fun g : ℝ => |g| * ‖L.residual‖) (𝓝[≠] 0) (𝓝 0) := by
    have d : Continuous (fun g : ℝ => |g| * ‖L.residual‖) := by fun_prop
    simpa using (d.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  have a := t.const_sub 1
  have b := t.const_add 1
  rw [sub_zero] at a
  rw [add_zero] at b
  apply a.squeeze' b
  · filter_upwards [e] with g hg
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < g^2),mul_comm]
    exact L.product_lower g
  filter_upwards [e] with g hg
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < g^2),mul_comm (1+_)]
  exact L.product_upper g

end Chain
end SmallCoupling
