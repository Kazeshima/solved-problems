import SmallCoupling.Bounds

/-! An exact inverse-norm formula for the fourth-order energy coefficient on each finite ring. -/

noncomputable section
namespace SmallCoupling

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]


open Filter Topology

namespace Chain

variable {n : ℕ} [NeZero n] (L : Chain n V)
  [FiniteDimensional ℂ V] [Nontrivial V]

theorem residue_lower (hn : 2 ≤ n) : 1 ≤ Real.sqrt (83000000 * n) * ‖L.A‖ := by
  apply le_of_tendsto_of_tendsto L.product_limit
    (L.limit_expansion.norm.const_mul (Real.sqrt (83000000 * n)))
  filter_upwards [show ∀ᶠ g : ℝ in 𝓝[≠] 0, g ≠ 0 from self_mem_nhdsWithin] with g h
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [div_le_iff₀ (by positivity : 0 < g^2)]
  have t := Real.sqrt_le_sqrt (L.quartic hn g _ (total_spec L g)).2
  rw [Real.sqrt_mul (by positivity : (0:ℝ) ≤ 83000000 * n),
    show g^4 = (g^2)^2 by ring,Real.sqrt_sq (sq_nonneg _)] at t
  exact t

theorem A_ne_zero (hn : 2 ≤ n) : L.A ≠ 0 := by
  intro h
  have d := L.residue_lower hn
  norm_num [h] at d

theorem finite_coefficient (hn : 2 ≤ n) :
    Tendsto (fun g : ℝ => total g n / g^4) (𝓝[≠] 0) (𝓝 (1 / ‖L.A‖^2)) := by
  have p := norm_pos_iff.mpr (L.A_ne_zero hn)
  have f := L.limit_expansion.norm
  have a := L.product_limit.div f p.ne'
  have b : Tendsto (fun g : ℝ => Real.sqrt (total g n) / g^2)
      (𝓝[≠] 0) (𝓝 (1 / ‖L.A‖)) := by
    refine a.congr' ?_
    filter_upwards [f.eventually (lt_mem_nhds p)] with g h
    exact mul_div_cancel_right₀ _ (ne_of_gt h)
  have c := b.pow 2
  rw [div_pow,one_pow] at c
  apply c.congr'
  exact .of_forall fun g => by
    dsimp only
    rw [div_pow, Real.sq_sqrt (total_range g n).1, ← pow_mul]

theorem cell_coefficient (hn : 2 ≤ n) :
    Tendsto (fun g : ℝ => perCell g n / g^4) (𝓝[≠] 0) (𝓝 (1 / (n * ‖L.A‖^2))) := by
  have t := (L.finite_coefficient hn).div_const n
  rw [show 1 / ‖L.A‖^2 / (n:ℝ) = 1 / (n * ‖L.A‖^2) by ring] at t
  apply t.congr'
  exact .of_forall fun g => by dsimp only; rw [perCell,div_right_comm]

end Chain
end SmallCoupling
