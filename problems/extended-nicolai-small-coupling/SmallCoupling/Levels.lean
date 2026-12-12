import SmallCoupling.Product

/-! Each quartic coefficient is the reciprocal square of a singular value of the residue. -/

noncomputable section
namespace SmallCoupling

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]

open Module ContinuousLinearMap Filter Topology

namespace Chain

variable {n : ℕ} [NeZero n] (L : Chain n V)
  [FiniteDimensional ℂ V] [Nontrivial V] {k : ℕ}

/-- The kth ordered energy, with multiplicity and indices starting at one. -/
def level (g : ℝ) (k : ℕ) := (low (dirac (L.Q g)) k)^2

theorem upper_singular (p : 0 < k) (d : k ≤ finrank ℂ V) (g : ℝ) :
    low (dirac (L.Q g)) k * high (L.expansion g) k ≤ g^2 * (1 + |g| * ‖L.residual‖) := by
  apply (low_mul_high_le p d _ _).trans
  rw [L.expansion_identity,norm_smul (g^2) (1 + g • L.residual),
    Real.norm_eq_abs (g^2),abs_of_nonneg (sq_nonneg g)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply (norm_add_le _ _).trans
  rw [norm_one,norm_smul g L.residual,Real.norm_eq_abs]

theorem lower_singular (p : 0 < k) (d : k ≤ finrank ℂ V) (g : ℝ) :
    g^2 * (1 - |g| * ‖L.residual‖) ≤
      low (dirac (L.Q g)) k * high (star (L.expansion g)) k := by
  apply low_mul_high_ge p d
  intro v
  rw [mul_assoc,L.adj_expansion,smul_apply,norm_smul (g^2) ((1 + g • star L.residual) v),
    Real.norm_eq_abs (g^2),abs_of_nonneg (sq_nonneg g),add_apply,one_apply,
    smul_apply,sub_mul,one_mul]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [sub_le_iff_le_add]
  have z := norm_sub_le (v + g • star L.residual v) (g • star L.residual v)
  rw [add_sub_cancel_right,norm_smul g,Real.norm_eq_abs] at z
  apply z.trans
  rw [mul_assoc]
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  simpa only [star_norm] using (star L.residual).le_opNorm v

theorem quartic_singular (p : 0 < k) (d : k ≤ L.slow) :
    Tendsto (fun g : ℝ => low (dirac (L.Q g)) k / g^2) (𝓝[≠] 0) (𝓝 (1 / high L.A k)) := by
  have hp := high_pos L.A p d
  have e := d.trans (Submodule.finrank_le _)
  have f : Tendsto (fun g => high (L.expansion g) k) (𝓝[≠] 0) (𝓝 (high L.A k)) :=
    ((high_continuous p e).tendsto _).comp L.limit_expansion
  have t := L.limit_expansion.star
  rw [L.star_A] at t
  have u : Tendsto (fun g => high (star (L.expansion g)) k) (𝓝[≠] 0) (𝓝 (high L.A k)) :=
    ((high_continuous p e).tendsto _).comp t
  have w : Tendsto (fun g : ℝ => |g| * ‖L.residual‖) (𝓝[≠] 0) (𝓝 0) := by
    have c : Continuous (fun g : ℝ => |g| * ‖L.residual‖) := by fun_prop
    simpa using (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  have a := (w.const_sub 1).div u hp.ne'
  have b := (w.const_add 1).div f hp.ne'
  rw [sub_zero] at a
  rw [add_zero] at b
  have nz : ∀ᶠ g : ℝ in 𝓝[≠] 0, g ≠ 0 := self_mem_nhdsWithin
  apply a.squeeze' b
  · filter_upwards [nz,u.eventually (lt_mem_nhds hp)] with g gn gh
    rw [Pi.div_apply,div_le_div_iff₀ gh (by positivity : 0 < g^2),mul_comm]
    exact L.lower_singular p e g
  filter_upwards [nz,f.eventually (lt_mem_nhds hp)] with g gn gh
  rw [Pi.div_apply,div_le_div_iff₀ (by positivity : 0 < g^2) gh,mul_comm (1+_)]
  exact L.upper_singular p e g

theorem quartic_level (p : 0 < k) (d : k ≤ L.slow) :
    Tendsto (fun g : ℝ => L.level g k / g^4) (𝓝[≠] 0) (𝓝 (1 / high L.A k ^ 2)) := by
  have h := (L.quartic_singular p d).pow 2
  rw [div_pow,one_pow] at h
  apply h.congr'
  exact .of_forall fun _ => by dsimp only [level]; rw [div_pow,← pow_mul]

end Chain
end SmallCoupling
