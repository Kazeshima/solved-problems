import SmallCoupling.Near

/-! The lowest singular-value band has a fixed order and an explicit multiplicity. -/

noncomputable section
namespace SmallCoupling

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]


open Filter Topology ContinuousLinearMap Module

namespace Chain

variable {n : ℕ} [NeZero n] (L : Chain n V)
  [FiniteDimensional ℂ V] [Nontrivial V]

def slow := finrank ℂ (LinearMap.range L.A.toLinearMap)

theorem many_quartic :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ g : ℝ in 𝓝[≠] 0,
      Many (dirac (L.Q g)) (c*g^2) L.slow := by
  obtain ⟨J,hJ⟩ := gen_inv L.T
  refine ⟨1 + 2*‖L.X*J‖,by positivity,?_⟩
  filter_upwards [near_zero ‖J‖] with g hg
  apply many_via (near_inj hg)
  intro v hv
  rw [L.residue_range] at hv
  have t : L.T v = 0 := LinearMap.mem_ker.mp hv.1
  have d : dirac (L.Q g) ((1-g • J) v) = -(g^2 • (L.X*J) v) := by
    rw [L.pencil_apply,sub_apply,one_apply,smul_apply,map_sub L.T,
      L.T.map_smul_of_tower,hJ v hv.2,t,smul_sub,smul_smul,← pow_two,
      show (0:V) - g • v + (g • v - g^2 • J v) = -(g^2 • J v) by abel,
      map_neg,L.X.map_smul_of_tower,mul_apply]
  rw [d,norm_neg,norm_smul (g^2),Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  have b := ((L.X*J).le_opNorm v).trans
    (mul_le_mul_of_nonneg_left (half_bound hg v) (norm_nonneg _))
  apply (mul_le_mul_of_nonneg_left b (sq_nonneg g)).trans
  nlinarith only [mul_nonneg (sq_nonneg g) (norm_nonneg ((1 - g • J) v))]

theorem few_subquadratic :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ g : ℝ in 𝓝[≠] 0,
      Few (dirac (L.Q g)) (c*|g|) L.slow := by
  let c := 1 + ‖star L.B‖ + ‖star L.C‖
  have hc : 0 < 2*c := by unfold c; positivity
  refine ⟨(2*c)⁻¹, inv_pos.mpr hc,?_⟩
  have t : ∀ᶠ g : ℝ in 𝓝[≠] 0, |g| ≤ 1 := by
    filter_upwards [near_zero 1] with g hg
    linarith
  filter_upwards [near_zero ‖star L.residual‖, t,
    show ∀ᶠ g : ℝ in 𝓝[≠] 0, g ≠ 0 from self_mem_nhdsWithin] with g hg hk hn
  let d := dirac (L.Q g)
  apply few_via (S := LinearMap.range L.A.toLinearMap) (p := L.A*d) (fun v => ⟨d v,rfl⟩)
  intro v hv
  have z : L.A (d v) = 0 := hv
  have eq : (g • star L.B + g^2 • star L.C) (d v) =
      g^2 • (1 + g • star L.residual) v := by
    have e := DFunLike.congr_fun (L.adj_expansion g) v
    rw [mul_apply,expansion,star_add,star_add,star_smul,star_smul,star_trivial g,
      star_trivial (g^2),L.star_A,add_assoc,add_apply,z,zero_add,smul_apply] at e
    exact e
  have a := lin_le (a := star L.B) (b := star L.C) hk (d v)
  rw [eq,norm_smul (g^2),Real.norm_eq_abs,abs_of_nonneg (sq_nonneg g)] at a
  rw [mul_assoc,inv_mul_le_iff₀ hc]
  apply le_of_mul_le_mul_left _ (abs_pos.mpr hn)
  have f := mul_le_mul_of_nonneg_left (half_plus hg v) (sq_nonneg g)
  have r := mul_nonneg (abs_nonneg g) (norm_nonneg (d v))
  change |g| * (|g| * ‖v‖) ≤ |g| * (2*c * ‖d v‖)
  rw [← mul_assoc,← pow_two,sq_abs]
  unfold c
  linarith only [f,a,r]

end Chain
end SmallCoupling
