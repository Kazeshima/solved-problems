import SmallCoupling.Lowest

/-! The next band and the modes separated from zero on a fixed ring. -/

noncomputable section
namespace SmallCoupling

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]


open Filter Topology ContinuousLinearMap Module

namespace Chain

variable {n : ℕ} [NeZero n] (L : Chain n V)

def unperturbed := finrank ℂ (LinearMap.ker L.D.toLinearMap)

theorem ker_T : LinearMap.ker L.T.toLinearMap = LinearMap.ker L.D.toLinearMap := by
  ext v
  constructor
  · intro h
    change L.T v = 0 at h
    change L.D v = 0
    rw [← L.XT,mul_apply,h,map_zero]
  intro h
  change L.D v = 0 at h
  change L.T v = 0
  rw [T,mul_apply,h,map_zero]

theorem many_quadratic (g : ℝ) :
    Many (dirac (L.Q g)) ((1 + ‖L.X‖)*|g|) L.unperturbed := by
  refine ⟨LinearMap.ker L.D.toLinearMap,rfl,?_⟩
  intro v hv
  change L.D v = 0 at hv
  rw [L.pencil,add_apply,hv,zero_add,smul_apply,norm_smul g,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (L.X.le_opNorm _) (abs_nonneg _)).trans
    (by nlinarith only [mul_nonneg (abs_nonneg g) (norm_nonneg v)])

variable [FiniteDimensional ℂ V]

theorem few_vanishing :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ g : ℝ in 𝓝[≠] 0,
      Few (dirac (L.Q g)) c L.unperturbed := by
  obtain ⟨J,hJ⟩ := gen_inv L.D
  have hc : 0 < 2*(1+‖J‖) := by positivity
  refine ⟨(2*(1+‖J‖))⁻¹, inv_pos.mpr hc,?_⟩
  filter_upwards [near_zero ‖J * L.X‖] with g hg
  have a : ∀ x, (1 - J*L.D) x ∈ LinearMap.ker L.D.toLinearMap := by
    intro x
    change L.D ((1-J*L.D) x) = 0
    rw [sub_apply,one_apply,mul_apply,map_sub,hJ (L.D x) ⟨x,rfl⟩,sub_self]
  apply few_via a
  intro v hv
  have z : J (L.D v) = v := by
    rw [sub_apply,one_apply,mul_apply] at hv
    exact (sub_eq_zero.mp hv).symm
  have e : (1 + g • (J * L.X)) v = J (dirac (L.Q g) v) := by
    rw [L.pencil,add_apply,one_apply,smul_apply,mul_apply,add_apply,smul_apply,
      map_add,z,J.map_smul_of_tower]
  have h := half_plus hg v
  rw [e] at h
  rw [inv_mul_le_iff₀ hc]
  nlinarith only [h,J.le_opNorm (dirac (L.Q g) v),norm_nonneg (dirac (L.Q g) v)]

theorem positive_floor [Nontrivial V] {g : ℝ} (h : |g| ≤ 1) (v : V) :
    (1/16:ℝ) * g^2 * ‖v‖ ≤ ‖dirac (L.Q g) v‖ := by
  have p : (1:ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have b : 1/256 * g^4 ≤ total g n := by
    obtain ⟨w,hw,a⟩ := (total_spec L g).1
    apply le_trans _ ((L.lower _ _ hw).trans_eq a)
    have d : 10*(|g|+4)^2 ≤ (256:ℝ) := by nlinarith [abs_nonneg g]
    rw [one_div, inv_mul_eq_div]
    exact (div_le_div_of_nonneg_left (by positivity : 0 ≤ g^4)
      (by positivity : 0 < 10*(|g|+4)^2) d).trans (by
        exact div_le_div_of_nonneg_right (le_mul_of_one_le_left (by positivity) p)
          (by positivity))
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [L.identity_energy]
  apply le_trans _ ((total_spec L g).lower _)
  convert mul_le_mul_of_nonneg_right b (sq_nonneg ‖v‖) using 1
  ring

end Chain
end SmallCoupling
