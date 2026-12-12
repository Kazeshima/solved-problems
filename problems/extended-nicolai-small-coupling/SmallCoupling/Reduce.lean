import SmallCoupling.Distortion

/-! Projecting a low subspace to the unperturbed kernel preserves its dimension for small coupling. -/

noncomputable section
namespace SmallCoupling

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]

open Module Submodule ContinuousLinearMap

namespace Chain

variable {n : ℕ} [NeZero n] (L : Chain n V)
  [FiniteDimensional ℂ V] {k : ℕ} {r g : ℝ} {c : ℝ}

theorem projection_control (v : V) (h : ‖dirac (L.Q g) v‖ ≤ |g| * r*‖v‖) (hg : g ≠ 0) :
    ‖L.π₀ (L.X v)‖ ≤ r*‖v‖ ∧ ‖L.D v‖ ≤ |g| * (r+‖L.X‖)*‖v‖ := by
  constructor
  · have t := (L.proj_norm (dirac (L.Q g) v)).trans h
    rw [L.pencil,add_apply,smul_apply,map_add,L.proj_D,zero_add,L.π₀.map_smul_of_tower,
      norm_smul g,Real.norm_eq_abs,mul_assoc] at t
    exact le_of_mul_le_mul_left t (abs_pos.mpr hg)
  · have t := norm_sub_le (dirac (L.Q g) v) (g • L.X v)
    rw [L.pencil,add_apply,smul_apply,add_sub_cancel_right] at t
    apply t.trans
    rw [norm_smul g,Real.norm_eq_abs,mul_add,add_mul,mul_assoc |g| ‖L.X‖]
    rw [L.pencil,add_apply,smul_apply] at h
    exact add_le_add h (mul_le_mul_of_nonneg_left (L.X.le_opNorm _) (abs_nonneg _))

theorem to_effective (hr : 0 ≤ r) (h : Many (dirac (L.Q g)) (|g| * r) k)
    (hc : 0 ≤ c) (bd : ∀ v, ‖v - (L.π₀ v:V)‖ ≤ c*‖L.D v‖)
    (gn : g ≠ 0) (hg : |g| * (c*(r+‖L.X‖)) ≤ 1/2) :
    Many L.effective (distorted r (‖L.X‖*(c*(r+‖L.X‖))) (c*(r+‖L.X‖)) g) k := by
  obtain ⟨W,t,f⟩ := h
  let d := c*(r+‖L.X‖)
  have near (v : V) (hv : v ∈ W) : ‖v - (L.π₀ v:V)‖ ≤ |g| * d * ‖v‖ := by
    apply (bd v).trans
    apply (mul_le_mul_of_nonneg_left (L.projection_control v (f v hv) gn).2 hc).trans_eq
    unfold d
    ring
  have e : finrank ℂ (W.map L.π₀.toLinearMap) = k := by
    refine (map_dim _ ?_).trans t
    intro x hx ex
    have b := loss (near x hx)
    change L.π₀ x = 0 at ex
    rw [ex,Submodule.coe_zero,norm_zero] at b
    exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right b (by unfold d; linarith))
  refine ⟨_,e,?_⟩
  rintro _ ⟨v,hv,rfl⟩
  change ‖L.effective (L.π₀ v)‖ ≤ _ * ‖(L.π₀ v:V)‖
  apply distort hr (by positivity) hg (loss (near v hv))
  have a : L.effective (L.π₀ v) = L.π₀ (L.X v) - L.π₀ (L.X (v - (L.π₀ v:V))) := by
    rw [effective_apply,map_sub,map_sub,sub_sub_cancel]
  rw [a,add_mul]
  apply (norm_sub_le _ _).trans
  apply add_le_add (L.projection_control _ (f _ hv) gn).1
  apply (L.proj_norm _).trans
  apply (L.X.le_opNorm _).trans
  exact (mul_le_mul_of_nonneg_left (near _ hv) (norm_nonneg _)).trans_eq (by unfold d; ring)

end Chain
end SmallCoupling
