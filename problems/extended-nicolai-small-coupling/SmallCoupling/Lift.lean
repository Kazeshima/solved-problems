import SmallCoupling.Compressed

/-! Lifting every cubic boundary killed by U to the U-image of a cubic cycle. -/

noncomputable section
namespace SmallCoupling

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]

open ContinuousLinearMap

namespace Chain

variable {n : ℕ} [NeZero n] (L : Chain n V)

theorem lift_source (x : V) (hx : L.U x = 0) : L.U (star L.U x) = (n:ℝ) • x := by
  have t := DFunLike.congr_fun L.Uac x
  rwa [ac,add_apply,mul_apply,mul_apply,hx,map_zero,add_zero,smul_apply,one_apply] at t

theorem acyclic_U : LinearMap.ker L.U.toLinearMap = LinearMap.range L.U.toLinearMap := by
  ext x
  constructor
  · intro hx
    have d : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne _
    refine ⟨(n:ℝ)⁻¹ • star L.U x,?_⟩
    change L.U _ = _
    rw [L.U.map_smul_of_tower,L.lift_source _ hx,inv_smul_smul₀ d]
  · rintro ⟨v,rfl⟩
    exact nil_apply L.U_nil_op v

theorem lift_boundary (x : V) (v : V) (hv : L.Q₀ v = x) (h : L.U x = 0) :
    ∃ z, L.Q₀ z = 0 ∧ L.U z = x := by
  have t := DFunLike.congr_fun L.cross x
  have a : L.Q₀ x = 0 := by rw [← hv,L.cubic_nil]
  rw [ac,ac,add_apply,mul_apply,mul_apply,a,map_zero,add_zero,neg_apply,add_apply,mul_apply,
    mul_apply,h,map_zero,add_zero] at t
  have y : L.Q₀ (L.S₀ v) = -(L.S₀ x) := by rw [ac_apply L.Q₀S₀,hv]
  have z : L.Q₀ (L.U (L.S₀ v)) = L.U (L.S₀ x) := by
    have b := L.cubic_anti (L.S₀ v)
    rwa [y,map_neg,neg_inj,eq_comm] at b
  have d : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne _
  refine ⟨(n:ℝ)⁻¹ • (star L.U x + L.U (L.S₀ v)),?_,?_⟩
  · rw [L.Q₀.map_smul_of_tower,map_add,t,z,neg_add_cancel,smul_zero]
  · rw [L.U.map_smul_of_tower,map_add,L.lift_source _ h,nil_apply L.U_nil_op,
      add_zero,inv_smul_smul₀ d]

theorem lift_inter :
    (LinearMap.ker L.Q₀.toLinearMap).map L.U.toLinearMap ⊓ LinearMap.range L.Q₀.toLinearMap =
      LinearMap.range L.Q₀.toLinearMap ⊓ LinearMap.ker L.U.toLinearMap := by
  ext x
  constructor
  · rintro ⟨⟨v,_,rfl⟩,h⟩
    exact ⟨h,nil_apply L.U_nil_op v⟩
  · rintro ⟨⟨v,hv⟩,h⟩
    obtain ⟨z,hz,f⟩ := L.lift_boundary x v hv h
    exact ⟨⟨z,hz,f⟩,⟨v,hv⟩⟩

end Chain
end SmallCoupling
