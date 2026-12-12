import SmallCoupling.Coefficient

/-! Two equivalent dimensions for the residue of the singular pencil. -/

noncomputable section
namespace SmallCoupling

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]


open Module ContinuousLinearMap

namespace Chain

variable {n : ℕ} [NeZero n] (L : Chain n V)
  [FiniteDimensional ℂ V] [Nontrivial V]

theorem residue_range :
    LinearMap.range L.A.toLinearMap =
      LinearMap.ker L.T.toLinearMap ⊓ LinearMap.range L.T.toLinearMap := by
  ext v
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨LinearMap.mem_ker.mpr (by
      change (L.T * L.A) w = 0
      rw [T,mul_assoc,L.D_A,mul_zero,zero_apply]),⟨-(L.B w),by
        change L.T (-(L.B w)) = L.A w
        rw [map_neg,A,neg_apply,mul_apply]⟩⟩
  rintro ⟨h,w,rfl⟩
  have t : (L.T^2) w = 0 := by
    rw [pow_two]
    exact LinearMap.mem_ker.mp h
  refine ⟨-(L.X w),?_⟩
  change L.A (-(L.X w)) = L.T w
  rw [map_neg,A,neg_apply,neg_neg,mul_apply,B,mul_apply,← mul_apply L.Y L.X,
    L.YX,one_apply,L.identity_on_kernel t]

theorem residue_rank :
    finrank ℂ (LinearMap.range L.A.toLinearMap) +
      finrank ℂ (LinearMap.ker L.T.toLinearMap) = finrank ℂ (LinearMap.ker (L.T^2).toLinearMap) := by
  let R := LinearMap.range L.T.toLinearMap
  let j := L.T.toLinearMap.comp R.subtype
  have d : LinearMap.range j = LinearMap.range (L.T^2).toLinearMap := by
    rw [pow_two]
    ext v
    constructor
    · rintro ⟨⟨x,⟨u,rfl⟩⟩,rfl⟩
      exact ⟨u,rfl⟩
    rintro ⟨u,rfl⟩
    exact ⟨⟨L.T u,⟨u,rfl⟩⟩,rfl⟩
  have e : Submodule.map R.subtype (LinearMap.ker j) = LinearMap.range L.A.toLinearMap := by
    rw [L.residue_range]
    ext v
    constructor
    · rintro ⟨u,h,rfl⟩
      exact ⟨h,u.property⟩
    rintro ⟨h,m⟩
    exact ⟨⟨v,m⟩,h,rfl⟩
  have t := j.finrank_range_add_finrank_ker
  rw [d,(R.equivSubtypeMap (LinearMap.ker j)).finrank_eq,e] at t
  unfold R at t
  have u := L.T.toLinearMap.finrank_range_add_finrank_ker
  have v := (L.T^2).toLinearMap.finrank_range_add_finrank_ker
  omega

end Chain
end SmallCoupling
