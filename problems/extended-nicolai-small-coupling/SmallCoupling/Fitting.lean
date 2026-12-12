import SmallCoupling.Jordan

/-! A finite-dimensional splitting implemented by solving T⁴ R = T². -/

noncomputable section
namespace SmallCoupling

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]


open Module ContinuousLinearMap

omit [CompleteSpace V] in
theorem lift_to {a b : Op V} [FiniteDimensional ℂ V]
    (h : LinearMap.range a.toLinearMap ≤ LinearMap.range b.toLinearMap) :
    ∃ r : Op V, b*r = a := by
  let f := b.toLinearMap
  let p := a.toLinearMap.codRestrict (LinearMap.range f)
    (fun x => h ⟨x, rfl⟩)
  obtain ⟨t,ht⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  refine ⟨LinearMap.toContinuousLinearMap (t.comp p),?_⟩
  apply ContinuousLinearMap.ext
  intro v
  exact congrArg Subtype.val (DFunLike.congr_fun ht (p v))

namespace Chain

variable {n : ℕ} [NeZero n] (L : Chain n V)
  [FiniteDimensional ℂ V] [Nontrivial V]

theorem same_kernel :
    LinearMap.ker (L.T^4).toLinearMap = LinearMap.ker (L.T^2).toLinearMap := by
  ext w
  rw [LinearMap.mem_ker,LinearMap.mem_ker]
  change (L.T^4) w = 0 ↔ (L.T^2) w = 0
  rw [show L.T^4 = L.T*(L.T*(L.T*L.T)) by simp [pow_succ, mul_assoc],pow_two,
    mul_apply,mul_apply,mul_apply]
  exact ⟨fun h => L.no_third (L.no_third h),fun h => by rw [h,map_zero,map_zero]⟩

theorem same_range :
    LinearMap.range (L.T^4).toLinearMap = LinearMap.range (L.T^2).toLinearMap := by
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨w,rfl⟩
    refine ⟨(L.T^2) w,?_⟩
    change (L.T^2 * L.T^2) w = (L.T^4) w
    rw [← pow_add]
  have h := (L.T^4).toLinearMap.finrank_range_add_finrank_ker
  rw [L.same_kernel] at h
  have t := (L.T^2).toLinearMap.finrank_range_add_finrank_ker
  omega

theorem solve : ∃ r : Op V, L.T^4 * r = L.T^2 :=
  lift_to L.same_range.ge

def partialInverse : Op V := Classical.choose L.solve

theorem partialInverse_spec : L.T^4 * L.partialInverse = L.T^2 :=
  Classical.choose_spec L.solve

def spectralPart := (1:Op V) - L.T^2 * L.partialInverse

theorem null_part : L.T^2 * L.spectralPart = 0 := by
  rw [spectralPart,mul_sub,mul_one,← mul_assoc,← pow_add,L.partialInverse_spec,sub_self]

theorem identity_on_kernel {w : V} (h : (L.T^2) w = 0) : L.spectralPart w = w := by
  have d : L.partialInverse w ∈ LinearMap.ker (L.T^4).toLinearMap := by
    apply LinearMap.mem_ker.mpr
    change (L.T^4 * L.partialInverse) w = 0
    rw [L.partialInverse_spec,h]
  rw [L.same_kernel] at d
  rw [spectralPart, sub_apply, one_apply, mul_apply]
  exact sub_eq_self.mpr (LinearMap.mem_ker.mp d)

end Chain
end SmallCoupling
