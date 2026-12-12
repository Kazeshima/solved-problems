import SmallCoupling.Residue
import SmallCoupling.Harmonic

/-! The residue range is the harmonic space of the first induced differential. -/

noncomputable section
namespace SmallCoupling

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]

open Module Graded LinearMap Submodule

variable [FiniteDimensional ℂ V]

theorem adj_linear (a : Op V) :
    adjoint a.toLinearMap = (star a).toLinearMap := by
  apply LinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  rw [adjoint_inner_left,ContinuousLinearMap.star_eq_adjoint]
  exact (ContinuousLinearMap.adjoint_inner_left a y x).symm

theorem dirac_linear (a : Op V) :
    (dirac a).toLinearMap = a.toLinearMap + adjoint a.toLinearMap := by
  rw [adj_linear]
  rfl

theorem self_orth {a : Op V} (h : star a = a) :
    (LinearMap.ker a.toLinearMap)ᗮ = LinearMap.range a.toLinearMap := by
  have t := Fracton.ker_adjoint a.toLinearMap
  rw [adj_linear,h] at t
  rw [t,orthogonal_orthogonal]

namespace Chain

variable {n : ℕ} [NeZero n] (L : Chain n V)
abbrev K₀ := harmonics L.Q₀.toLinearMap

abbrev δ := compress L.Q₀.toLinearMap L.U.toLinearMap

omit [FiniteDimensional ℂ V] in
theorem cubic_nil (v : V) : L.Q₀ (L.Q₀ v) = 0 := by
  apply nil_apply
  simp [Q₀,ac_sum_left,ac_sum_right,L.qq]

omit [FiniteDimensional ℂ V] in
theorem cubic_anti (v : V) : L.U (L.Q₀ v) = -L.Q₀ (L.U v) := by
  apply ac_apply
  simp [Q₀,U,ac_sum_left,ac_sum_right,L.xq]

theorem δ_nil (v : L.K₀) : L.δ (L.δ v) = 0 :=
  compressed_nil L.cubic_nil L.cubic_anti (nil_apply L.U_nil_op) v

theorem K₀_D : L.K₀ = LinearMap.ker L.D.toLinearMap := by
  rw [D,dirac_linear]

theorem K₀_T : L.K₀ = LinearMap.ker L.T.toLinearMap := by
  rw [L.K₀_D]
  ext v
  constructor
  · intro h
    change L.D v = 0 at h
    change L.Y (L.D v) = 0
    rw [h,map_zero]
  · intro h
    change L.T v = 0 at h
    change L.D v = 0
    rw [← L.XT,ContinuousLinearMap.mul_apply,h,map_zero]

theorem harmonic_iff (v : L.K₀) :
    v ∈ harmonics L.δ ↔ (v:V) ∈ LinearMap.range L.T.toLinearMap := by
  have a : L.δ + adjoint L.δ =
      (takeClass L.Q₀.toLinearMap).comp (L.X.toLinearMap.comp L.K₀.subtype) := by
    rw [X,dirac_linear,add_comp,comp_add,δ,compressed_adjoint]
  change v ∈ LinearMap.ker (L.δ + adjoint L.δ) ↔ _
  rw [mem_ker,a]
  change L.K₀.orthogonalProjection (L.X v) = 0 ↔ _
  have orth : L.K₀ᗮ = LinearMap.range L.D.toLinearMap := by
    rw [L.K₀_D,self_orth L.star_D]
  rw [orthogonalProjection_eq_zero_iff,orth]
  constructor
  · rintro ⟨x,hx⟩
    change L.D x = L.X v at hx
    refine ⟨x,?_⟩
    change L.Y (L.D x) = _
    rw [hx,← ContinuousLinearMap.mul_apply,L.YX,ContinuousLinearMap.one_apply]
  · rintro ⟨x,hx⟩
    change L.T x = (v:V) at hx
    refine ⟨x,?_⟩
    change L.D x = L.X v
    rw [← hx,← ContinuousLinearMap.mul_apply,L.XT]

end Chain
end SmallCoupling
