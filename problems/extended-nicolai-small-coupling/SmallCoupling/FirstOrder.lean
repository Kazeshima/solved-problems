import SmallCoupling.Levels
import SmallCoupling.Exponential

/-! Orthogonal compression of the Dirac perturbation and a first-order off-kernel correction. -/

noncomputable section
namespace SmallCoupling

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]

open Module Submodule ContinuousLinearMap Graded

namespace Chain

variable {n : ℕ} [NeZero n] (L : Chain n V)
  [FiniteDimensional ℂ V]

abbrev π₀ := L.K₀.orthogonalProjection

def effective : Op L.K₀ := L.π₀.comp (L.X.comp L.K₀.subtypeL)

theorem effective_apply (v : L.K₀) : L.effective v = L.π₀ (L.X v) := rfl

theorem effective_eq : L.effective.toLinearMap = L.δ + LinearMap.adjoint L.δ := by
  change (takeClass L.Q₀.toLinearMap).comp (L.X.toLinearMap.comp L.K₀.subtype) = _
  rw [X,dirac_linear,LinearMap.add_comp,LinearMap.comp_add,δ,compressed_adjoint]

theorem effective_ker : LinearMap.ker L.effective.toLinearMap = harmonics L.δ := by
  rw [L.effective_eq]

theorem D_zero (v : L.K₀) : L.D v = 0 := by
  have t : L.K₀ ≤ LinearMap.ker L.D.toLinearMap := L.K₀_D.le
  exact t v.property

theorem proj_id (v : V) (h : L.D v = 0) : (L.π₀ v : V) = v := by
  have t : LinearMap.ker L.D.toLinearMap ≤ L.K₀ := L.K₀_D.ge
  exact congrArg Subtype.val (orthogonalProjection_mem_subspace_eq_self
    (⟨v,t h⟩ : L.K₀))

theorem proj_D (v : V) : L.π₀ (L.D v) = 0 := by
  apply orthogonalProjection_eq_zero_iff.mpr
  rw [L.K₀_D,self_orth L.star_D]
  exact ⟨v,rfl⟩

theorem proj_norm (v : V) : ‖L.π₀ v‖ ≤ ‖v‖ :=
  (L.π₀.le_opNorm v).trans ((mul_le_mul_of_nonneg_right
    L.K₀.orthogonalProjection_norm_le (norm_nonneg _)).trans_eq (one_mul _))

theorem distance : ∃ c : ℝ, 0 ≤ c ∧ ∀ v, ‖v - (L.π₀ v:V)‖ ≤ c*‖L.D v‖ := by
  obtain ⟨J,hJ⟩ := gen_inv L.D
  refine ⟨2*‖J‖,by positivity,?_⟩
  intro v
  have w := L.proj_id (v - J (L.D v)) (by rw [map_sub,hJ (L.D v) ⟨v,rfl⟩,sub_self])
  rw [map_sub,Submodule.coe_sub] at w
  have e : v - (L.π₀ v:V) = J (L.D v) - (L.π₀ (J (L.D v)):V) := by
    rw [← sub_eq_zero,show v - (L.π₀ v:V) - (J (L.D v) - (L.π₀ (J (L.D v)):V)) =
      (v - J (L.D v)) - ((L.π₀ v:V) - (L.π₀ (J (L.D v)):V)) by abel,w,sub_self]
  rw [e]
  apply (norm_sub_le _ _).trans
  rw [mul_assoc,two_mul]
  exact add_le_add (J.le_opNorm _) ((L.proj_norm _).trans (J.le_opNorm _))

theorem corrector : ∃ C : Op V, ∀ v : L.K₀, L.D (C v) = L.X v - (L.effective v:V) := by
  obtain ⟨J,hJ⟩ := gen_inv L.D
  refine ⟨J * (L.X - L.K₀.subtypeL.comp (L.π₀.comp L.X)),fun v => hJ _ ?_⟩
  rw [← self_orth L.star_D,← L.K₀_D]
  apply orthogonalProjection_eq_zero_iff.mp
  change L.π₀ (L.X v - (L.π₀ (L.X v):V)) = 0
  rw [map_sub,orthogonalProjection_mem_subspace_eq_self,sub_self]

end Chain
end SmallCoupling
