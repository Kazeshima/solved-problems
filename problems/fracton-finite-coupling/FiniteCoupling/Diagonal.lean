import FiniteCoupling.Polarized

/-! Quadratic forms in an orthonormal eigenbasis and the gap above the
four polarized configurations. -/

noncomputable section
namespace FiniteCoupling
open Module LinearMap
open scoped InnerProductSpace

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

theorem diagonal_form {I : Type} [Fintype I] (B : OrthonormalBasis I ℂ W)
    (T : Op W) (hs : T.IsSymmetric) (e : I → ℝ)
    (he : ∀ i, T (B i) = (e i:ℂ) • B i) (x : W) :
    form T x = ∑ i, e i * ‖⟪B i,x⟫_ℂ‖^2 := by
  rw [form,← B.sum_inner_mul_inner (T x) x,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [hs x (B i),he,inner_smul_right,mul_assoc,← inner_conj_symm x (B i),
    Complex.conj_mul',← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_re]

theorem parseval {I : Type} [Fintype I] (B : OrthonormalBasis I ℂ W) (x : W) :
    ‖x‖^2 = ∑ i, ‖⟪B i,x⟫_ℂ‖^2 := by
  have he := B.sum_inner_mul_inner x x
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  calc
    _ = ⟪x,x⟫_ℂ := by rw [inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]; rfl
    _ = _ := by
      rw [← he]
      apply Finset.sum_congr rfl
      intro i _
      rw [← inner_conj_symm x (B i),Complex.conj_mul',Complex.ofReal_pow]

namespace Occupations
variable [FiniteDimensional ℂ W]
  {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {F : Clifford W (Free I J)} (O : Occupations F)
  {w : I → J → ℝ} {m δ : ℝ} {T : Op W}

def overlap : W →ₗ[ℂ] (Bool × Bool → ℂ) :=
  LinearMap.pi fun b => innerₛₗ ℂ (O.B (polarized b))

theorem gap [Nonempty J] (hs : T.IsSymmetric) (hc : Cut w δ)
    (he : T = (m:ℂ) • (1 : Op W) + F.interaction w)
    (x : W) (hx : O.overlap x = 0) : (m+δ)*‖x‖^2 ≤ form T x := by
  rw [diagonal_form O.B T hs _ (O.energy w he),parseval O.B x,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rcases hc.gap i with ⟨b,rfl⟩|hi
  · have hb : ⟪O.B (polarized b),x⟫_ℂ = 0 := congrFun hx b
    simp [hb]
  · exact mul_le_mul_of_nonneg_right (add_le_add_left hi _) (sq_nonneg _)

end Occupations
end FiniteCoupling
