import FiniteCoupling.Frequencies
import FiniteCoupling.Diagonal

/-! The Fourier vacuum is the sector with no excited fast occupations.
The full orthonormal basis supplies the free gap and the isometry. -/

noncomputable section
namespace FiniteCoupling
open Module LinearMap
open scoped InnerProductSpace

variable {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [FiniteDimensional ℂ W] {K : Type} [Fintype K] {n m : ℕ}

structure Bands (E : W →ₗ[ℂ] V) (B : Op V) (C : OrthonormalBasis K ℂ W) (n m : ℕ) where
  basis : OrthonormalBasis (K × Fast n m) ℂ V
  vacuum : ∀ i, E (C i) = basis (i,fun _ => false)
  eigen : ∀ i, B (basis i) = (excitation i.2 : ℂ) • basis i

namespace Bands
variable {E : W →ₗ[ℂ] V} {B : Op V} {C : OrthonormalBasis K ℂ W}
  (d : Bands E B C n m)
include d

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
theorem symmetric : B.IsSymmetric := by
  intro x y
  rw [← d.basis.sum_repr x,← d.basis.sum_repr y,map_sum,map_sum,
    sum_inner,inner_sum]
  simp only [map_smul,inner_sum,sum_inner]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  refine Finset.sum_congr rfl ?_
  intro j _
  by_cases h : j = i
  · subst j
    simp only [d.eigen,inner_smul_left,inner_smul_right,Complex.conj_ofReal]
    ring
  · simp only [d.eigen,inner_smul_left,inner_smul_right,d.basis.orthonormal.2 h,mul_zero]

theorem iso (x : W) : adjoint E (E x) = x := by
  classical
  have he (i j : K) : ⟪C i,adjoint E (E (C j))⟫_ℂ = ⟪C i,C j⟫_ℂ := by
    rw [adjoint_inner_right,d.vacuum,d.vacuum]
    by_cases h : i = j
    · subst j
      rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,
        C.norm_eq_one,d.basis.norm_eq_one]
    · rw [C.orthonormal.2 h,d.basis.orthonormal.2 (by simp [h])]
  have hb (j : K) : adjoint E (E (C j)) = C j := by
    apply C.repr.injective
    ext i
    rw [C.repr_apply_apply,C.repr_apply_apply,he]
  rw [← C.sum_repr x,map_sum,map_sum]
  simp only [map_smul,hb]

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
theorem kills (x : W) : B (E x) = 0 := by
  rw [← C.sum_repr x,map_sum,map_sum]
  simp only [map_smul,d.vacuum,d.eigen,excitation_vacuum,Complex.ofReal_zero,
    zero_smul,smul_zero,Finset.sum_const_zero]

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
theorem minimum (x : W) : form B (E x) = 0 := by
  rw [form,d.kills,inner_zero_left,Complex.zero_re]

theorem gap (x : V) :
    fastGap n m * ‖x - E (adjoint E x)‖^2 ≤ form B x := by
  let y := x-E (adjoint E x)
  have he : form B y = form B x := by
    unfold form y
    rw [map_sub,d.kills,sub_zero,inner_sub_right,d.symmetric x (E _),d.kills,
      inner_zero_right,sub_zero]
  have hy : adjoint E y = 0 := by unfold y; rw [map_sub,d.iso,sub_self]
  rw [← he]
  change fastGap n m * ‖y‖^2 ≤ _
  rw [diagonal_form d.basis B d.symmetric _ d.eigen,parseval d.basis y,Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  rintro ⟨k,z⟩ _
  by_cases h : z = fun _ => false
  · subst z
    have hz : ⟪d.basis (k,fun _ => false),y⟫_ℂ = 0 := by
      rw [← d.vacuum,← adjoint_inner_right,hy,inner_zero_right]
    simp only [hz,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,le_refl]
  · exact mul_le_mul_of_nonneg_right (excitation_gap _ h) (sq_nonneg _)

end Bands
end FiniteCoupling
