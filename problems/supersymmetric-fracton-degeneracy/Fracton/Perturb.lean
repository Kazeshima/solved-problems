import Fracton.Mode
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
Generic perturbation in finite dimension. Pick a scalar outside two finite sets.
The row matrix becomes invertible and the supercharge rank cannot go down.
-/

noncomputable section
namespace Fracton
open Module LinearMap Submodule

variable {V I : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [Fintype I] [DecidableEq I]

theorem perturb (M : Matrix I I ℂ) (a b : Op V) :
    ∃ t : ℂ, IsUnit (t • (1 : Matrix I I ℂ) - M) ∧ count (t • b - a) ≤ count a := by
  obtain ⟨s,hs⟩ := a.rangeRestrict.exists_rightInverse_of_surjective (by simp)
  obtain ⟨p,hp⟩ := (range a).subtype.exists_leftInverse_of_injective (by simp)
  let k : Module.End ℂ (range a) := p.comp (b.comp s)
  let bad := (spectrum ℂ M) ∪ ((fun x : ℂ => x⁻¹) '' k.HasEigenvalue)
  have hbad : bad.Finite := (Matrix.finite_spectrum M).union
    (k.finite_hasEigenvalue.image (fun x : ℂ => x⁻¹))
  obtain ⟨t,ht⟩ := (hbad.insert 0).exists_not_mem
  have ht0 : t ≠ 0 := fun h => ht (Or.inl h)
  have htM : t ∉ spectrum ℂ M := fun h => ht (Or.inr (Or.inl h))
  have htk : ¬ k.HasEigenvalue t⁻¹ := fun h =>
    ht (Or.inr (Or.inr ⟨t⁻¹,h,inv_inv t⟩))
  refine ⟨t, ?_, ?_⟩
  · simpa only [Algebra.algebraMap_eq_smul_one] using spectrum.not_mem_iff.mp htM
  · let f := (t • b - a).comp s
    have hin : Function.Injective f := by
      apply LinearMap.ker_eq_bot.mp
      apply bot_unique
      intro x hx
      rw [mem_bot]
      by_contra hn
      have he : a (s x) = (x:V) := congrArg Subtype.val (DFunLike.congr_fun hs x)
      have hr : p x = x := DFunLike.congr_fun hp x
      have h : t • b (s x) - a (s x) = 0 := hx
      rw [he,sub_eq_zero] at h
      have hh := congrArg p h
      rw [map_smul,hr] at hh
      have h' : k x = t⁻¹ • x := by
        change p (b (s x)) = _
        conv_rhs => rhs; rw [← hh]
        exact (inv_smul_smul₀ ht0 _).symm
      exact htk (Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr h',hn⟩)
    have hdim : dim (range f) = rk a :=
      congrArg Nat.cast (finrank_range_of_inj (f := f) hin)
    have hle : dim (range f) ≤ rk (t • b - a) := dim_mono _ _ (LinearMap.range_comp_le_range _ _)
    unfold count
    omega

end Fracton
