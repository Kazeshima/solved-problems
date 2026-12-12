import FiniteCoupling.Basic
import Mathlib.Analysis.InnerProductSpace.Rayleigh

/-! A variational counting argument. One trial vector supported in a conserved
sector supplies an eigenvalue. Four linear functionals exclude a fifth low state. -/

noncomputable section
namespace FiniteCoupling
open Module LinearMap Submodule
open scoped InnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V]

theorem low_vector (q : Op V) (S : Submodule ℂ V)
    (inv : ∀ x ∈ S, ham q x ∈ S) {t : ℝ} {y : V} (hy : y ∈ S) (hn : y ≠ 0)
    (h : form (ham q) y ≤ t * ‖y‖^2) :
    ∃ (E : ℝ) (x : V), E ≤ t ∧ x ≠ 0 ∧ x ∈ S ∧ x ∈ Level (ham q) E := by
  let T := (ham q).restrict inv
  let u : S := ⟨y,hy⟩
  have hu : u ≠ 0 := fun h => hn (congrArg Subtype.val h)
  letI : Nontrivial S := ⟨⟨u,0,hu⟩⟩
  let R : {x : S // x ≠ 0} → ℝ := fun x => form (ham q) x.val.val / ‖x.val.val‖^2
  have hm : BddBelow (Set.range R) := by
    refine ⟨0,?_⟩
    rintro _ ⟨x,rfl⟩
    unfold R
    rw [form_ham]
    exact div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
  have he : T.IsSymmetric := fun x z => ham_symm q x.val z.val
  have eig : End.HasEigenvalue T ((⨅ x, R x : ℝ) : ℂ) :=
    he.hasEigenvalue_iInf_of_finiteDimensional
  obtain ⟨x,hx,hnx⟩ := eig.exists_hasEigenvector
  refine ⟨_,x.val,(ciInf_le hm ⟨u,hu⟩).trans ?_,fun h => hnx (Subtype.ext h),x.property,?_⟩
  · exact (div_le_iff₀ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hn))).mpr h
  · rw [mem_level]
    exact congrArg Subtype.val (End.mem_eigenspace_iff.mp hx)

omit [FiniteDimensional ℂ V] in
theorem level_orthogonal {a : Op V} (h : a.IsSymmetric)
    {E F : ℝ} (hd : E ≠ F) {x y : V} (hx : x ∈ Level a E) (hy : y ∈ Level a F) :
    ⟪x,y⟫_ℂ = 0 := by
  have he := h x y
  rw [mem_level.mp hx,mem_level.mp hy,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal] at he
  exact (mul_eq_mul_right_iff.mp he).resolve_left (by exact_mod_cast hd)

variable {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

/-- At most four independent states can be supported at or below t. -/
structure Window (a : Op V) (t : ℝ) (p : V →ₗ[ℂ] W) : Prop where
  size : finrank ℂ W ≤ 4
  above : ∀ x, x ≠ 0 → p x = 0 → t * ‖x‖^2 < form a x

namespace Window
variable {a : Op V} {t E F : ℝ} {p : V →ₗ[ℂ] W} (h : Window a t p)
include h

omit [FiniteDimensional ℂ V] in
theorem bound (S : Submodule ℂ V) (hle : ∀ x ∈ S, form a x ≤ t * ‖x‖^2) :
    finrank ℂ S ≤ 4 := by
  have hinj : Function.Injective (p.domRestrict S) := by
    intro x y he
    have hz : p (x.val - y.val) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr he
    apply Subtype.ext
    apply sub_eq_zero.mp
    by_contra hn
    exact not_le_of_gt (h.above _ hn hz) (hle _ (S.sub_mem x.property y.property))
  exact (finrank_le_finrank_of_injective hinj).trans h.size

omit [FiniteDimensional ℂ V] in
theorem level_bound (he : E ≤ t) : finrank ℂ (Level a E) ≤ 4 :=
  h.bound _ (fun _ hx => (form_level hx).le.trans (mul_le_mul_of_nonneg_right he (sq_nonneg _)))

theorem unique (ha : a.IsSymmetric) (he : E ≤ t) (hd : 4 ≤ finrank ℂ (Level a E))
    {x : V} (hn : x ≠ 0) (hx : x ∈ Level a F) (hf : F ≤ t) : F = E := by
  by_contra hne
  have hs : finrank ℂ ↥(Level a E ⊔ Level a F) ≤ 4 := by
    apply h.bound
    intro z hz
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_sup.mp hz
    have hu' := level_orthogonal ha (Ne.symm hne) hu hv
    have hv' := level_orthogonal ha hne hv hu
    have hsum : form a (u+v) = form a u + form a v := by
      rw [form,map_add,inner_add_left,inner_add_right,inner_add_right,
        mem_level.mp hu,mem_level.mp hv,inner_smul_left,inner_smul_left,
        inner_smul_left,inner_smul_left,hu',hv',mul_zero,mul_zero,zero_add,add_zero,Complex.add_re]
      rw [form,form,mem_level.mp hu,mem_level.mp hv,inner_smul_left,inner_smul_left]
    rw [hsum,form_level hu,form_level hv,norm_add_sq (𝕜 := ℂ),hu',map_zero,mul_zero,
      add_zero,mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right he (sq_nonneg _))
      (mul_le_mul_of_nonneg_right hf (sq_nonneg _))
  have hk : Level a E = Level a E ⊔ Level a F :=
    eq_of_le_of_finrank_le le_sup_left (hs.trans hd)
  have hy : x ∈ Level a E := by rw [hk]; exact mem_sup_right hx
  exact hn (inner_self_eq_zero.mp (level_orthogonal ha hne hx hy))

end Window
end FiniteCoupling
