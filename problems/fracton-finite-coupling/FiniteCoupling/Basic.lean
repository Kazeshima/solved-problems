import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing

/-! Spectral subspaces and supersymmetric doublets over finite complex Hilbert spaces. -/

noncomputable section
namespace FiniteCoupling
open Module LinearMap Submodule
open scoped InnerProductSpace

abbrev Op (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] := Module.End ℂ V

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

def form (a : Op V) (x : V) : ℝ := Complex.re ⟪a x,x⟫_ℂ

def Level (a : Op V) (E : ℝ) := End.eigenspace a (E:ℂ)

theorem mem_level {a : Op V} {E : ℝ} {x : V} :
    x ∈ Level a E ↔ a x = (E:ℂ) • x := End.mem_eigenspace_iff

theorem form_level {a : Op V} {E : ℝ} {x : V} (h : x ∈ Level a E) :
    form a x = E * ‖x‖^2 := by
  rw [form,mem_level.mp h,inner_smul_left,inner_self_eq_norm_sq_to_K,Complex.conj_ofReal]
  change Complex.re ((E:ℂ) * (‖x‖:ℂ)^2) = _
  rw [← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_re]

variable [FiniteDimensional ℂ V]

def ham (q : Op V) : Op V := star q * q + q * star q

theorem ham_symm (q : Op V) : (ham q).IsSymmetric := by
  rw [isSymmetric_iff_isSelfAdjoint,IsSelfAdjoint,ham]
  simp

theorem form_ham (q : Op V) (x : V) : form (ham q) x = ‖q x‖^2 + ‖star q x‖^2 := by
  rw [form,ham,add_apply,End.mul_apply,End.mul_apply,inner_add_left,star_eq_adjoint,
    adjoint_inner_left,← adjoint_inner_right q (adjoint q x) x,inner_self_eq_norm_sq_to_K,
    inner_self_eq_norm_sq_to_K]
  change Complex.re ((‖q x‖:ℂ)^2 + (‖adjoint q x‖:ℂ)^2) = _
  rw [← Complex.ofReal_pow,← Complex.ofReal_pow,← Complex.ofReal_add,Complex.ofReal_re]

theorem star_nil {q : Op V} (h : q*q = 0) : star q * star q = 0 := by
  rw [← star_mul,h,star_zero]

omit [FiniteDimensional ℂ V] in
theorem nil_apply {q : Op V} (h : q*q = 0) (x : V) : q (q x) = 0 :=
  DFunLike.congr_fun h x

theorem preserve {q : Op V} (h : q*q = 0) {E : ℝ} {x : V} (hx : x ∈ Level (ham q) E) :
    q x ∈ Level (ham q) E ∧ star q x ∈ Level (ham q) E := by
  have he := mem_level.mp hx
  constructor
  · rw [mem_level,← map_smul,← he]
    simp [ham,nil_apply h]
  · rw [mem_level,← map_smul,← he]
    simp [ham,nil_apply (star_nil h)]

theorem dim_map (S : Submodule ℂ V) (q : Op V) :
    finrank ℂ (S.map q) + finrank ℂ ↥(S ⊓ ker q) = finrank ℂ S := by
  let f := q.comp S.subtype
  have he : range (S.subtype.comp (ker f).subtype) = S ⊓ ker q := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨y.val.property,y.property⟩
    · intro hx
      exact ⟨⟨⟨x,hx.1⟩,hx.2⟩,rfl⟩
  have hc : S.map q = range f := by unfold f; rw [range_comp,range_subtype]
  rw [← he,hc,finrank_range_of_inj (f := S.subtype.comp (ker f).subtype)
    (S.subtype_injective.comp (ker f).subtype_injective)]
  exact f.finrank_range_add_finrank_ker

theorem doublets {q : Op V} (h : q*q = 0) {E : ℝ} (he : E ≠ 0) :
    finrank ℂ (Level (ham q) E) = 2 * finrank ℂ ↥(Level (ham q) E ⊓ ker q) := by
  have hx : (Level (ham q) E).map q = Level (ham q) E ⊓ ker q := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨(preserve h hy).1,nil_apply h y⟩
    · intro hy
      have ht := mem_level.mp hy.1
      have hk : q x = 0 := hy.2
      simp only [ham,add_apply,End.mul_apply,hk,map_zero,zero_add] at ht
      refine ⟨(E:ℂ)⁻¹ • star q x, (Level (ham q) E).smul_mem _ (preserve h hy.1).2,?_⟩
      rw [map_smul,ht,inv_smul_smul₀ (by exact_mod_cast he)]
  have heq := dim_map (Level (ham q) E) q
  rw [hx] at heq
  omega

end FiniteCoupling
