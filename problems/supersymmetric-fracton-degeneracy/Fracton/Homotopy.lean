import Fracton.Hodge
import Fracton.Mode

/-!
A finite-coupling bound. If q s + s q = 1, any vector in ker q obeys
‖q† x − d s x‖² ≤ ⟨x,Hx⟩ − d‖x‖² whenever d‖s x‖² ≤ ‖x‖² and d ≥ 0.
The ground eigenspace at equality is determined by the saturation equations.
-/

noncomputable section
namespace Fracton
open Module LinearMap Submodule

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

def level (q : Op V) (E : ℝ) : Submodule ℂ V :=
  ker (hamiltonian q - (E:ℂ) • LinearMap.id)

theorem mem_level {x : V} {q : Op V} {E : ℝ} :
    x ∈ level q E ↔ hamiltonian q x = (E:ℂ) • x := by
  simp [level,mem_ker,sub_eq_zero]

theorem nil_adjoint {q : Op V} (h : ∀ x, q (q x) = 0) : ∀ x, adjoint q (adjoint q x) = 0 := by
  intro x
  apply ext_inner_left ℂ
  intro y
  rw [adjoint_inner_right,adjoint_inner_right,h,inner_zero_left,inner_zero_right]

theorem preserve_level {q : Op V} (h : ∀ x, q (q x) = 0) {E : ℝ} {x : V}
    (hx : x ∈ level q E) : q x ∈ level q E ∧ adjoint q x ∈ level q E := by
  have he := mem_level.mp hx
  constructor
  · rw [mem_level,← map_smul,← he]
    simp [hamiltonian,h]
  · rw [mem_level,← map_smul,← he]
    simp [hamiltonian,nil_adjoint h]

/-- Every positive eigenspace consists of doublets. -/
theorem doublets {q : Op V} (h : ∀ x, q (q x) = 0) {E : ℝ} (he : E ≠ 0) :
    dim (level q E) = 2 * dim (level q E ⊓ ker q) := by
  have hx : (level q E).map q = level q E ⊓ ker q := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨(preserve_level h hy).1,h y⟩
    · intro hy
      have ht := mem_level.mp hy.1
      have hk : q x = 0 := hy.2
      simp only [hamiltonian,add_apply,comp_apply,hk,map_zero,zero_add] at ht
      refine ⟨(E:ℂ)⁻¹ • adjoint q x, (level q E).smul_mem _ (preserve_level h hy.1).2,?_⟩
      rw [map_smul,ht,inv_smul_smul₀ (by exact_mod_cast he)]
  have heq := dim_map (level q E) q
  rw [hx] at heq
  omega

structure Homotopy (q s : Op V) (d : ℝ) : Prop where
  nil : ∀ x, q (q x) = 0
  identity : ∀ x, q (s x) + s (q x) = x
  nonnegative : 0 ≤ d
  bound : ∀ x, d * ‖s x‖^2 ≤ ‖x‖^2

namespace Homotopy
variable {q s : Op V} {d E : ℝ} (h : Homotopy q s d)
include h

theorem residual {x : V} (hx : x ∈ level q E) (hk : q x = 0) :
    ‖adjoint q x - (d:ℂ) • s x‖^2 ≤ (E-d)*‖x‖^2 := by
  have he := mem_level.mp hx
  simp only [hamiltonian,add_apply,comp_apply,hk,map_zero,zero_add] at he
  have hi := h.identity x
  rw [hk,map_zero,add_zero] at hi
  have ha : ‖adjoint q x‖^2 = E * ‖x‖^2 := by
    have e := adjoint_inner_left q (adjoint q x) x
    rw [inner_self_eq_norm_sq_to_K,he,inner_smul_right,inner_self_eq_norm_sq_to_K] at e
    apply Complex.ofReal_injective
    push_cast
    exact e
  have hb : RCLike.re (inner (𝕜 := ℂ) (adjoint q x) ((d:ℂ) • s x)) = d*‖x‖^2 := by
    rw [inner_smul_right,adjoint_inner_left,hi,inner_self_eq_norm_sq_to_K]
    change Complex.re ((d:ℂ) * (‖x‖:ℂ)^2) = _
    rw [← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_re]
  rw [norm_sub_sq (𝕜 := ℂ),ha,hb,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg h.nonnegative]
  linarith [mul_le_mul_of_nonneg_left (h.bound x) h.nonnegative]

theorem lower {x : V} (hx : x ∈ level q E) (hn : x ≠ 0) : d ≤ E := by
  have ht (y : V) (hy : y ∈ level q E) (hk : q y = 0) (hn' : y ≠ 0) : d ≤ E := by
    have hm := (sq_nonneg _).trans (h.residual hy hk)
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hm (sq_pos_of_ne_zero
      (norm_ne_zero_iff.mpr hn')))
  by_cases hk : q x = 0
  · exact ht x hx hk hn
  · exact ht (q x) (preserve_level h.nil hx).1 (h.nil _) hk

theorem saturation {x : V} (hk : q x = 0) :
    x ∈ level q d ↔ adjoint q x = (d:ℂ) • s x := by
  constructor
  · intro hx
    have hr := h.residual hx hk
    rw [sub_self,zero_mul] at hr
    have hn := norm_nonneg (adjoint q x - (d:ℂ) • s x)
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith))
  · intro he
    have hi := h.identity x
    rw [hk,map_zero,add_zero] at hi
    rw [mem_level]
    simp [hamiltonian,hk,he,hi]

theorem sharp {x : V} (hx : x ∈ level q d) (hk : q x = 0) :
    d * ‖s x‖^2 = ‖x‖^2 := by
  have he := (h.saturation hk).mp hx
  have hi := h.identity x
  rw [hk,map_zero,add_zero] at hi
  have ht := adjoint_inner_left q (s x) x
  rw [he,hi,inner_smul_left,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,
    Complex.conj_ofReal] at ht
  apply Complex.ofReal_injective
  push_cast
  exact ht

end Homotopy
end Fracton
