import Fracton.Cone
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! The finite-dimensional Hodge identity for the supersymmetric Hamiltonian. -/

noncomputable section
namespace Fracton
open Module LinearMap Submodule

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

def hamiltonian (q : V →ₗ[ℂ] V) : V →ₗ[ℂ] V :=
  (adjoint q).comp q + q.comp (adjoint q)

theorem ker_adjoint (q : V →ₗ[ℂ] V) : ker (adjoint q) = (range q)ᗮ := by
  ext x
  rw [mem_ker, mem_orthogonal]
  constructor
  · intro hx y hy
    obtain ⟨z,rfl⟩ := hy
    rw [← adjoint_inner_right, hx, inner_zero_right]
  · intro h
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    rw [adjoint_inner_right]
    exact h _ ⟨_,rfl⟩

theorem hamiltonian_kernel (q : V →ₗ[ℂ] V) :
    ker (hamiltonian q) = ker q ⊓ ker (adjoint q) := by
  ext x
  rw [mem_inf,mem_ker,mem_ker,mem_ker]
  simp only [hamiltonian,add_apply,comp_apply]
  constructor
  · intro hx
    have e := congrArg (fun y => inner (𝕜 := ℂ) x y) hx
    change inner (𝕜 := ℂ) x (adjoint q (q x) + q (adjoint q x)) = inner (𝕜 := ℂ) x 0 at e
    rw [inner_zero_right, inner_add_right, adjoint_inner_right, ← adjoint_inner_left q (adjoint q x) x,
      inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at e
    have he : ‖q x‖ ^ 2 + ‖adjoint q x‖ ^ 2 = 0 := by
      change (↑‖q x‖ : ℂ) ^ 2 + (↑‖adjoint q x‖ : ℂ) ^ 2 = 0 at e
      exact_mod_cast e
    constructor
    · exact norm_eq_zero.mp (by nlinarith [sq_nonneg ‖adjoint q x‖])
    · exact norm_eq_zero.mp (by nlinarith [sq_nonneg ‖q x‖])
  · rintro ⟨h,h'⟩
    simp [h,h']

theorem ground_count (q : V →ₗ[ℂ] V) (nil : ∀ x, q (q x) = 0) :
    dim (ker (hamiltonian q)) = count q := by
  rw [hamiltonian_kernel,ker_adjoint]
  have h : ker q ⊔ (range q)ᗮ = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨y,⟨z,rfl⟩,w,hw,he⟩ := (range q).exists_add_mem_mem_orthogonal x
    exact Submodule.mem_sup.mpr ⟨_,mem_ker.mpr (nil z),w,hw,he.symm⟩
  have hs := dim_sum (ker q) (range q)ᗮ
  rw [h] at hs
  have ht : dim (⊤ : Submodule ℂ V) = size V := by simp [dim,size]
  have ho : rk q + dim (range q)ᗮ = size V := by
    unfold rk dim size
    exact_mod_cast (range q).finrank_add_finrank_orthogonal
  unfold count
  linarith [rank_null q]

end Fracton
