import SmallCoupling.Number
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! Sum of charge multiplicities on an arbitrary number-invariant subspace. -/

noncomputable section
namespace SmallCoupling

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]

open Module Submodule ContinuousLinearMap

def ofCharge (N : Op V) (p : Submodule ℂ V) (k : ℤ) :=
  p ⊓ End.eigenspace N.toLinearMap (k:ℂ)

omit [CompleteSpace V] in
theorem mem_charge {N : Op V} {p : Submodule ℂ V} {x : V} {k : ℤ} :
    x ∈ ofCharge N p k ↔ x ∈ p ∧ N x = (k:ℂ) • x :=
  and_congr_right fun _ => End.mem_eigenspace_iff

structure Counted (N : Op V) (m : ℕ) : Prop where
  self : star N = N
  charges : ∀ {x : V}, x ≠ 0 → ∀ {z : ℂ}, N x = z • x → ∃ k : ℕ, k ≤ m ∧ z = k

namespace Counted

variable {N : Op V} {m : ℕ} (a : Counted N m) (p : Submodule ℂ V)
include a

theorem absent {k : ℤ} (h : k < 0 ∨ m < k) : ofCharge N p k = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [mem_bot]
  by_contra v
  obtain ⟨j,d,e⟩ := a.charges v (mem_charge.mp hx).2
  have t : k = (j:ℤ) := by exact_mod_cast e
  omega

theorem total [FiniteDimensional ℂ V] (f : ∀ x ∈ p, N x ∈ p) :
    finrank ℂ p = ∑ i ∈ Finset.range (m+1), finrank ℂ (ofCharge N p i) := by
  let T : End ℂ p := N.toLinearMap.restrict f
  have h : T.IsSymmetric := by
    intro x y
    change inner (𝕜 := ℂ) (N x) (y:V) = inner (𝕜 := ℂ) (x:V) (N y)
    rw [← adjoint_inner_right N,← star_eq_adjoint,a.self]
  let S (i : Fin (m+1)) := End.eigenspace T (i.val:ℂ)
  have w : iSupIndep S :=
    (End.eigenspaces_iSupIndep T).comp
      (f := fun i : Fin (m+1) => (i.val:ℂ)) (fun _ _ e => Fin.ext (Nat.cast_injective (R := ℂ) e))
  have sp : iSup S = ⊤ := by
    let b := h.eigenvectorBasis rfl
    rw [eq_top_iff,← b.toBasis.span_eq,span_le]
    rintro _ ⟨i,rfl⟩
    have y : T (b i) = (h.eigenvalues rfl i:ℂ) • b i := h.apply_eigenvectorBasis rfl _
    have hv : (b i : V) ≠ 0 := fun t => b.toBasis.ne_zero i (Subtype.ext t)
    have hx : N (b i) = (h.eigenvalues rfl i:ℂ) • (b i:V) := congrArg Subtype.val y
    obtain ⟨j,d,g⟩ := a.charges hv hx
    apply Submodule.mem_iSup_of_mem (p := S) (⟨j,Nat.lt_succ_of_le d⟩ : Fin (m+1))
    exact End.mem_eigenspace_iff.mpr (by rw [g] at y; exact y)
  have sum : DirectSum.IsInternal S :=
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr ⟨w,sp⟩
  let basis := sum.collectedBasis fun i => finBasis ℂ (S i)
  have d : finrank ℂ p = ∑ i, finrank ℂ (S i) := by
    simpa only [Fintype.card_sigma,Fintype.card_fin] using finrank_eq_card_basis basis
  rw [d,← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  have eq : (S i).map p.subtype = ofCharge N p i.val := by
    ext x
    constructor
    · rintro ⟨v,hv,rfl⟩
      rw [mem_charge,Int.cast_natCast]
      exact ⟨v.property,congrArg Subtype.val (End.mem_eigenspace_iff.mp hv)⟩
    · rw [mem_charge,Int.cast_natCast]
      rintro ⟨hx,e⟩
      exact ⟨⟨x,hx⟩,End.mem_eigenspace_iff.mpr (Subtype.ext e),rfl⟩
  rw [← eq]
  exact (p.equivSubtypeMap (S i)).finrank_eq

end Counted
end SmallCoupling
