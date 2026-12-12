import SparseWH.Base

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

/-- Allow arbitrary coefficients and index types, and omit any explicit
    symmetry assumption. Only the length, unitarity, support and map matter. -/
def RestrictedRank (n d : ℕ) : Prop :=
  ∃ (R : Type) (_ : Fintype R) (w : R → ℂ) (U : R → Operator n),
    Fintype.card R = target n ∧
    (∀ i, U i ∈ Matrix.unitaryGroup (Fin n) ℂ ∧ Sparse d (U i)) ∧
    ∀ X, mixture w U X = channel X

theorem unrestricted_iff {n d : ℕ} (hn : 0<n) : RestrictedRank n d ↔ Achieves n d := by
  constructor
  · rintro ⟨R,_,w,U,hc,hu,h⟩
    let e : Fin (target n) ≃ R := Fintype.equivOfCardEq (by rw [hc,Fintype.card_fin])
    refine ⟨U ∘ e,fun i => ⟨(hu _).1,forced_symmetry h hc (e i),(hu _).2⟩,?_⟩
    intro X
    have hw := weight_unique hn h hc (fun i => (hu i).1)
    rw [← h]
    unfold mixture
    simp_rw [hw]
    exact e.sum_comp (fun i => (target n : ℂ)⁻¹ • (U i * X * (U i)ᴴ))
  rintro ⟨U,hu,h⟩
  exact ⟨Fin (target n),inferInstance,_,U,Fintype.card_fin _,fun i => ⟨(hu i).1,(hu i).2.2⟩,h⟩

end SparseWH
