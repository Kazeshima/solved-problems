import SparseWH.Parity

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

variable {n : ℕ} {U : Operator n}

theorem toGood (hu : U ∈ Matrix.unitaryGroup (Fin n) ℂ) (hs : Uᵀ=U) :
    Good (V := Fin n) U := by
  constructor
  · intro a b
    exact congrArg (fun M : Operator n => M b a) hs
  intro a c
  have he := congrArg (fun M : Operator n => M a c) (Matrix.mem_unitaryGroup_iff.mp hu)
  simpa [Matrix.mul_apply,Matrix.star_eq_conjTranspose,Complex.star_def,Matrix.one_apply,
    pick_eq] using he

/-- Each symmetric hollow unitary of odd order has some row with at least
    four nonzero entries. No channel identity is needed here. -/
theorem hollow_lower (ho : n%2=1)
    (hu : U ∈ Matrix.unitaryGroup (Fin n) ℂ) (hs : Uᵀ=U)
    (hz : ∀ a, U a a = 0) : ∃ a, 4 ≤ width (U a) := by
  by_contra! h
  have hp : Hollow.Model (V := Fin n) U := ⟨toGood hu hs,hz,fun a => by have := h a; omega⟩
  have he := hp.even
  rw [Fintype.card_fin] at he
  omega

theorem some_diagonal (ho : n%2=1)
    (hu : U ∈ Matrix.unitaryGroup (Fin n) ℂ) (hs : Uᵀ=U)
    (h : Sparse 3 U) : ∃ a, U a a ≠ 0 := by
  by_contra! hz
  obtain ⟨a,ha⟩ := hollow_lower ho hu hs hz
  exact (by have := h a; omega)

end SparseWH
