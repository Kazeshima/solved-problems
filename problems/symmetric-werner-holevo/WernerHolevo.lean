import WernerHolevo.OddLarge
import WernerHolevo.EvenOrder
import WernerHolevo.Basis
import WernerHolevo.Chirped
import WernerHolevo.Order3
import WernerHolevo.Order5
import WernerHolevo.Order7
import WernerHolevo.Order9
import WernerHolevo.Order11

noncomputable section
namespace WernerHolevo
open scoped ComplexConjugate BigOperators
open Finset

theorem singleton : Optimal (Fin 1) := by
  apply Table.single (diagonal (Fin 1) (by simp))
  · exact fun a b => Subsingleton.elim a b
  simp

/-- All orders, including dimension one. -/
theorem optimal (n : ℕ) (hn : 0 < n) : Optimal (Fin n) := by
  by_cases h : n%2=0
  · exact even_order (by simpa using hn) (by simpa using h)
  by_cases hl : 13 ≤ n
  · exact odd_large (by simpa using hl) (by simp; omega)
  have cases : n=1 ∨ n=3 ∨ n=5 ∨ n=7 ∨ n=9 ∨ n=11 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl
  · exact singleton
  · exact Small.construct (r := 1) (by decide) Small.solved3
  · exact Small.construct (r := 2) (by decide) Small.solved5
  · exact Small.construct (r := 3) (by decide) Small.solved7
  · exact Small.construct (r := 4) (by decide) Small.solved9
  exact Small.construct (r := 5) (by decide) Small.solved11

/-- The symmetric Werner–Holevo channel has mixed-unitary rank n(n+1)/2.
The minimizing realization has equal weights and symmetric unitary matrices.
The converse allows arbitrary complex weights and arbitrary Kraus matrices. -/
theorem girard_conjecture (n : ℕ) (hn : 0 < n) :
    Uniform n ∧
    ∀ (R : Type) [Fintype R] (w : R → ℂ) (U : R → Operator n),
      (∀ X, mixture w U X = channel X) → target n ≤ Fintype.card R :=
  ⟨(optimal n hn).uniform hn,fun _ _ _ _ h => rank_lower h⟩

open scoped Matrix

/-- Every mixed-unitary representation attaining that rank is uniform,
    symmetric and Hilbert–Schmidt orthogonal, with exact reconstruction. -/
theorem equality_case (n : ℕ) (hn : 0 < n) {R : Type} [Fintype R]
    (w : R → ℂ) (U : R → Operator n)
    (hu : ∀ i, U i ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (h : ∀ X, mixture w U X = channel X) (hc : Fintype.card R = target n) :
    (∀ i, w i = ((target n : ℕ) : ℂ)⁻¹ ∧ (U i)ᵀ = U i) ∧
    (∀ i j, hs (U i) (U j) = n * pick (i=j)) ∧
    ∀ X : Operator n, Xᵀ = X → ∀ a b, ∑ i, hs X (U i) * U i a b = n * X a b := by
  have hw := weight_unique hn h hc hu
  refine ⟨fun i => ⟨hw i,forced_symmetry h hc i⟩,?_,?_⟩
  · intro i j
    by_cases hij : i=j
    · subst j
      rw [hs_unitary (hu i),pick_yes rfl,mul_one]
    rw [hs_orthogonal h hc hij,pick_no hij,mul_zero]
  intro X hx a b
  have hi : X b a = X a b := congrArg (fun M : Operator n => M a b) hx
  have he := reconstruct h X a b
  simp only [hw,hi,mul_assoc,← mul_sum] at he
  have h2 : (2:ℂ) * (target n : ℂ) = n*((n:ℂ)+1) := by
    exact_mod_cast Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have ht : (target n : ℂ) ≠ 0 := by
    have hp : (0:ℕ) < n * (n+1) := by positivity
    rw [← Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self _)] at hp
    exact_mod_cast (show target n ≠ 0 by unfold target; omega)
  have hv : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (show n+1 ≠ 0 by omega)
  simp_rw [mul_comm (hs X _)]
  field_simp at he
  apply mul_left_cancel₀ hv
  linear_combination he + X a b * h2

end WernerHolevo
