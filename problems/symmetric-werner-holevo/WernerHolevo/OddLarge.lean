import WernerHolevo.Odd
import WernerHolevo.Coverage
import WernerHolevo.Nineteen

noncomputable section
namespace WernerHolevo
open scoped ComplexConjugate BigOperators
open Finset

namespace Rounds

variable {V : Type} [Fintype V]

theorem mod5 (t : ℕ) (h : Fintype.card V = 8*t+13) : Optimal V := by
  apply (odd_solutions t).1.congr
  exact Fintype.equivOfCardEq (by simp [Sites,Points,cardZ,h]; omega)

theorem mod7 (t : ℕ) (h : Fintype.card V = 8*t+15) : Optimal V := by
  apply (odd_solutions t).2.congr
  exact Fintype.equivOfCardEq (by simp [EndRound.V,Sites,Points,cardZ,h]; omega)

theorem mod1 (t : ℕ) (h : Fintype.card V = 8*t+17) : Optimal V := by
  apply (even_solution t).congr
  exact Fintype.equivOfCardEq (by simp [Sites,Points,Color,cardZ,h]; omega)

theorem mod3 (t : ℕ) (h : Fintype.card V = 8*t+19) : Optimal V := by
  by_cases ht : 0 < t
  · apply (plus_solution ht).congr
    exact Fintype.equivOfCardEq (by simp [EndRound.V,Sites,Points,Color,cardZ,h]; omega)
  apply Nineteen.solution.congr
  exact Fintype.equivOfCardEq (by simp [EndRound.V,Sites,Points,Nineteen.I,h]; omega)

end Rounds

/-- All sufficiently large odd orders, constructively, with no numerical input. -/
theorem odd_large {V : Type} [Fintype V] (hn : 13 ≤ Fintype.card V)
    (ho : Fintype.card V % 2 = 1) : Optimal V := by
  let t := (Fintype.card V - 13)/8
  by_cases h : Fintype.card V = 8*t+13
  · exact Rounds.mod5 t h
  by_cases k : Fintype.card V = 8*t+15
  · exact Rounds.mod7 t k
  by_cases l : Fintype.card V = 8*t+17
  · exact Rounds.mod1 t l
  exact Rounds.mod3 t (by omega)

end WernerHolevo
