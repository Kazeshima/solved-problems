import SparseWH.Four
import SparseWH.Even

noncomputable section
namespace SparseWH
open WernerHolevo Finset
open scoped ComplexConjugate BigOperators Classical Matrix

open Rounds

theorem odd_plus_four (t : ℕ) : Witness (EndRound.V (Z t)) 4 := by
  obtain ⟨_,h⟩ := (odd_schedule t).promote _ (odd_rainbow t)
  exact schedule_plus_four h (by rw [cardZ]; omega)

theorem even_plus_four {t : ℕ} (ht : 0 < t) : Witness (EndRound.V (Color t)) 4 := by
  obtain ⟨e,he⟩ := prepared (rows (pivot ht)) (chosen t) (chosen_edge ht) (all_claims ht)
  obtain ⟨_,h⟩ := (even_schedule (pivot ht)).promote e he
  exact schedule_plus_four h (by simp [Color,cardZ])

namespace Four

variable {V : Type} [Fintype V]

theorem mod5 (t : ℕ) (h : Fintype.card V = 8*t+13) : Witness V 4 := by
  apply (schedule_four (odd_schedule t)).congr
  exact Fintype.equivOfCardEq (by simp [Sites,Points,cardZ,h]; omega)

theorem mod7 (t : ℕ) (h : Fintype.card V = 8*t+15) : Witness V 4 := by
  apply (odd_plus_four t).congr
  exact Fintype.equivOfCardEq (by simp [EndRound.V,Sites,Points,cardZ,h]; omega)

theorem mod1 (t : ℕ) (h : Fintype.card V = 8*t+17) : Witness V 4 := by
  apply (schedule_four (even_schedule (t := t) (fun _ => none))).congr
  exact Fintype.equivOfCardEq (by simp [Sites,Points,Color,cardZ,h]; omega)

theorem mod3 (t : ℕ) (h : Fintype.card V = 8*t+19) : Witness V 4 := by
  by_cases ht : 0 < t
  · apply (even_plus_four ht).congr
    exact Fintype.equivOfCardEq (by simp [EndRound.V,Sites,Points,Color,cardZ,h]; omega)
  apply (schedule_plus_four Nineteen.schedule (by simp [Nineteen.I])).congr
  exact Fintype.equivOfCardEq (by simp [EndRound.V,Sites,Points,Nineteen.I,h]; omega)

end Four

/-- All sufficiently large odd orders, constructively, with no numerical input. -/
theorem odd_large {V : Type} [Fintype V] (hn : 13 ≤ Fintype.card V)
    (ho : Fintype.card V % 2 = 1) : Witness V 4 := by
  let t := (Fintype.card V - 13)/8
  by_cases h : Fintype.card V = 8*t+13
  · exact Four.mod5 t h
  by_cases k : Fintype.card V = 8*t+15
  · exact Four.mod7 t k
  by_cases l : Fintype.card V = 8*t+17
  · exact Four.mod1 t l
  exact Four.mod3 t (by omega)


/-- The unmodified large-order construction uses at most four entries per row. -/
theorem original_four {n : ℕ} (hn : 13 ≤ n) : Achieves n 4 := by
  by_cases he : n%2=0
  · exact (even (by omega) he).mono (by decide)
  apply Witness.achieves (by omega)
  apply odd_large <;> rw [Fintype.card_fin] <;> omega

end SparseWH
