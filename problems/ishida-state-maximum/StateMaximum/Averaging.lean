import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card

/-! A finite double count. The good outcomes need not be independent
for different holder sets. -/

open Finset
open scoped Classical
noncomputable section

namespace StateMaximum

theorem averaging {α β : Type} [Fintype β] [Nonempty β]
    (F : Finset α) (good : α → β → Prop) (k : ℕ)
    (h : ∀ a ∈ F, Fintype.card β ≤ k * (univ.filter (good a)).card) :
    ∃ x, F.card ≤ k * (F.filter (fun a => good a x)).card := by
  let G := fun x => F.filter (fun a => good a x)
  obtain ⟨x,_,hx⟩ := exists_max_image univ (fun x => (G x).card) univ_nonempty
  have he : (∑ a ∈ F, (univ.filter (good a)).card) = ∑ x, (G x).card := by
    calc
      _ = ∑ a ∈ F, ∑ x, if good a x then 1 else 0 := by
        apply sum_congr rfl
        intro a _
        rw [← sum_filter]
        simp
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro y _
        rw [← sum_filter]
        simp [G]
  refine ⟨x,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := β))
  calc
    _ = ∑ _a ∈ F, Fintype.card β := by simp [Nat.mul_comm]
    _ ≤ _ := sum_le_sum h
    _ = ∑ y, k * (G y).card := by rw [← mul_sum,he,mul_sum]
    _ ≤ ∑ _y : β, k * (G x).card := sum_le_sum fun y hy => Nat.mul_le_mul_left _ (hx y hy)
    _ = _ := by simp [G]

end StateMaximum
