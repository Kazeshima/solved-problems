import Mathlib.Data.Finset.Card

/-! The empty length scale used for a sparse group. -/
namespace ConvexGrowth
open Finset

theorem empty_band {B : ℕ} (L : Finset ℕ) (hL : L.card ≤ B)
    (level : ℕ → ℕ) (hm : Monotone level) :
    ∃ i ≤ B, ∀ x ∈ L, x ≤ level i ∨ level (i+1) ≤ x := by
  classical
  by_contra hn
  have hh : ∀ i, ∃ x ∈ L, i ≤ B → level i < x ∧ x < level (i+1) := by
    intro i
    by_cases hi : i ≤ B
    · by_contra h
      apply hn
      refine ⟨i,hi,?_⟩
      intro x hx
      by_contra ho
      exact h ⟨x,hx,fun _ => by omega⟩
    · by_cases he : L.Nonempty
      · obtain ⟨x,hx⟩ := he
        exact ⟨x,hx,by omega⟩
      · exact False.elim (hn ⟨0,Nat.zero_le _,fun x hx => False.elim (he ⟨_,hx⟩)⟩)
  let f (i : ℕ) := Classical.choose (hh i)
  have hf (i : ℕ) := Classical.choose_spec (hh i)
  have hl : ∀ i ≤ B, ∀ j ≤ B, i < j → f i < f j := by
    intro i hi j hj h
    exact ((hf i).2 hi).2.trans_le (hm (show i+1 ≤ j by omega)) |>.trans ((hf j).2 hj).1
  have hcard : (range (B+1)).card ≤ L.card := by
    refine card_le_card_of_injOn f (fun i _ => (hf i).1) ?_
    intro i hi j hj he
    have hu := mem_range.mp hi
    have hv := mem_range.mp hj
    rcases lt_trichotomy i j with h|h|h
    · exact False.elim ((hl i (by omega) j (by omega) h).ne he)
    · exact h
    · exact False.elim ((hl j (by omega) i (by omega) h).ne he.symm)
  rw [card_range] at hcard
  omega

end ConvexGrowth
