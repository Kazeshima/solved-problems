import Rhombus.Weights
import Mathlib.Combinatorics.Enumerative.Composition
import Mathlib.Data.List.Palindrome
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Realizing the coefficients by lists

The bounded compositions of a sector are finite lists of positive integers,
each less than n. We link their cardinality to the coefficient used for A233332.
-/

namespace Rhombus.Corona
open Finset
noncomputable section

def words (n g : ℕ) : Finset (List ℕ) :=
  ((univ : Finset (Composition g)).image Composition.blocks).filter fun l =>
    ∀ a ∈ l, a < n

theorem mem_words {n g : ℕ} {l : List ℕ} :
    l ∈ words n g ↔ l.sum = g ∧ ∀ a ∈ l, 1 ≤ a ∧ a < n := by
  constructor
  · intro h
    obtain ⟨hl,hh⟩ := mem_filter.mp h
    obtain ⟨p,_,rfl⟩ := mem_image.mp hl
    exact ⟨p.blocks_sum,fun a ha => ⟨p.blocks_pos ha,hh a ha⟩⟩
  · rintro ⟨h,hh⟩
    exact mem_filter.mpr ⟨mem_image.mpr
      ⟨⟨l,fun {a} ha => (hh a ha).1,h⟩,mem_univ _,rfl⟩,fun a ha => (hh a ha).2⟩

@[simp] theorem reverse_words {n g : ℕ} {l : List ℕ} :
    l.reverse ∈ words n g ↔ l ∈ words n g := by
  simp [mem_words]

@[simp] theorem words_zero (n : ℕ) : words n 0 = {[]} := by
  ext l
  cases l with
  | nil => simp [mem_words]
  | cons a l =>
    simp [mem_words]
    omega

private theorem words_rec (n g : ℕ) :
    (words n (g+1)).card = ∑ r ∈ Ico (g+2-n) (g+1), (words n r).card := by
  let S : Finset (Σ _ : ℕ, List ℕ) := (Ico (g+2-n) (g+1)).sigma (fun r => words n r)
  have he : (words n (g+1)).card = S.card := by
    refine card_bij' (fun l _ => ⟨l.tail.sum,l.tail⟩) (fun p _ => (g+1-p.1) :: p.2)
      ?_ ?_ ?_ ?_
    · rintro (_|⟨a,l⟩) h
      · simp [mem_words] at h
      · simp [S,mem_words] at h ⊢
        exact ⟨⟨by omega,by omega⟩,h.2.2⟩
    · rintro ⟨r,l⟩ h
      simp [S,mem_words] at h ⊢
      exact ⟨by omega,⟨by omega,by omega⟩,h.2.2⟩
    · rintro (_|⟨a,l⟩) h
      · simp [mem_words] at h
      · simp [mem_words] at h ⊢
        omega
    · rintro ⟨r,l⟩ h
      simp [S,mem_words] at h
      simp [h.2.1]
  rw [he]
  exact card_sigma _ _

private def wc (n g : ℕ) : ℚ := (words n g).card

private theorem wc_range (n g : ℕ) (hn : 2 ≤ n) :
    wc n (g+1) = (∑ r ∈ range (g+1), wc n r) - ∑ r ∈ range (g+2-n), wc n r := by
  rw [← sum_Ico_eq_sub _ (by omega : g+2-n ≤ g+1)]
  unfold wc
  rw [words_rec, Nat.cast_sum]

private theorem wc_step (n g : ℕ) (hn : 2 ≤ n) :
    wc n (g+2) = 2 * wc n (g+1) - (if n ≤ g+2 then wc n (g+2-n) else 0) := by
  rw [wc_range n (g+1) hn, sum_range_succ _ (g+1)]
  have he := wc_range n g hn
  by_cases h : n ≤ g+2
  · rw [if_pos h, show g+1+2-n = g+2-n+1 by omega, sum_range_succ _ (g+2-n)]
    linarith
  · rw [if_neg h, show g+1+2-n = g+2-n by omega]
    linarith

/-- The coefficient model and literal bounded compositions agree in every degree. -/
theorem card_words (n g : ℕ) (hn : 2 ≤ n) :
    ((words n g).card : ℚ) = ways n g := by
  change wc n g = _
  induction g using Nat.strong_induction_on with
  | h g ih =>
    match g with
    | 0 => simp [wc,ways_zero n hn]
    | 1 =>
      have he := wc_range n 0 hn
      simpa [wc,show 0+2-n = 0 by omega, ways_one n hn] using he
    | g+2 =>
      rw [wc_step n g hn, ways_step n g hn, ih (g+1) (by omega), ih (g+2-n) (by omega)]

def pals (n g : ℕ) : Finset (List ℕ) :=
  (words n g).filter fun l => l.reverse = l

@[simp] theorem mem_pals {n g : ℕ} {l : List ℕ} :
    l ∈ pals n g ↔ l ∈ words n g ∧ l.reverse = l := by
  simp [pals]

end
end Rhombus.Corona
