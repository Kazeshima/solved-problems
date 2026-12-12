import Rhombus.Words

/-!
# Palindromic sector fillings

Removing the equal outer parts of a nontrivial palindrome gives a shorter
bounded composition. For g < 2n a part outside the center cannot exceed n-1.
-/

namespace Rhombus.Corona
open Finset
noncomputable section

private def center (g : ℕ) : List ℕ := if g = 0 then [] else [g]

private theorem center_mem (n g : ℕ) (hn : 2 ≤ n) :
    center g ∈ pals n g ↔ g < n := by
  by_cases hg : g = 0
  · simp [center,hg,show 0 < n by omega]
  · simp [center,hg,mem_words,show 1 ≤ g by omega]

private theorem strip_pals (n g : ℕ) (hg : g < 2*n) :
    ((pals n g).erase (center g)).card =
      ∑ i ∈ Icc 1 (g/2), (pals n (g-2*i)).card := by
  let S : Finset (Σ _ : ℕ, List ℕ) :=
    (Icc 1 (g/2)).sigma (fun i => pals n (g-2*i))
  suffices he : S.card = ((pals n g).erase (center g)).card by
    rw [← he]
    exact card_sigma _ _
  refine card_bij (fun p _ => p.1 :: (p.2 ++ [p.1])) ?_ ?_ ?_
  · rintro ⟨i,l⟩ h
    obtain ⟨hi,hl⟩ := mem_sigma.mp h
    simp only [mem_Icc] at hi
    change l ∈ pals n (g-2*i) at hl
    have ⟨hw,hr⟩ := mem_pals.mp hl
    have ⟨hs,hb⟩ := mem_words.mp hw
    refine mem_erase.mpr ⟨?_,mem_pals.mpr ⟨mem_words.mpr ⟨?_,?_⟩,?_⟩⟩
    · simp [center,show g ≠ 0 by omega]
    · simp
      omega
    · intro a ha
      simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at ha
      rcases ha with rfl|ha|rfl
      · omega
      · exact hb a ha
      · omega
    · simp [hr]
  · rintro ⟨i,l⟩ _ ⟨j,r⟩ _ he
    have ⟨hij,h⟩ := List.cons.inj he
    change i = j at hij
    subst j
    have hl : l = r := List.append_cancel_right h
    subst r
    rfl
  · intro l hl
    obtain ⟨hneq,h⟩ := mem_erase.mp hl
    obtain ⟨hw,hr⟩ := mem_pals.mp h
    obtain ⟨hs,hb⟩ := mem_words.mp hw
    cases List.Palindrome.of_reverse_eq hr with
    | nil =>
      simp only [List.sum_nil] at hs
      simp [center,← hs] at hneq
    | singleton a =>
      simp only [List.sum_singleton] at hs
      have ha := hb a (by simp)
      simp [center,← hs,show a ≠ 0 by omega] at hneq
    | @cons_concat a l hp =>
      have ha := hb a (by simp)
      simp at hs
      refine ⟨⟨a,l⟩,mem_sigma.mpr ⟨mem_Icc.mpr ⟨ha.1,show a ≤ g/2 by omega⟩,
        mem_pals.mpr ⟨mem_words.mpr ⟨show l.sum = g-2*a by omega,?_⟩,hp.reverse_eq⟩⟩,rfl⟩
      intro b h
      exact hb b (by simp [h])

private theorem pal_sum (n g : ℕ) (hn : 2 ≤ n) (hg : g < 2*n) :
    (pals n g).card = (if g < n then 1 else 0) +
      ∑ i ∈ Icc 1 (g/2), (pals n (g-2*i)).card := by
  rw [← strip_pals n g hg]
  by_cases h : g < n
  · rw [if_pos h,add_comm]
    exact (card_erase_add_one ((center_mem n g hn).mpr h)).symm
  · rw [if_neg h,zero_add,erase_eq_of_not_mem (mt (center_mem n g hn).mp h)]

private theorem pal_step (n g : ℕ) (hn : 2 ≤ n) (hg : g+2 < 2*n) :
    (pals n (g+2)).card + (if g < n then 1 else 0) =
      2*(pals n g).card + (if g+2 < n then 1 else 0) := by
  have hi : Icc 1 ((g+2)/2) = insert 1 (Icc 2 ((g+2)/2)) := by
    ext x
    simp only [mem_Icc, mem_insert]
    omega
  have hs : (∑ i ∈ Icc 2 ((g+2)/2), (pals n (g+2-2*i)).card) =
      ∑ i ∈ Icc 1 (g/2), (pals n (g-2*i)).card := by
    refine sum_bij' (fun i _ => i-1) (fun i _ => i+1) ?_ ?_ ?_ ?_ ?_
    · intro i h
      simp at h ⊢
      omega
    · intro i h
      simp at h ⊢
      omega
    · intro i h
      simp at h
      change i-1+1 = i
      omega
    · intro i h
      change i+1-1 = i
      omega
    · intro i h
      simp only [mem_Icc] at h
      rw [show g+2-2*i = g-2*(i-1) by omega]
  rw [pal_sum n (g+2) hn hg, hi, sum_insert (by simp), hs, show g+2-2*1 = g by omega]
  have h := pal_sum n g hn (by omega)
  omega

/-- Bounded palindromes are exactly the unrestricted ones minus those with
a central part at least n. -/
theorem card_pals (n g : ℕ) (hn : 2 ≤ n) (hg : g < 2*n) :
    ((pals n g).card : ℚ) = (2 : ℚ)^(g/2) - if n ≤ g then 2^((g-n)/2) else 0 := by
  induction g using Nat.strong_induction_on with
  | h g ih =>
    match g with
    | 0 =>
      rw [pal_sum n 0 hn (by omega)]
      norm_num [show 0 < n by omega,show ¬ n ≤ 0 by omega]
    | 1 =>
      rw [pal_sum n 1 hn (by omega)]
      norm_num [show 1 < n by omega,show ¬ n ≤ 1 by omega]
    | g+2 =>
      specialize ih g (by omega) (by omega)
      have h := congrArg (Nat.cast : ℕ → ℚ) (pal_step n g hn hg)
      rw [show (g+2)/2 = g/2+1 by omega, pow_succ]
      by_cases h₁ : g+2 < n
      · simp only [if_neg (by omega : ¬ n ≤ g+2), if_neg (by omega : ¬ n ≤ g),
          if_pos h₁, if_pos (by omega : g < n), Nat.cast_add, Nat.cast_mul,
          Nat.cast_one, Nat.cast_ofNat] at h ih ⊢
        linarith
      by_cases h₂ : g < n
      · simp only [if_pos (by omega : n ≤ g+2), if_neg (by omega : ¬ n ≤ g),
          if_neg h₁, if_pos h₂, Nat.cast_add, Nat.cast_mul, Nat.cast_zero,
          Nat.cast_one, Nat.cast_ofNat, show (g+2-n)/2 = 0 by omega, pow_zero] at h ih ⊢
        linarith
      · simp only [if_pos (by omega : n ≤ g+2), if_pos (by omega : n ≤ g),
          if_neg h₁, if_neg h₂, Nat.cast_add, Nat.cast_mul, Nat.cast_zero,
          Nat.cast_ofNat, show (g+2-n)/2 = (g-n)/2+1 by omega] at h ih ⊢
        rw [pow_succ _ ((g-n)/2)]
        linarith

end
end Rhombus.Corona
