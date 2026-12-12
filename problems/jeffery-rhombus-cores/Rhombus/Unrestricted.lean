import Rhombus.Sectors

/-!
# Four unrestricted composition factors

Across the two alternating pairs of vertices at least one pair has both
gaps strictly positive. Its two base weights are thus both one, even when
the other pair fails Jeffery's core test.
-/

namespace Rhombus.Corona
open Finset
noncomputable section

def W (n j : ℚ) : ℚ := (n-1)^2 - tri j + (j-1)

def mainTerm (n t u : ℚ) : ℚ := W n t ^ 2 + W n u ^ 2 - (n-1)^4

private theorem sum_base (n t u : ℕ) (hn : n = t+u) (hu : 1 ≤ u) :
    (∑ p ∈ box (n-1), base t p.1 p.2) = W n u := by
  let L := (box (n-1)).filter fun p => p.1+t = p.2
  have hc : L.card = u-1 := by
    have hh : L.card = (Icc 1 (u-1)).card := by
      refine card_bij' (fun p _ => p.1) (fun x _ => (x,x+t)) ?_ ?_ ?_ ?_
      · rintro ⟨a,b⟩ h
        simp [L] at h ⊢
        omega
      · intro x h
        simp [L] at h ⊢
        omega
      · rintro ⟨a,b⟩ h
        simp [L] at h ⊢
        omega
      · intros; rfl
    simpa [Nat.card_Icc] using hh
  calc
    _ = ∑ p ∈ box (n-1), ((if p.2 ≤ p.1+t then (1 : ℚ) else 0) +
        if p.1+t = p.2 then 1 else 0) := by
      apply sum_congr rfl
      rintro ⟨a,b⟩ _
      rcases lt_trichotomy (a+t) b with h|h|h
      · simp [base,h.ne,not_le_of_gt h]
      · norm_num [base,h,w]
      · simp [base,h.ne',h.le,w,show a+t-b ≠ 0 by omega]
    _ = _ := by
      rw [sum_add_distrib, ← sum_filter, ← sum_filter]
      change (∑ _ ∈ band n t, (1 : ℚ)) + (∑ _ ∈ L, (1 : ℚ)) = _
      simp only [sum_const, nsmul_eq_mul, mul_one, hc, card_band n t (by omega),
        Nat.cast_sub hu, Nat.cast_one, W]
      rw [show (n : ℚ) - t = u by exact sub_eq_iff_eq_add.mpr (by exact_mod_cast (by omega : n = u+t))]

private theorem sum_pair (n t u : ℕ) (hn : n = t+u) (hu : 1 ≤ u) :
    (∑ p ∈ box (n-1) ×ˢ box (n-1), base t p.1.1 p.1.2 * base t p.2.1 p.2.2) =
    W n u ^ 2 := by
  rw [sum_product, sq, ← sum_base n t u hn hu, sum_mul]
  apply sum_congr rfl
  intro p _
  rw [mul_sum]

private theorem sum_pair_shift (n t u : ℕ) (hn : n = t+u) (hu : 1 ≤ u) :
    (∑ p ∈ box (n-1) ×ˢ box (n-1), base t p.2.2 p.1.1 * base t p.1.2 p.2.1) =
    W n u ^ 2 := by
  rw [← sum_pair n t u hn hu]
  refine sum_bij' (fun p _ => spin 3 p) (fun p _ => spin 1 p) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨a,b⟩,c,d⟩ h
    simp [spin] at h ⊢
    omega
  · rintro ⟨⟨a,b⟩,c,d⟩ h
    simp [spin] at h ⊢
    omega
  · intros; rfl
  · intros; rfl
  · intros; rfl

private theorem base_eq_one (t x y : ℕ) (h : y < x+t) : base t x y = 1 := by
  simp [base,h.le,w,show x+t-y ≠ 0 by omega]

theorem sum_noneLong (n t u : ℕ) (hn : n = t+u) (ht : 1 ≤ t) (hu : 1 ≤ u) :
    (∑ p ∈ cores n t, noneLong t u p) = mainTerm n t u := by
  let B := box (n-1) ×ˢ box (n-1)
  have he : (∑ p ∈ cores n t, noneLong t u p) = ∑ p ∈ B, noneLong t u p := by
    refine sum_subset (filter_subset _ _) ?_
    rintro ⟨⟨a,b⟩,c,d⟩ h h'
    have hbad : ¬ (a ≤ d+t ∧ b ≤ a+u ∧ c ≤ b+t ∧ d ≤ c+u) := by
      intro hh
      apply h'
      apply mem_filter.mpr
      exact ⟨h,by simpa only [show n-t = u by omega] using hh⟩
    push_neg at hbad
    simp only [noneLong,base]
    split_ifs <;> first | omega | simp
  rw [he]
  calc
    _ = ∑ p ∈ B, (base u p.1.1 p.1.2 * base u p.2.1 p.2.2 +
      base t p.2.2 p.1.1 * base t p.1.2 p.2.1 - 1) := by
      apply sum_congr rfl
      rintro ⟨⟨a,b⟩,c,d⟩ h
      simp [B] at h
      have hh : (a < d+t ∧ c < b+t) ∨ (b < a+u ∧ d < c+u) := by omega
      rcases hh with h|h
      · simp [noneLong,base_eq_one t d a h.1,base_eq_one t b c h.2]
      · simp [noneLong,base_eq_one u a b h.1,base_eq_one u c d h.2]
    _ = _ := by
      unfold B mainTerm
      rw [sum_sub_distrib, sum_add_distrib, sum_pair n u t (by omega) ht,
          sum_pair_shift n t u hn hu, sum_const, card_product, card_box, nsmul_eq_mul]
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      ring

end
end Rhombus.Corona
