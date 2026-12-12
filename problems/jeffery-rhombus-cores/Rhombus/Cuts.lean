import Rhombus.Weights
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Four elementary sums for reflected sectors

The reflection-fixed cores are a square with the lower corner removed.
The boundary receives an extra unit of weight from an empty paired gap.
-/

namespace Rhombus.Corona
open Finset
noncomputable section

def boundary (j : ℕ) (p : Pair) : ℚ := w (p.1+p.2-j)

def D (P j : ℕ) : ℚ := (P:ℚ)^2 - tri j + ((j:ℚ)-1)

def E (P j : ℕ) : ℚ :=
  let h : ℚ := (j/2 : ℕ)
  h*((P:ℚ)-j+2) + h*(h+1)/2

theorem sum_boundary (P j : ℕ) (hj : 1 ≤ j) (hp : j ≤ P) :
    (∑ p ∈ cut P j, boundary j p) = D P j := by
  let L := (cut P j).filter fun z => z.1+z.2 = j
  have hc : L.card = j-1 := by
    have he : L.card = (Icc 1 (j-1)).card := by
      refine card_bij' (fun p _ => p.1) (fun x _ => (x,j-x)) ?_ ?_ ?_ ?_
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
    simpa [Nat.card_Icc] using he
  calc
    _ = ∑ p ∈ cut P j, ((1 : ℚ) + if p.1+p.2 = j then 1 else 0) := by
      apply sum_congr rfl
      rintro ⟨a,b⟩ h
      simp only [mem_cut] at h
      by_cases he : a+b = j
      · norm_num [boundary,w,he]
      · simp [boundary,w,he,show a+b-j ≠ 0 by omega]
    _ = _ := by
      rw [sum_add_distrib,← sum_filter]
      change (∑ _ ∈ cut P j, (1:ℚ)) + (∑ _ ∈ L, (1:ℚ)) = _
      simp only [sum_const,nsmul_eq_mul,mul_one,hc,card_cut P j hj (by omega),
        Nat.cast_sub hj,Nat.cast_one,D]

private theorem boundary_row (P j x : ℕ) (hp : j ≤ P) (hx : x ∈ Icc 1 (j/2)) :
    (∑ y ∈ Icc (j-x) P, boundary j (x,y)) = (P:ℚ)-j+2+x := by
  simp only [mem_Icc] at hx
  calc
    _ = ∑ y ∈ Icc (j-x) P, ((1:ℚ) + if y = j-x then 1 else 0) := by
      apply sum_congr rfl
      intro y hy
      simp only [mem_Icc] at hy
      by_cases he : y = j-x
      · norm_num [boundary,w,he,show x+(j-x)-j = 0 by omega]
      · simp [boundary,w,he,show x+y-j ≠ 0 by omega]
    _ = _ := by
      rw [sum_add_distrib, sum_const, Nat.card_Icc, nsmul_eq_mul,
        Nat.cast_sub (by omega : j-x ≤ P+1), Nat.cast_sub (by omega : x ≤ j)]
      simp [show j-x ≤ P by omega]
      ring

private theorem consecutive (h : ℕ) :
    (∑ x ∈ Icc 1 h, (x:ℚ)) = (h:ℚ)*(h+1)/2 := by
  induction h with
  | zero => norm_num
  | succ h ih =>
    rw [← Nat.Icc_insert_succ_right (by omega : 1 ≤ h+1),sum_insert (by simp),ih]
    push_cast
    ring

theorem sum_first_half (P j : ℕ) (hp : j ≤ P) :
    (∑ p ∈ (cut P j).filter (fun p => p.1 ≤ j/2), boundary j p) = E P j := by
  rw [sum_finset_product _ (Icc 1 (j/2)) (fun x => Icc (j-x) P) (by
    rintro ⟨a,b⟩
    simp
    omega)]
  rw [sum_congr rfl (boundary_row P j · hp ·),sum_add_distrib,sum_const,Nat.card_Icc,
    Nat.add_sub_cancel,nsmul_eq_mul,consecutive]
  rfl

theorem sum_second_half (P j : ℕ) (hp : j ≤ P) :
    (∑ p ∈ (cut P j).filter (fun p => p.2 ≤ j/2), boundary j p) = E P j := by
  rw [← sum_first_half P j hp]
  refine sum_bij' (fun p _ => p.swap) (fun p _ => p.swap) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨a,b⟩ h
    simp at h ⊢
    omega
  · rintro ⟨a,b⟩ h
    simp at h ⊢
    omega
  · intros; rfl
  · intros; rfl
  · rintro ⟨a,b⟩ _
    simp [boundary,add_comm]

theorem sum_both_halves (P j : ℕ) (hj : 1 ≤ j) (hp : j ≤ P) :
    (∑ p ∈ (cut P j).filter (fun p => p.1 ≤ j/2 ∧ p.2 ≤ j/2), boundary j p) =
      if j%2 = 0 then 2 else 0 := by
  by_cases he : j%2 = 0
  · have hs : (cut P j).filter (fun p => p.1 ≤ j/2 ∧ p.2 ≤ j/2) = {(j/2,j/2)} := by
      ext ⟨a,b⟩
      simp
      omega
    rw [hs, sum_singleton,if_pos he]
    simp [boundary,w,show j/2+j/2-j = 0 by omega]
  · have hs : (cut P j).filter (fun p => p.1 ≤ j/2 ∧ p.2 ≤ j/2) = ∅ := by
      ext ⟨a,b⟩
      simp
      omega
    rw [hs,sum_empty,if_neg he]

theorem full_corner (n j : ℕ) (hj : 1 ≤ j) (hn : j < n) :
    ((cut ((n+j)/2) j).filter (fun p => p.1+p.2-j = n)).card =
      if (n+j)%2 = 0 then 1 else 0 := by
  by_cases he : (n+j)%2 = 0
  · have hs : (cut ((n+j)/2) j).filter (fun p => p.1+p.2-j = n) =
        {((n+j)/2,(n+j)/2)} := by
      ext ⟨a,b⟩
      simp
      omega
    rw [hs,card_singleton,if_pos he]
  · have hs : (cut ((n+j)/2) j).filter (fun p => p.1+p.2-j = n) = ∅ := by
      ext ⟨a,b⟩
      simp
      omega
    rw [hs,card_empty,if_neg he]

end
end Rhombus.Corona
