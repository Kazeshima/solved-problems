import Rhombus.Weights
import Rhombus.Action

/-!
# Four sectors in cyclic order

The functions `noneLong`, `oneLong` and `twoLong` represent terms of degrees
zero, one and two in the product of the four normalized correction factors.
Only opposite positions can contribute simultaneous corrections.
-/

namespace Rhombus.Corona
open Finset
noncomputable section

def base (t x y : ℕ) : ℚ := if y ≤ x+t then w (x+t-y) else 0

def noneLong (t u : ℕ) (p : Quad) : ℚ :=
  base t p.2.2 p.1.1 * base u p.1.1 p.1.2 * base t p.1.2 p.2.1 * base u p.2.1 p.2.2

def oneLong (n t u : ℕ) (p : Quad) : ℚ :=
  correction n (p.2.2+t-p.1.1) * w (p.1.1+u-p.1.2) *
    w (p.1.2+t-p.2.1) * w (p.2.1+u-p.2.2)

def twoLong (n t u : ℕ) (p : Quad) : ℚ :=
  correction n (p.2.2+t-p.1.1) * w (p.1.1+u-p.1.2) *
    correction n (p.1.2+t-p.2.1) * w (p.2.1+u-p.2.2)

/-- A shift through one sector exchanges the two complementary thresholds. -/
theorem sum_spin (n t u : ℕ) (hn : n = t+u) (f : Quad → ℚ) :
    (∑ p ∈ cores n t, f (spin 1 p)) = ∑ p ∈ cores n u, f p := by
  refine sum_bij' (fun p _ => spin 1 p) (fun p _ => spin 3 p) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨a,b⟩,c,d⟩ h
    simp [spin] at h ⊢
    omega
  · rintro ⟨⟨a,b⟩,c,d⟩ h
    simp [spin] at h ⊢
    omega
  · intros; rfl
  · intros; rfl
  · intros; rfl

theorem sum_spin_two (n t : ℕ) (f : Quad → ℚ) :
    (∑ p ∈ cores n t, f (spin 2 p)) = ∑ p ∈ cores n t, f p := by
  refine sum_bij' (fun p _ => spin 2 p) (fun p _ => spin 2 p) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨a,b⟩,c,d⟩ h
    simp [spin] at h ⊢
    omega
  · rintro ⟨⟨a,b⟩,c,d⟩ h
    simp [spin] at h ⊢
    omega
  · intros; rfl
  · intros; rfl
  · intros; rfl

theorem sum_spin_three (n t u : ℕ) (hn : n = t+u) (f : Quad → ℚ) :
    (∑ p ∈ cores n t, f (spin 3 p)) = ∑ p ∈ cores n u, f p := by
  exact (sum_spin_two n t (fun q => f (spin 1 q))).trans (sum_spin n t u hn f)

/-- Two long gaps at opposite vertices exhaust the total free angle. -/
theorem sum_twoLong (n t u : ℕ) (hn : n = t+u) (ht : 1 ≤ t) (hu : 1 ≤ u) :
    (∑ p ∈ cores n t, twoLong n t u p) = 16*((t : ℚ)-1) := by
  let S := (cores n t).filter fun p => n ≤ p.2.2+t-p.1.1 ∧ n ≤ p.1.2+t-p.2.1
  have hh : (∑ p ∈ S, twoLong n t u p) = ∑ _ ∈ Icc 1 (t-1), (16 : ℚ) := by
    refine sum_bij' (fun p _ => p.1.1) (fun x _ => ((x,x+u),(x,x+u))) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨⟨a,b⟩,c,d⟩ h
      simp [S] at h ⊢
      omega
    · intro x h
      simp [S] at h ⊢
      omega
    · rintro ⟨⟨a,b⟩,c,d⟩ h
      simp [S] at h ⊢
      omega
    · intros; rfl
    · rintro ⟨⟨a,b⟩,c,d⟩ h
      simp [S] at h
      norm_num [twoLong, show d+t-a = n by omega, show b+t-c = n by omega,
        show a+u-b = 0 by omega, show c+u-d = 0 by omega, w, correction]
  have hsub : S ⊆ cores n t := filter_subset _ _
  rw [← sum_subset hsub, hh, sum_const, Nat.card_Icc, Nat.add_sub_cancel,
    nsmul_eq_mul, Nat.cast_sub ht, Nat.cast_one, mul_comm]
  rintro ⟨⟨a,b⟩,c,d⟩ h hp
  have hs : ¬ (n ≤ d+t-a ∧ n ≤ b+t-c) := fun he => hp (mem_filter.mpr ⟨h,he⟩)
  by_cases ha : n ≤ d+t-a
  · simp [twoLong,correction,show ¬ n ≤ b+t-c from fun hb => hs ⟨ha,hb⟩]
  · simp [twoLong,correction,ha]

end
end Rhombus.Corona
