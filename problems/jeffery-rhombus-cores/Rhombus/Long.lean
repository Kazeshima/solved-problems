import Rhombus.Penalty
import Rhombus.Sectors

/-!
# The bijection at a specified long vertex

The coordinates of a slice are ((m,x),(p,s)). Here m encodes the excess
above n, x is the first tile index and p,s are the two neighboring gaps.
-/

namespace Rhombus.Corona
open Finset
noncomputable section

def rows (t : ℕ) : Finset Pair := (box (t-1)).filter fun z => z.2 ≤ z.1

def slices (t u : ℕ) : Finset Quad :=
  (rows t ×ˢ (range (t+u+1) ×ˢ range (t+u+1))).filter fun z =>
    z.2 ∈ cap (u+1+z.1.1) (u+z.1.2-1) (u+z.1.1-z.1.2)

@[simp] theorem mem_rows {t m x : ℕ} :
    (m,x) ∈ rows t ↔ (1 ≤ m ∧ m ≤ t-1) ∧ (1 ≤ x ∧ x ≤ m) := by
  simp [rows]
  omega

@[simp] theorem mem_slices {t u m x p s : ℕ} :
    ((m,x),(p,s)) ∈ slices t u ↔
      (1 ≤ m ∧ m ≤ t-1) ∧ (1 ≤ x ∧ x ≤ m) ∧
        p+s ≤ u+1+m ∧ p ≤ u+x-1 ∧ s ≤ u+m-x := by
  simp [slices]
  omega

def sliceWeight (t u : ℕ) (z : Quad) : ℚ :=
  ((t : ℚ)+1-z.1.1) * three (u+1+z.1.1) z.2

private theorem sum_sliceWeight (t u : ℕ) (ht : 1 ≤ t) (hu : 1 ≤ u) :
    (∑ z ∈ slices t u, sliceWeight t u z) = penalty t u := by
  rw [sum_finset_product (slices t u) (rows t)
    (fun p => cap (u+1+p.1) (u+p.2-1) (u+p.1-p.2)) (by
      rintro ⟨⟨m,x⟩,p,s⟩
      simp [and_assoc])]
  rw [sum_finset_product (rows t) (Icc 1 (t-1)) (fun m => Icc 1 m) (by
      rintro ⟨m,x⟩
      simp)]
  exact sum_penalty t u ht hu

def encode (n u : ℕ) (z : Quad) : Quad :=
  ((n-1+z.1.1-z.2.2,z.1.1), (z.1.1+u-z.1.2,z.2.1+u-z.2.2))

def decode (n t u : ℕ) (z : Quad) : Quad :=
  ((z.1.2,u+z.1.2-z.2.1), (t-1-z.1.1+z.1.2+z.2.2,n-1-z.1.1+z.1.2))

set_option maxHeartbeats 600000 in
theorem sum_oneLong (n t u : ℕ) (hn : n = t+u) (ht : 1 ≤ t) (hu : 1 ≤ u) :
    (∑ z ∈ cores n t, oneLong n t u z) = penalty t u := by
  let S := (cores n t).filter fun z => n ≤ z.2.2+t-z.1.1
  have he : (∑ z ∈ S, oneLong n t u z) = ∑ z ∈ cores n t, oneLong n t u z := by
    refine sum_subset (filter_subset _ _) ?_
    intro z h hz
    have hs : ¬ n ≤ z.2.2+t-z.1.1 := fun hh => hz (mem_filter.mpr ⟨h,hh⟩)
    simp [oneLong,correction,hs]
  rw [← he, ← sum_sliceWeight t u ht hu]
  refine sum_bij' (fun z _ => encode n u z) (fun z _ => decode n t u z) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨a,b⟩,c,d⟩ h
    simp [S,encode] at h ⊢
    omega
  · rintro ⟨⟨m,x⟩,p,s⟩ h
    simp [S,decode] at h ⊢
    omega
  · rintro ⟨⟨a,b⟩,c,d⟩ h
    simp [S,encode,decode] at h ⊢
    omega
  · rintro ⟨⟨m,x⟩,p,s⟩ h
    simp [encode,decode] at h ⊢
    omega
  · rintro ⟨⟨a,b⟩,c,d⟩ h
    simp [S] at h
    have hc : correction n (d+t-a) = (t : ℚ)+1-((n-1+a-d : ℕ) : ℚ) := by
      rw [correction, if_pos (by omega)]
      have hh : d+t-a-n + (n-1+a-d) = t-1 := by omega
      have hh' := congrArg (Nat.cast : ℕ → ℚ) hh
      rw [Nat.cast_add, Nat.cast_sub ht, Nat.cast_one] at hh'
      linarith
    have hg : u+1+(n-1+a-d) - ((a+u-b)+(c+u-d)) = b+t-c := by omega
    simp only [oneLong,sliceWeight,encode,three,hc,hg]
    ring

end
end Rhombus.Corona
