import Rhombus.Weights
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Weighted compositions into three parts with two upper bounds

An empty part has weight two. Removing a triangular corner of the domain
forces one part to be positive, leaving only two weights in that corner.
-/

namespace Rhombus.Corona
open Finset
noncomputable section

def triangle (r : ℕ) : Finset Pair :=
  (range (r+1) ×ˢ range (r+1)).filter fun p => p.1 + p.2 ≤ r

@[simp] theorem mem_triangle {r a b : ℕ} :
    (a,b) ∈ triangle r ↔ a+b ≤ r := by
  simp [triangle]
  omega

def cap (r P S : ℕ) : Finset Pair :=
  (triangle r).filter fun p => p.1 ≤ P ∧ p.2 ≤ S

@[simp] theorem mem_cap {r P S a b : ℕ} :
    (a,b) ∈ cap r P S ↔ a+b ≤ r ∧ a ≤ P ∧ b ≤ S := by
  simp [cap]

def U (r : ℚ) : ℚ := (r^2 + 7*r + 8)/2
def T (r : ℚ) : ℚ := (r^2 + 9*r + 14)/2

def three (r : ℕ) (p : Pair) : ℚ := w p.1 * w p.2 * w (r - (p.1+p.2))

private theorem sum_edge (r : ℕ) (hr : 1 ≤ r) :
    (∑ p ∈ antidiagonal r, w p.1 * w p.2) = (r : ℚ) + 3 := by
  calc
    _ = ∑ p ∈ antidiagonal r, ((1 : ℚ) + (if p = (0,r) then 1 else 0) +
        (if p = (r,0) then 1 else 0)) := by
      apply sum_congr rfl
      rintro ⟨a,b⟩ h
      simp only [mem_antidiagonal] at h
      by_cases ha : a = 0
      · have hb : b = r := by omega
        norm_num [ha, hb, w, show r ≠ 0 by omega]
      by_cases hb : b = 0
      · have he : a = r := by omega
        norm_num [he, hb, w, show r ≠ 0 by omega]
      simp [ha,hb,w]
    _ = _ := by
      simp [sum_add_distrib]
      ring

theorem sum_triangle (r : ℕ) :
    (∑ p ∈ triangle r, w p.1 * w p.2) = U r := by
  induction r with
  | zero =>
    have h : triangle 0 = {(0,0)} := by
      ext ⟨a,b⟩
      simp
    rw [h]
    norm_num [w,U]
  | succ r ih =>
    have hu : triangle (r+1) = triangle r ∪ antidiagonal (r+1) := by
      ext ⟨a,b⟩
      simp
      omega
    have hd : Disjoint (triangle r) (antidiagonal (r+1)) := by
      rw [disjoint_left]
      rintro ⟨a,b⟩ h h'
      simp at h h'
      omega
    rw [hu, sum_union hd, ih, sum_edge (r+1) (by omega)]
    unfold U
    push_cast
    ring

theorem sum_three (r : ℕ) (hr : 1 ≤ r) :
    (∑ p ∈ triangle r, three r p) = T r := by
  have he : (triangle r).filter (fun p => p.1+p.2 = r) = antidiagonal r := by
    ext ⟨a,b⟩
    simp
    omega
  calc
    _ = ∑ p ∈ triangle r, (w p.1 * w p.2 +
        if p.1+p.2 = r then w p.1 * w p.2 else 0) := by
      apply sum_congr rfl
      rintro ⟨a,b⟩ h
      simp only [mem_triangle] at h
      by_cases hs : a+b = r
      · simp [three,hs,show w 0 = 2 by simp [w]]
        ring
      have hw : w (r-(a+b)) = 1 := by simp [w,show r-(a+b) ≠ 0 by omega]
      simp [three,hs,hw]
    _ = _ := by
      rw [sum_add_distrib, ← sum_filter, he, sum_triangle, sum_edge r hr]
      unfold U T
      ring

private theorem first_corner (r P : ℕ) (hp : P < r) :
    (∑ p ∈ (triangle r).filter (fun p => P < p.1), three r p) = U ((r-P-1 : ℕ) : ℚ) := by
  rw [← sum_triangle (r-P-1)]
  refine sum_bij' (fun p _ => (r-(p.1+p.2),p.2))
    (fun p _ => (r-(p.1+p.2),p.2)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨a,b⟩ h
    simp at h ⊢
    omega
  · rintro ⟨a,b⟩ h
    simp at h ⊢
    omega
  · rintro ⟨a,b⟩ h
    simp at h ⊢
    omega
  · rintro ⟨a,b⟩ h
    simp at h ⊢
    omega
  · rintro ⟨a,b⟩ h
    simp at h
    have ha : w a = 1 := by simp [w,show a ≠ 0 by omega]
    simp [three,ha,mul_comm]

private theorem second_corner (r S : ℕ) (hs : S < r) :
    (∑ p ∈ (triangle r).filter (fun p => S < p.2), three r p) = U ((r-S-1 : ℕ) : ℚ) := by
  rw [← first_corner r S hs]
  refine sum_bij' (fun p _ => p.swap) (fun p _ => p.swap) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨a,b⟩ h
    simp at h ⊢
    omega
  · rintro ⟨a,b⟩ h
    simp at h ⊢
    omega
  · intros; rfl
  · intros; rfl
  · rintro ⟨a,b⟩ h
    simp [three,add_comm,mul_comm]

/-- Capping two parts removes disjoint corners when `r < P+S+2`. -/
theorem sum_cap (r P S : ℕ) (hp : P < r) (hs : S < r) (hr : r < P+S+2) :
    (∑ p ∈ cap r P S, three r p) = T r - U ((r-P-1 : ℕ) : ℚ) - U ((r-S-1 : ℕ) : ℚ) := by
  let A := (triangle r).filter (fun p => P < p.1)
  let B := (triangle r).filter (fun p => S < p.2)
  have he : triangle r = cap r P S ∪ (A ∪ B) := by
    ext ⟨a,b⟩
    simp [A,B]
    omega
  have hd : Disjoint (cap r P S) (A ∪ B) := by
    rw [disjoint_left]
    rintro ⟨a,b⟩ h h'
    simp [A,B] at h h'
    omega
  have hd' : Disjoint A B := by
    rw [disjoint_left]
    rintro ⟨a,b⟩ h h'
    simp [A,B] at h h'
    omega
  have h := sum_three r (by omega)
  rw [he, sum_union hd, sum_union hd'] at h
  unfold A B at h
  rw [first_corner r P hp, second_corner r S hs] at h
  linarith

end
end Rhombus.Corona
