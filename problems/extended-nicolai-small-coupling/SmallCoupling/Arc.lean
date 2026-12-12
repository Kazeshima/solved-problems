import Mathlib.Data.Int.Interval
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel

/-! Intervals on a cyclic lattice. All cardinal bounds allow wraparound. -/

namespace SmallCoupling

variable {n : ℕ} {i j : ZMod n} {l r u v : ℕ}

def arc (i : ZMod n) (l r : ℕ) :=
  (Finset.Icc (-(l:ℤ)) (r:ℤ)).image fun t : ℤ => i+t

theorem mem_arc : j ∈ arc i l r ↔ ∃ z : ℤ, -(l:ℤ) ≤ z ∧ z ≤ r ∧ i+z = j := by
  simp [arc, and_assoc]

theorem arc_card : (arc i l r).card ≤ l+r+1 := by
  apply Finset.card_image_le.trans
  rw [Int.card_Icc]
  omega

theorem center : i ∈ arc i l r :=
  mem_arc.mpr ⟨0, by omega, by omega, by simp⟩

theorem right (h : 0 < r) : i+1 ∈ arc i l r :=
  mem_arc.mpr ⟨1, by omega, by omega, by simp⟩

theorem left (h : 0 < l) : i-1 ∈ arc i l r :=
  mem_arc.mpr ⟨-1, by omega, by omega, by simp [sub_eq_add_neg]⟩

theorem farRight (h : 2 ≤ r) : i+1+1 ∈ arc i l r :=
  mem_arc.mpr ⟨1+1, by omega, by omega, by rw [Int.cast_add, Int.cast_one, add_assoc]⟩

theorem arc_mono (hl : l ≤ u) (hr : r ≤ v) : arc i l r ⊆ arc i u v := by
  intro t ht
  obtain ⟨z,h,h',e⟩ := mem_arc.mp ht
  exact mem_arc.mpr ⟨z,by omega,by omega,e⟩

theorem arc_apart (h : j ∉ arc i (l+v) (r+u)) :
    Disjoint (arc i l r) (arc j u v) := by
  refine Finset.disjoint_left.mpr fun k a b => h ?_
  obtain ⟨z,hz,hz',ez⟩ := mem_arc.mp a
  obtain ⟨w,hw,hw',ew⟩ := mem_arc.mp b
  refine mem_arc.mpr ⟨z-w,by omega,by omega,?_⟩
  rw [Int.cast_sub, ← add_sub_assoc, ez, ← ew, add_sub_cancel_right]

theorem arc_extend (h : j ∈ arc i (l+v) (r+u)) :
    arc j u v ⊆ arc i (l+v+u) (r+u+v) := by
  intro k hk
  obtain ⟨z,hz,hz',ez⟩ := mem_arc.mp h
  obtain ⟨w,hw,hw',ew⟩ := mem_arc.mp hk
  exact mem_arc.mpr ⟨z+w,by omega,by omega,by rw [Int.cast_add, ← add_assoc, ez, ew]⟩

end SmallCoupling
