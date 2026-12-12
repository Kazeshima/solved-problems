import Toothpick.Shapes

/-! Reading individual heart tips and the northwest component just below a site. -/

namespace Toothpick

open Block

variable (s : Bool) (n : ℕ) {x y : ℤ}

theorem tip_left (h : x ≤ y) :
    Tip (Q s (n+2) (x-1) y) .left ↔ (x+y)%2 = 0 ∧ eastInput n x y ∧ ¬T n (x-1) y := by
  rw [q_side s n h]
  by_cases he : (x+y)%2 = 0
  · have ho : (x+y)%2 ≠ 1 := by omega
    simp [sheet_even n he, Tip, cols, he, ho]
  · have ho : (x+y)%2 = 1 := by omega
    simp [sheet_odd n ho, Tip, rows, he, ho]
    tauto

theorem tip_right (h : x ≤ y) :
    Tip (Q s (n+2) (x-1) y) .right ↔ (x+y)%2 = 0 ∧ T n (x-1) y ∧ ¬eastInput n x y := by
  rw [q_side s n h]
  by_cases he : (x+y)%2 = 0
  · have ho : (x+y)%2 ≠ 1 := by omega
    simp [sheet_even n he, Tip, cols, he, ho]
  · have ho : (x+y)%2 = 1 := by omega
    simp [sheet_odd n ho, Tip, rows, he, ho]
    tauto

theorem tip_up (h : x ≤ y) :
    Tip (Q s (n+2) (x-1) y) .up ↔ (x+y)%2 = 1 ∧ T n x (y-1) ∧ ¬T n x (y+1) := by
  rw [q_side s n h]
  by_cases he : (x+y)%2 = 0
  · have ho : (x+y)%2 ≠ 1 := by omega
    simp [sheet_even n he, Tip, cols, he, ho]
    tauto
  · have ho : (x+y)%2 = 1 := by omega
    simp [sheet_odd n ho, Tip, rows, he, ho]

theorem tip_down (h : x ≤ y) :
    Tip (Q s (n+2) (x-1) y) .down ↔ (x+y)%2 = 1 ∧ T n x (y+1) ∧ ¬T n x (y-1) := by
  rw [q_side s n h]
  by_cases he : (x+y)%2 = 0
  · have ho : (x+y)%2 ≠ 1 := by omega
    simp [sheet_even n he, Tip, cols, he, ho]
    tauto
  · have ho : (x+y)%2 = 1 := by omega
    simp [sheet_odd n ho, Tip, rows, he, ho]

theorem below_nw (h : x ≤ y) (he : (x+y)%2 = 0) :
    (Q s (n+2) (x-1) (y-1)).nw ↔ T n x y := by
  by_cases hw : x = y
  · subst x
    rw [q_line]
    simp only [seam, show y-1+1 = y by omega]
  · rw [q_side s n (by omega), sheet_odd n (by omega)]
    simp only [rows, show y-1+1 = y by omega]

end Toothpick
