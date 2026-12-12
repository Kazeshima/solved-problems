import Toothpick.Tips

/-!
Only the left and down cases can use the special east input.
The rightward case is stated off the wall.
-/

namespace Toothpick

open Block

variable (s : Bool) (n : ℕ) {x y : ℤ}

theorem lobes_left (h : x ≤ y) (he : (x+y)%2 = 0) :
    Lobes (Q s (n+2)) (x-1) y .left ↔
      T n x y ∧ T n (x-1) (y-1) ∧ T n (x-1) (y+1) ∧
        eastInput n (x-1) (y-1) ∧ T n x (y+1) := by
  rw [Lobes, below_nw s n h he, q_side s n (x := x) (y := y+1) (by omega),
      q_side s n (x := x-1) (y := y) (by omega),
      q_side s n (x := x-1) (y := y-1) (by omega),
      q_side s n (x := x-1) (y := y+1) (by omega),
      sheet_odd n (by omega), sheet_odd n (by omega),
      sheet_even n (by omega), sheet_even n (by omega)]
  simp [rows, cols, off_east n (x := x-1) (y := y+1) (by omega)]

theorem lobes_right (h : x < y) (he : (x+y)%2 = 0) :
    Lobes (Q s (n+2)) (x-1) y .right ↔
      T n x y ∧ T n (x+1) (y-1) ∧ T n (x+1) (y+1) ∧
        T n x (y-1) ∧ T n x (y+1) := by
  rw [Lobes, show x-1+1 = x+1-1 by omega,
      q_side s n (x := x) (y := y-1) (by omega),
      q_side s n (x := x) (y := y+1) (by omega),
      q_side s n (x := x+1) (y := y) (by omega),
      q_side s n (x := x+1) (y := y-1) (by omega),
      q_side s n (x := x+1) (y := y+1) (by omega),
      sheet_odd n (by omega), sheet_odd n (by omega), sheet_odd n (by omega),
      sheet_even n (by omega), sheet_even n (by omega)]
  simp [rows, cols]

theorem lobes_up (h : x ≤ y) (ho : (x+y)%2 = 1) :
    Lobes (Q s (n+2)) (x-1) y .up ↔
      T n x y ∧ T n (x-1) (y+1) ∧ T n (x+1) (y+1) ∧
        T n (x-1) y ∧ T n (x+1) y := by
  rw [Lobes, show x-1+1 = x+1-1 by omega,
      q_side s n (x := x-1) (y := y) (by omega),
      q_side s n (x := x+1) (y := y) (by omega),
      q_side s n (x := x) (y := y+1) (by omega),
      q_side s n (x := x-1) (y := y+1) (by omega),
      q_side s n (x := x+1) (y := y+1) (by omega),
      sheet_even n (by omega), sheet_even n (by omega), sheet_even n (by omega),
      sheet_odd n (by omega), sheet_odd n (by omega)]
  simp [rows, cols, off_east n (x := x-1) (y := y) (by omega),
    off_east n (x := x) (y := y+1) (by omega)]

theorem lobes_down (h : x ≤ y) (ho : (x+y)%2 = 1) :
    Lobes (Q s (n+2)) (x-1) y .down ↔
      T n x y ∧ T n (x-1) (y-1) ∧ eastInput n x (y-1) ∧
        T n (x-1) y ∧ T n (x+1) y := by
  rw [Lobes, show x-1+1 = x+1-1 by omega,
      below_nw s n (x := x+1) (y := y) (by omega) (by omega),
      q_side s n (x := x-1) (y := y) (by omega),
      q_side s n (x := x+1) (y := y) (by omega),
      q_side s n (x := x) (y := y-1) (by omega),
      q_side s n (x := x-1) (y := y-1) (by omega),
      sheet_even n (by omega), sheet_even n (by omega), sheet_even n (by omega),
      sheet_odd n (by omega)]
  simp [rows, cols, off_east n (x := x-1) (y := y) (by omega)]

end Toothpick
