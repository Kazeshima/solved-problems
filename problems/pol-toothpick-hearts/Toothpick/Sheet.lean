import Toothpick.Arcs
import Toothpick.Gate

/-!
The half-plane u < v of Q at time n+2 uses ordinary coordinates
x = u+1, y = v. The separate diagonal u = v is called the seam.
-/

namespace Toothpick

open Block

def sheet (n : ℕ) (x y : ℤ) : Block :=
  if (x+y)%2 = 0 then cols (T n (x-1) y) (eastInput n x y)
  else rows (T n x (y-1)) (T n x (y+1))

def seam (n : ℕ) (i : ℤ) : Block :=
  let p := T n (i+1) (i+1)
  ⟨i = 0, p, p, p⟩

theorem sheet_even (n : ℕ) {x y : ℤ} (he : (x+y)%2 = 0) :
    sheet n x y = cols (T n (x-1) y) (eastInput n x y) := by
  rw [sheet, if_pos he]

theorem sheet_odd (n : ℕ) {x y : ℤ} (ho : (x+y)%2 = 1) :
    sheet n x y = rows (T n x (y-1)) (T n x (y+1)) := by
  rw [sheet, if_neg (by omega)]

theorem no_east (n : ℕ) {x y : ℤ} (he : (x+y)%2 = 0) :
    ¬(sheet n x y).east := by simp [sheet_even n he, east, cols]

theorem no_west (n : ℕ) {x y : ℤ} (he : (x+y)%2 = 0) :
    ¬(sheet n x y).west := by simp [sheet_even n he, west, cols]

theorem no_south (n : ℕ) {x y : ℤ} (ho : (x+y)%2 = 1) :
    ¬(sheet n x y).south := by simp [sheet_odd n ho, south, rows]

theorem no_north (n : ℕ) {x y : ℤ} (ho : (x+y)%2 = 1) :
    ¬(sheet n x y).north := by simp [sheet_odd n ho, north, rows]

theorem reached_north (n : ℕ) {x y : ℤ} (he : (x+y)%2 = 0) :
    T (n+1) x y ↔ T n x y ∨ (sheet n x y).north := by
  rw [sheet_even n he]
  exact column_passage n he

theorem reached_south (n : ℕ) {x y : ℤ} (he : (x+y)%2 = 0) :
    T (n+1) x y ↔ T n x y ∨ (sheet n x y).south := by
  rw [sheet_even n he]
  exact column_passage n he

theorem reached_east (n : ℕ) {x y : ℤ} (ho : (x+y)%2 = 1) :
    T (n+1) x y ↔ T n x y ∨ (sheet n x y).east := by
  rw [sheet_odd n ho]
  exact t_horizontal n ho

theorem reached_west (n : ℕ) {x y : ℤ} (ho : (x+y)%2 = 1) :
    T (n+1) x y ↔ T n x y ∨ (sheet n x y).west := by
  rw [sheet_odd n ho]
  exact t_horizontal n ho

/-- Agreement on the closed half-plane. -/
structure Fold (strict : Bool) (n : ℕ) : Prop where
  side : ∀ x y, x ≤ y → Q strict (n+2) (x-1) y = sheet n x y
  line : ∀ i, Q strict (n+2) i i = seam n i

theorem fold_zero (strict : Bool) : Fold strict 0 := by
  constructor
  · intro x y h
    rw [q_two]
    unfold sheet eastInput Gate
    split <;> apply Block.eq <;> simp [cols, rows, T] <;> omega
  · intro i
    rw [q_two]
    apply Block.eq <;> simp [seam, T] <;> omega

end Toothpick
