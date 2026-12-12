import Toothpick.Sheet

/-! Block updates on the two parity classes and on the seam. -/

namespace Toothpick

open Block

theorem advance_cols (strict : Bool) (a b : Prop) (l r d u : Block)
    (hd : ¬d.north) (hu : ¬u.south) :
    advance strict (cols a b) l r d u = cols (a ∨ l.east) (b ∨ r.west) := by
  apply Block.eq <;> simp [cols, advance, fires, hd, hu] <;> tauto

theorem advance_rows (strict : Bool) (a b : Prop) (l r d u : Block)
    (hl : ¬l.east) (hr : ¬r.west) :
    advance strict (rows a b) l r d u = rows (a ∨ d.north) (b ∨ u.south) := by
  apply Block.eq <;> simp [rows, advance, fires, hl, hr] <;> tauto

theorem advance_inner_even (strict : Bool) (n : ℕ) {x y : ℤ} (h : x < y)
    (he : (x+y)%2 = 0) :
    advance strict (sheet n x y) (sheet n (x-1) y) (sheet n (x+1) y)
      (sheet n x (y-1)) (sheet n x (y+1)) = sheet (n+1) x y := by
  rw [sheet_even _ he, sheet_even _ he, off_east _ h, off_east _ h,
      advance_cols _ _ _ _ _ _ _ (no_north _ (by omega)) (no_south _ (by omega)),
      reached_east n (x := x-1) (y := y) (by omega),
      reached_west n (x := x+1) (y := y) (by omega)]

theorem advance_inner_odd (strict : Bool) (n : ℕ) {x y : ℤ} (ho : (x+y)%2 = 1) :
    advance strict (sheet n x y) (sheet n (x-1) y) (sheet n (x+1) y)
      (sheet n x (y-1)) (sheet n x (y+1)) = sheet (n+1) x y := by
  rw [sheet_odd _ ho, sheet_odd _ ho,
      advance_rows _ _ _ _ _ _ _ (no_east _ (by omega)) (no_west _ (by omega)),
      reached_north n (x := x) (y := y-1) (by omega),
      reached_south n (x := x) (y := y+1) (by omega)]

theorem advance_wall (strict : Bool) (n : ℕ) (i : ℤ) :
    advance strict (sheet n i i) (sheet n (i-1) i) (seam n i)
      (seam n (i-1)) (sheet n i (i+1)) = sheet (n+1) i i := by
  have he : (i+i)%2 = 0 := by omega
  have hd : ¬(seam n (i-1)).north := by simp [north, seam]
  rw [sheet_even _ he, sheet_even _ he, diag_east, diag_east,
      advance_cols _ _ _ _ _ _ _ hd (no_south _ (by omega)),
      reached_east n (x := i-1) (y := i) (by omega), gate_step]
  rfl

theorem advance_seam (strict : Bool) (n : ℕ) (i : ℤ) :
    advance strict (seam n i) (sheet n i i) (sheet n (i+1) (i+1)).flip
      (sheet n i i).flip (sheet n (i+1) (i+1)) = seam (n+1) i := by
  have hl := no_east n (x := i) (y := i) (by omega)
  have hd : ¬(sheet n i i).flip.north := hl
  have hr : (sheet n (i+1) (i+1)).flip.west = (sheet n (i+1) (i+1)).south := rfl
  have ht := reached_south n (x := i+1) (y := i+1) (by omega)
  apply Block.eq <;> simp [seam, advance, fires, hr, hl, hd, ht] <;> tauto

end Toothpick
