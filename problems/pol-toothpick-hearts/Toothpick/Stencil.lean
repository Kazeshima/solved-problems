import Toothpick.Cells

/-! The cell stencil and block description agree in every orientation. -/

namespace Toothpick

theorem arc_sw (q : Board) (u v : ℤ) :
    arc q (2*u) (2*v) ↔ (q u v).sw := by
  simp only [arc, show (2*u)/2 = u by omega, show (2*v)/2 = v by omega,
    if_pos (show (2*u)%2 = 0 by omega), if_pos (show (2*v)%2 = 0 by omega)]

theorem arc_se (q : Board) (u v : ℤ) :
    arc q (2*u+1) (2*v) ↔ (q u v).se := by
  simp only [arc, show (2*u+1)/2 = u by omega, show (2*v)/2 = v by omega,
    if_neg (show (2*u+1)%2 ≠ 0 by omega), if_pos (show (2*v)%2 = 0 by omega)]

theorem arc_nw (q : Board) (u v : ℤ) :
    arc q (2*u) (2*v+1) ↔ (q u v).nw := by
  simp only [arc, show (2*u)/2 = u by omega, show (2*v+1)/2 = v by omega,
    if_pos (show (2*u)%2 = 0 by omega), if_neg (show (2*v+1)%2 ≠ 0 by omega)]

theorem arc_ne (q : Board) (u v : ℤ) :
    arc q (2*u+1) (2*v+1) ↔ (q u v).ne := by
  simp only [arc, show (2*u+1)/2 = u by omega, show (2*v+1)/2 = v by omega,
    if_neg (show (2*u+1)%2 ≠ 0 by omega), if_neg (show (2*v+1)%2 ≠ 0 by omega)]

theorem read_up (q : Board) (u v : ℤ) :
    rotated q (2*u) (2*v) .up ↔ Heart q u v .up := by
  simp only [rotated, stencil, show 2*u+0 = 2*u by omega,
    show 2*u+(-1) = 2*(u-1)+1 by omega,
    show 2*u+2 = 2*(u+1) by omega,
    show 2*v+0 = 2*v by omega,
    show 2*v+2 = 2*(v+1) by omega,
    arc_sw, arc_se, arc_nw, arc_ne, Heart, Tip, Lobes]
  tauto

theorem read_left (q : Board) (u v : ℤ) :
    rotated q (2*u+1) (2*v) .left ↔ Heart q u v .left := by
  simp only [rotated, stencil, show 2*u+1-0 = 2*u+1 by omega,
    show 2*u+1-1 = 2*u by omega,
    show 2*u+1-2 = 2*(u-1)+1 by omega,
    show 2*v+0 = 2*v by omega,
    show 2*v+(-1) = 2*(v-1)+1 by omega,
    show 2*v+2 = 2*(v+1) by omega,
    arc_sw, arc_se, arc_nw, arc_ne, Heart, Tip, Lobes]
  tauto

theorem read_down (q : Board) (u v : ℤ) :
    rotated q (2*u+1) (2*v+1) .down ↔ Heart q u v .down := by
  simp only [rotated, stencil, show 2*u+1-0 = 2*u+1 by omega,
    show 2*u+1-1 = 2*u by omega,
    show 2*u+1-(-1) = 2*(u+1) by omega,
    show 2*u+1-2 = 2*(u-1)+1 by omega,
    show 2*v+1-0 = 2*v+1 by omega,
    show 2*v+1-1 = 2*v by omega,
    show 2*v+1-2 = 2*(v-1)+1 by omega,
    arc_sw, arc_se, arc_nw, arc_ne, Heart, Tip, Lobes]
  tauto

theorem read_right (q : Board) (u v : ℤ) :
    rotated q (2*u) (2*v+1) .right ↔ Heart q u v .right := by
  simp only [rotated, stencil, show 2*u+0 = 2*u by omega,
    show 2*u+2 = 2*(u+1) by omega,
    show 2*v+1-0 = 2*v+1 by omega,
    show 2*v+1-1 = 2*v by omega,
    show 2*v+1-(-1) = 2*(v+1) by omega,
    show 2*v+1-2 = 2*(v-1)+1 by omega,
    arc_sw, arc_se, arc_nw, arc_ne, Heart, Tip, Lobes]
  tauto

end Toothpick
