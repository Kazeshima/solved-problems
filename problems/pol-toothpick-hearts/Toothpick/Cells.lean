import Toothpick.Bijection

/-!
Independent cell-coordinate description of the heart pattern.
Every unit cell admits at most the arc centered at its even-even corner.
-/

namespace Toothpick

abbrev Cell := ℤ × ℤ

def arc (q : Board) (x y : ℤ) :=
  let m := q (x/2) (y/2)
  if x%2 = 0 then (if y%2 = 0 then m.sw else m.nw)
  else (if y%2 = 0 then m.se else m.ne)

def anchor : Site → Cell
  | (u,v,.up) => (2*u,2*v)
  | (u,v,.left) => (2*u+1,2*v)
  | (u,v,.right) => (2*u,2*v+1)
  | (u,v,.down) => (2*u+1,2*v+1)

def facing (x y : ℤ) : Dir :=
  if x%2 = 0 then (if y%2 = 0 then .up else .right)
  else (if y%2 = 0 then .left else .down)

def site (p : Cell) : Site := (p.1/2,p.2/2,facing p.1 p.2)

theorem site_anchor (p : Site) : site (anchor p) = p := by
  obtain ⟨u,v,d⟩ := p
  cases d <;> simp only [anchor, site, facing, Prod.mk.injEq] <;> split_ifs <;>
    first | omega | exact ⟨by omega, by omega, rfl⟩

theorem anchor_site (p : Cell) : anchor (site p) = p := by
  obtain ⟨x,y⟩ := p
  simp only [site, facing]
  split_ifs <;> simp only [anchor, Prod.mk.injEq] <;> omega

/-- Test the eight required arcs and the two empty positions. -/
def stencil (a : ℤ → ℤ → Prop) : Prop :=
  a 0 0 ∧ a 1 0 ∧ ¬a 0 1 ∧ ¬a 1 1 ∧ a (-1) 1 ∧ a 2 1 ∧
  a (-1) 2 ∧ a 0 2 ∧ a 1 2 ∧ a 2 2

def rotated (q : Board) (x y : ℤ) : Dir → Prop
  | .up => stencil (fun i j => arc q (x+i) (y+j))
  | .left => stencil (fun i j => arc q (x-j) (y+i))
  | .down => stencil (fun i j => arc q (x-i) (y-j))
  | .right => stencil (fun i j => arc q (x+j) (y-i))

def cellHearts (q : Board) : Set Cell := {p | rotated q p.1 p.2 (facing p.1 p.2)}

end Toothpick
