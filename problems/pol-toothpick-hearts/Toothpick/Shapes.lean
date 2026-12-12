import Toothpick.Folding

/-!
A direction points from the middle of the long stick to the missing
center of a rectangular face, or from the tip to the lobes of a heart.
-/

namespace Toothpick

inductive Dir where
  | left | right | up | down
  deriving DecidableEq

namespace Dir

def swap : Dir → Dir
  | left => down
  | right => up
  | up => right
  | down => left

def opp : Dir → Dir
  | left => right
  | right => left
  | up => down
  | down => up

@[simp] theorem swap_swap (d : Dir) : d.swap.swap = d := by cases d <;> rfl
@[simp] theorem opp_opp (d : Dir) : d.opp.opp = d := by cases d <;> rfl

end Dir

/-- Two tip arcs and two vacant positions, ordered by direction. -/
def Tip (m : Block) : Dir → Prop
  | .left => m.se ∧ m.ne ∧ ¬m.sw ∧ ¬m.nw
  | .right => m.sw ∧ m.nw ∧ ¬m.se ∧ ¬m.ne
  | .up => m.sw ∧ m.se ∧ ¬m.nw ∧ ¬m.ne
  | .down => m.nw ∧ m.ne ∧ ¬m.sw ∧ ¬m.se

/-- Six remaining arcs in the rotated stencil of Johnston's countHearts. -/
def Lobes (q : Board) (u v : ℤ) : Dir → Prop
  | .left =>
      (q u (v-1)).nw ∧ (q u (v+1)).sw ∧ (q (u-1) v).se ∧ (q (u-1) v).ne ∧
      (q (u-1) (v-1)).ne ∧ (q (u-1) (v+1)).se
  | .right =>
      (q u (v-1)).ne ∧ (q u (v+1)).se ∧ (q (u+1) v).sw ∧ (q (u+1) v).nw ∧
      (q (u+1) (v-1)).nw ∧ (q (u+1) (v+1)).sw
  | .up =>
      (q (u-1) v).ne ∧ (q (u+1) v).nw ∧ (q u (v+1)).sw ∧ (q u (v+1)).se ∧
      (q (u-1) (v+1)).se ∧ (q (u+1) (v+1)).sw
  | .down =>
      (q (u-1) v).se ∧ (q (u+1) v).sw ∧ (q u (v-1)).nw ∧ (q u (v-1)).ne ∧
      (q (u-1) (v-1)).ne ∧ (q (u+1) (v-1)).nw

def Heart (q : Board) (u v : ℤ) (d : Dir) := Tip (q u v) d ∧ Lobes q u v d

theorem heart_swap (strict : Bool) (n : ℕ) (u v : ℤ) (d : Dir) :
    Heart (Q strict n) v u d.swap ↔ Heart (Q strict n) u v d := by
  cases d <;> simp only [Heart, Tip, Lobes, Dir.swap]
  all_goals
    rw [q_reflect strict n u v]
    simp only [q_reflect strict n u (v-1), q_reflect strict n u (v+1),
      q_reflect strict n (u-1) v, q_reflect strict n (u+1) v,
      q_reflect strict n (u-1) (v-1), q_reflect strict n (u+1) (v-1),
      q_reflect strict n (u-1) (v+1), q_reflect strict n (u+1) (v+1), Block.flip]

theorem seam_no_heart (strict : Bool) (n : ℕ) (i : ℤ) (d : Dir) :
    ¬Heart (Q strict (n+2)) i i d := by
  intro h
  have ht := h.1
  rw [q_line] at ht
  cases d <;> simp only [Tip, seam] at ht <;> tauto

/-- Center predicates. The third coordinate z gives the parallel line
one unit away, with a missing stick in the middle. -/
def Tall (n : ℕ) (x y z : ℤ) :=
  (x+y)%2 = 0 ∧ ¬T n z y ∧ T n x y ∧ T n z (y-1) ∧ T n z (y+1) ∧
    T n x (y-1) ∧ T n x (y+1)

def Wide (n : ℕ) (x y z : ℤ) :=
  (x+y)%2 = 1 ∧ ¬T n x z ∧ T n x y ∧ T n (x-1) z ∧ T n (x+1) z ∧
    T n (x-1) y ∧ T n (x+1) y

def Frame (n : ℕ) (x y : ℤ) : Dir → Prop
  | .left => Tall n x y (x-1)
  | .right => Tall n x y (x+1)
  | .up => Wide n x y (y+1)
  | .down => Wide n x y (y-1)

theorem frame_opp (n : ℕ) (x y : ℤ) (d : Dir) :
    Frame n (-x) (-y) d.opp ↔ Frame n x y d := by
  cases d <;> simp only [Frame, Dir.opp, Tall, Wide,
    show -x-1 = -(x+1) by omega, show -x+1 = -(x-1) by omega,
    show -y-1 = -(y+1) by omega, show -y+1 = -(y-1) by omega,
    show (-x + -y)%2 = (x+y)%2 by omega, t_neg] <;> tauto

end Toothpick
