import Toothpick.Ordinary

/-!
Each block (u,v) indexes four quarter-circles around (2u+1, 2v+1).
The four component propositions indicate presence in the unit squares
southwest, southeast, northwest and northeast of this vertex.
-/

namespace Toothpick

structure Block where
  sw : Prop
  se : Prop
  nw : Prop
  ne : Prop

namespace Block

def cols (a b : Prop) : Block := ⟨a,b,a,b⟩
def rows (c d : Prop) : Block := ⟨c,c,d,d⟩
def flip (m : Block) : Block := ⟨m.sw,m.nw,m.se,m.ne⟩

def west (m : Block) := One m.sw m.nw
def east (m : Block) := One m.se m.ne
def south (m : Block) := One m.sw m.se
def north (m : Block) := One m.nw m.ne

theorem eq {a b : Block} (h₁ : a.sw ↔ b.sw) (h₂ : a.se ↔ b.se)
    (h₃ : a.nw ↔ b.nw) (h₄ : a.ne ↔ b.ne) : a = b := by
  cases a
  cases b
  simp_all

end Block

open Block

/-- In strict mode demand a free output pair as well as a unique incoming arc.
The second mode checks only the incoming pair, as in Johnston's implementation. -/
def fires (strict : Bool) (incoming a b : Prop) : Prop :=
  incoming ∧ (strict = true → ¬a ∧ ¬b)

def advance (strict : Bool) (m l r d u : Block) : Block :=
  let w := fires strict l.east m.sw m.nw
  let e := fires strict r.west m.se m.ne
  let s := fires strict d.north m.sw m.se
  let n := fires strict u.south m.nw m.ne
  ⟨m.sw ∨ w ∨ s, m.se ∨ e ∨ s, m.nw ∨ w ∨ n, m.ne ∨ e ∨ n⟩

theorem flip_advance (strict : Bool) (m l r d u : Block) :
    advance strict m.flip d.flip u.flip l.flip r.flip = (advance strict m l r d u).flip := by
  apply Block.eq <;> simp only [advance, east, west, north, south, Block.flip] <;> tauto

abbrev Board := ℤ → ℤ → Block

def Q (strict : Bool) : ℕ → Board
  | 0 => fun _ _ => ⟨False, False, False, False⟩
  | 1 => fun x y => ⟨x = 0 ∧ y = 0, False, False, False⟩
  | n+2 => fun x y =>
    advance strict (Q strict (n+1) x y)
      (Q strict (n+1) (x-1) y) (Q strict (n+1) (x+1) y)
      (Q strict (n+1) x (y-1)) (Q strict (n+1) x (y+1))

theorem q_reflect (strict : Bool) (n : ℕ) (u v : ℤ) :
    Q strict n v u = (Q strict n u v).flip := by
  cases n with
  | zero => rfl
  | succ k =>
    induction k generalizing u v with
    | zero =>
      apply Block.eq <;> simp [Q, Block.flip, and_comm]
    | succ k ih =>
      rw [Q]
      dsimp only
      rw [ih u v, ih u (v-1), ih u (v+1), ih (u-1) v, ih (u+1) v, flip_advance]

theorem q_two (strict : Bool) (u v : ℤ) :
    Q strict 2 u v =
    ⟨u = 0 ∧ v = 0, u = -1 ∧ v = 0, u = 0 ∧ v = -1,
      (u = -1 ∧ v = 0) ∨ (u = 0 ∧ v = -1)⟩ := by
  apply Block.eq <;> simp [Q, advance, fires, east, west, north, south, One] <;> omega

end Toothpick
