import Dyadic.Internal

/-!
A central node uses the whole pattern at time 2k. A noncentral
node uses its positive quadrant away from the axes at time 4k.
Both split into four arms and four children, each a copy of the
positive quadrant at time 2k. The names of the four branches
label the children as well as the four arms.
-/

namespace Sieve

inductive Dir where
  | E | N | W | S
  deriving DecidableEq

def region (central : Bool) (k : ℤ) := if central then whole k else quarter (2*k)
def time (central : Bool) (k : ℤ) := if central then 2*k else 2*(2*k)

def chart (central : Bool) (k : ℤ) (d : Dir) (a : Box) : Box :=
  match central, d with
  | true, .E => a
  | true, .N => a.mirrorY
  | true, .W => a.mirrorX
  | true, .S => a.mirrorX.mirrorY
  | false, .E => a
  | false, .N => a.move k
  | false, .W => a.mirrorX.move k
  | false, .S => a.turn k

def child (c : Bool) (k : ℤ) (d : Dir) := chart c k d (quarter k)

def part (central : Bool) (k : ℤ) (d : Dir) (p : ℤ) : Box :=
  match central, d with
  | true, .E => east p
  | true, .N => north p
  | true, .W => (east p).mirrorX
  | true, .S => (north p).mirrorY
  | false, .E => (east p).move k
  | false, .N => (north p).move k
  | false, .W => westArm k p
  | false, .S => southArm k p

def strip (central : Bool) (k : ℤ) (d : Dir) : Box :=
  match central, d with
  | true, .E => ⟨0,k-1,-1,1⟩
  | true, .N => ⟨-1,1,1,k⟩
  | true, .W => ⟨1-k,0,-1,1⟩
  | true, .S => ⟨-1,1,-k,-1⟩
  | false, .E => ⟨k,2*k-1,k-1,k+1⟩
  | false, .N => ⟨k-1,k+1,k+1,2*k⟩
  | false, .W => ⟨1,k,k,k+1⟩
  | false, .S => ⟨k-1,k,1,k⟩

def distance (central : Bool) (k : ℤ) (d : Dir) (x y : ℤ) : ℤ :=
  match central, d with
  | true, .E => x+1
  | true, .N => y
  | true, .W => -x
  | true, .S => -y-1
  | false, .E => x-k+1
  | false, .N => y-k
  | false, .W => k-x
  | false, .S => k-y

def backX (central : Bool) (k : ℤ) (d : Dir) (x y : ℤ) : ℤ :=
  match central, d with
  | true, .E | true, .N | false, .E => x
  | true, .W | true, .S => -x-1
  | false, .N => x-k
  | false, .W => k-1-x
  | false, .S => k-1-y

def backY (central : Bool) (k : ℤ) (d : Dir) (x y : ℤ) : ℤ :=
  match central, d with
  | true, .E | true, .W | false, .E => y
  | true, .N | true, .S => -y-1
  | false, .N | false, .W => y-k
  | false, .S => x-k+1

variable {k p : ℤ} {a z : Box}

theorem chart_face (c : Bool) (d : Dir) (h : Power k) (f : Face (2*k) a) (ha : a.Fits (quarter k)) :
    Face (time c k) (chart c k d a) := by
  have hp := h.pos
  have hf := ha
  simp only [Box.Fits, quarter] at hf
  cases c <;> cases d
  · exact h.base.copyOld f ha
  · exact h.base.copyHigh f (by omega) (by omega)
  · exact h.base.copyHigh f.mirrorX (by simp only [Box.mirrorX]; omega) (by simp only [Box.mirrorX]; omega)
  · exact h.base.copyLow f ha
  · exact f
  · exact f.mirrorY
  · exact f.mirrorX
  · exact f.mirrorX.mirrorY

theorem part_face (c : Bool) (d : Dir) (h : Power k) (g : Power p) (hp : 2*p ≤ k) :
    Face (time c k) (part c k d p) := by
  cases c <;> cases d
  · exact east_move h g hp
  · exact north_move h g hp
  · exact west_face h g hp
  · exact south_face h g hp
  · exact east_face h g hp
  · exact north_face h g hp
  · exact (east_face h g hp).mirrorX
  · exact (north_face h g hp).mirrorY

theorem chart_has (c : Bool) (k : ℤ) (d : Dir) (a : Box) (x y : ℤ) :
    (chart c k d a).Has x y ↔ a.Has (backX c k d x y) (backY c k d x y) := by
  cases c <;> cases d <;>
    simp only [chart, Box.mirrorX, Box.mirrorY, Box.move, Box.turn, backX, backY, Box.Has] <;> omega

theorem chart_fits (c : Bool) (k : ℤ) (d : Dir) (h : a.Fits z) :
    (chart c k d a).Fits (chart c k d z) := by
  unfold Box.Fits at *
  cases c <;> cases d <;>
    simp only [chart, Box.mirrorX, Box.mirrorY, Box.move, Box.turn] <;> omega

end Sieve
