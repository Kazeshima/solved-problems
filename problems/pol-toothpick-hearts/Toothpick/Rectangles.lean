import Toothpick.Bijection
import Toothpick.Edges

/-! Conversion between center coordinates and ordinary lower-left corners. -/

namespace Toothpick

abbrev Room := ℤ × ℤ × Bool

def rectangles (n : ℕ) : Set Room := {p | Rectangle n p.1 p.2.1 p.2.2}

def center : Room → Site
  | (u,v,false) => if (u+v)%2 = 0 then (u+1,v+1,.left) else (u,v+1,.right)
  | (u,v,true) => if (u+v)%2 = 0 then (u+1,v,.up) else (u+1,v+1,.down)

def corner : Site → Room
  | (x,y,.left) => (x-1,y-1,false)
  | (x,y,.right) => (x,y-1,false)
  | (x,y,.up) => (x-1,y,true)
  | (x,y,.down) => (x-1,y-1,true)

theorem frame_parity {n : ℕ} {x y : ℤ} {d : Dir} (h : Frame n x y d) :
    (x+y)%2 = (match d with | .left | .right => 0 | .up | .down => 1) := by
  cases d <;> exact h.1

theorem corner_center (p : Room) : corner (center p) = p := by
  obtain ⟨u,v,b⟩ := p
  cases b <;> rw [center] <;> split <;> simp [corner]

theorem center_corner {n : ℕ} {p : Site} (h : p ∈ frames n) :
    center (corner p) = p := by
  obtain ⟨x,y,d⟩ := p
  change Frame n x y d at h
  have he := frame_parity h
  cases d <;> simp only [corner, center] at * <;> split <;> first | omega | simp

theorem rectangle_iff (n : ℕ) (p : Room) : p ∈ rectangles n ↔ center p ∈ frames n := by
  obtain ⟨u,v,b⟩ := p
  cases b <;> rw [center] <;> split
  · exact narrow_even n (u := u) (v := v) (by assumption)
  · exact narrow_odd n (u := u) (v := v) (by omega)
  · exact short_even n (u := u) (v := v) (by assumption)
  · exact short_odd n (u := u) (v := v) (by omega)

theorem frame_rectangle_count (n : ℕ) : (frames n).ncard = (rectangles n).ncard := by
  symm
  refine Set.ncard_congr (fun p _ => center p) (fun p h => (rectangle_iff n p).mp h) ?_ ?_
  · intro a b _ _ he
    exact (corner_center a).symm.trans ((congrArg corner he).trans (corner_center b))
  · intro b hb
    refine ⟨corner b, (rectangle_iff n _).mpr ?_, center_corner hb⟩
    rwa [center_corner hb]

end Toothpick
