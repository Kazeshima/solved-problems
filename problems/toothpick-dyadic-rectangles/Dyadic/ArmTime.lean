import Dyadic.Debut

namespace Sieve

variable {p k : ℤ}

theorem first_east (g : Power p) : Debut (4*p-1) (east p) :=
  ⟨early_east g,fun f => by have := east_delay f; omega⟩

theorem first_north (g : Power p) : Debut (4*p) (north p) :=
  ⟨early_north g,fun f => by have := north_delay f; omega⟩

theorem first_west (g : Power p) : Debut (8*p-1) (westArm (2*p) p) :=
  ⟨early_west g,fun f => by have := west_delay g f; omega⟩

theorem first_south (g : Power p) : Debut (8*p-2) (southArm (2*p) p) :=
  ⟨early_south g,fun f => by have := south_delay g f; omega⟩

theorem first_moved_east (g : Power p) : Debut (8*p-1) ((east p).move (2*p)) := by
  have hp := g.pos
  have f := east_move g.double g le_rfl
  rw [show 2*(2*(2*p)) = 8*p by omega] at f
  constructor
  · apply f.rewind (by omega)
    · intro x y _ _ _ hv
      exact V_earlier hv (by omega)
    · intro x y _ _ ht hh
      simp only [Box.move, east] at ht
      exact H_earlier hh (by omega)
  · intro h
    have hv : V (8*p-1-1) (4*p-1) (2*p) := by
      refine (h.v ?_ ?_ ?_ ?_).mpr (.inr ?_) <;> simp only [Box.move, east] <;> omega
    unfold V at hv
    split at hv <;> have := bounds hv <;> omega

/-- Delay of a face at an internal cross measured from time 2k. -/
def offset (p : ℤ) : Dir → ℤ
  | .N => 4*p
  | .E | .W => 4*p-1
  | .S => 4*p-2

theorem first_outer (g : Power p) (d : Dir) :
    Debut (2*(2*p)+offset p d) (part false (2*p) d p) := by
  have hp := g.pos
  cases d <;> simp only [part, offset]
  · rw [show 2*(2*p)+(4*p-1) = 8*p-1 by omega]
    exact first_moved_east g
  · exact (first_north g).move g.double (by omega) (by simp only [north]; omega) hp
  · rw [show 2*(2*p)+(4*p-1) = 8*p-1 by omega]
    exact first_west g
  · rw [show 2*(2*p)+(4*p-2) = 8*p-2 by omega]
    exact first_south g

theorem first_inner (h : Power k) (g : Power p) (hp : 2*p ≤ k) (d : Dir) :
    Debut (2*k+offset p d) (part false k d p) := by
  have ha := g.pos
  have hh : 2 ≤ offset p d ∧ offset p d ≤ 2*(2*p) := by cases d <;> simp [offset] <;> omega
  apply (first_outer g d).of_match
  · exact corner_iff d g.double h ha le_rfl hp (by omega) (by omega)
  · rw [show 2*k+offset p d-1 = 2*k+(offset p d-1) by omega,
      show 2*(2*p)+offset p d-1 = 2*(2*p)+(offset p d-1) by omega]
    exact corner_iff d g.double h ha le_rfl hp (by omega) (by omega)

def armTime (central : Bool) (k p : ℤ) (d : Dir) : ℤ :=
  if central then
    match d with
    | .E | .W => 4*p-1
    | .N | .S => 4*p
  else 2*k + offset p d

theorem first_part (c : Bool) (d : Dir) (h : Power k) (g : Power p) (hp : 2*p ≤ k) :
    Debut (armTime c k p d) (part c k d p) := by
  cases c
  · exact first_inner h g hp d
  · cases d
    · exact first_east g
    · exact first_north g
    · exact (first_east g).mirrorX
    · exact (first_north g).mirrorY

end Sieve
