import Dyadic.Rewind

/-! Lower bounds on the appearance times of the largest arm pieces. -/

namespace Sieve

variable {p n : ℤ}

theorem east_delay (f : Face n (east p)) : 4*p-1 ≤ n := by
  have hp := f.proper
  simp only [east, Box.Proper] at hp
  have hv := (f.v (x := 2*p-1) (y := -1) (by exact hp.1.le) le_rfl le_rfl hp.2).mpr (.inr rfl)
  unfold V at hv
  split at hv <;> have := bounds hv <;> omega

theorem north_delay (f : Face n (north p)) : 4*p ≤ n := by
  have hp := f.proper
  simp only [north, Box.Proper] at hp
  have hh := (f.h (x := -1) (y := 2*p) le_rfl hp.1 hp.2.le le_rfl).mpr (.inr rfl)
  unfold H at hh
  split at hh <;> have := bounds hh <;> omega

theorem west_delay (g : Power p) (f : Face n (westArm (2*p) p)) : 8*p-1 ≤ n := by
  have hp := g.pos
  by_contra ht
  have hv : V n 1 (2*p) := by
    refine (f.v ?_ ?_ ?_ ?_).mpr (.inl ?_) <;> simp only [westArm] <;> omega
  rw [V, if_neg (by omega)] at hv
  have hh := bounds hv
  have s := g.double.base.split (j := n-4*p) (by omega) (by omega)
  have he := s.high (x := 1) (y := 2*p+1) (by omega) (by omega)
  rw [show 2*(2*p)+(n-4*p) = n by omega] at he
  have := bounds (he.mp hv)
  omega

theorem south_delay (g : Power p) (f : Face n (southArm (2*p) p)) : 8*p-2 ≤ n := by
  have hp := g.pos
  by_contra ht
  have hh : H n (2*p-1) 1 := by
    refine (f.h ?_ ?_ ?_ ?_).mpr (.inl ?_) <;> simp only [southArm] <;> omega
  rw [H, if_neg (by omega), show 2*p-1+1 = 2*p by omega] at hh
  have hv := bounds hh
  have s := g.double.base.split (j := n-4*p) (by omega) (by omega)
  have he := s.low (x := 2*p) (y := 1) (by omega) (by omega) (by omega)
  rw [show 2*(2*p)+(n-4*p) = n by omega] at he
  have := bounds (he.mp hh)
  omega

theorem undo_X {a : Box} (f : Face n a.mirrorX) : Face n a := by
  have h := f.mirrorX
  simpa [Box.mirrorX] using h

theorem undo_Y {a : Box} (f : Face n a.mirrorY) : Face n a := by
  have h := f.mirrorY
  simpa [Box.mirrorY] using h

theorem undo_chart {k : ℤ} {d : Dir} {a : Box} (f : Face n (chart true k d a)) :
    Face n a ∧ (chart true k d a).w = a.w ∧ (chart true k d a).h = a.h := by
  constructor
  · cases d
    · exact f
    · exact undo_Y f
    · exact undo_X f
    · exact undo_X (undo_Y f)
  · cases d <;> simp [chart, Box.mirrorX, Box.mirrorY, Box.w, Box.h] <;> omega

end Sieve
