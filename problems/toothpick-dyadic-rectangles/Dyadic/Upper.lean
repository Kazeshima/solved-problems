import Dyadic.State

namespace Sieve

open Toothpick

variable {k j x y : ℤ}

theorem Split.on_core (s : Split k j) (b : Base k) (hj : 0 ≤ j)
    (hx : 0 ≤ x) (hxl : x < k) (hy : 0 ≤ y) (hyl : y ≤ k) :
    C (2*k+j) x y ↔ C (2*k) x y := by
  have hk := b.pos
  by_cases hz : y = 0
  · subst y
    by_cases hw : x = 0
    · subst x
      rw [origin, origin]
      omega
    · exact iff_of_false (axisX _ hw) (axisX _ hw)
  · by_cases hw : x = 0
    · subst x
      rw [axisY _ (by omega), axisY _ (by omega)]
      omega
    · exact s.old (by omega) hxl (by omega) hyl

theorem Split.advance_old (s : Split k j) (b : Base k) (hj : 0 ≤ j)
    (hx : 0 < x) (hxl : x < k) (hy : 0 < y) (hyl : y ≤ k) :
    C (2*k+(j+1)) x y ↔ C (2*k) x y := by
  rw [show 2*k+(j+1) = 2*k+j+1 by omega]
  by_cases he : (x+y)%2 = 0
  · by_cases edge : x = k-1
    · subst x
      have h := (b.side (y := y) (by omega) (by omega)).mpr he
      exact iff_of_true (persists (by omega) h) h
    · rw [vertical (by omega) he, s.old hx hxl hy hyl,
          s.on_core b hj (x := x-1) (by omega) (by omega) (by omega) hyl,
          s.on_core b hj (x := x+1) (by omega) (by omega) (by omega) hyl,
          ← vertical (by omega) he]
      exact b.old_still hx hxl hy
  · have ho : (x+y)%2 = 1 := by omega
    by_cases edge : y = k
    · subst y
      have h := (b.top (x := x) (by omega) hxl).mpr ho
      exact iff_of_true (persists (by omega) h) h
    · rw [horizontal (by omega) ho, s.old hx hxl hy hyl,
          s.on_core b hj (y := y-1) (by omega) hxl (by omega) (by omega),
          s.on_core b hj (y := y+1) (by omega) hxl (by omega) (by omega),
          ← horizontal (by omega) ho]
      exact b.old_still hx hxl hy

theorem Split.upper_x (s : Split k j) (b : Base k) (hj : j ≤ 2*k)
    (hx : 0 ≤ x) (hy : k < y) :
    C (2*k+j) x y ↔ C j (x-k) (y-k) := by
  by_cases hz : x = 0
  · have hk := b.pos
    subst x
    rw [axisY _ (by omega)]
    refine iff_of_false (by omega) ?_
    intro h
    have := bounds h
    omega
  · exact s.high (by omega) hy

theorem Split.upper_y (s : Split k j) (b : Base k) (hj : 0 ≤ j)
    (hx : 0 < x) (hy : k ≤ y) (he : (x+y)%2 = 0) :
    C (2*k+j) x y ↔ C j (x-k) (y-k) := by
  by_cases hw : y = k
  · subst y
    rw [sub_self]
    by_cases hl : k ≤ x
    · exact s.belt hl
    · rw [s.on_core b hj (by omega) (by omega) (by omega) (by omega)]
      refine iff_of_false ?_ (axisX _ (by omega))
      intro h
      have := bounds_v he h
      omega
  · exact s.high hx (by omega)

theorem Split.advance_high (s : Split k j) (b : Base k) (hj : 0 ≤ j) (hmax : j ≤ 2*k)
    (hx : 0 < x) (hy : k < y) :
    C (2*k+(j+1)) x y ↔ C (j+1) (x-k) (y-k) := by
  rw [show 2*k+(j+1) = 2*k+j+1 by omega]
  by_cases he : (x+y)%2 = 0
  · rw [vertical (by omega) he, vertical hj (by omega), s.high hx hy,
        s.upper_x b hmax (x := x-1) (by omega) hy,
        s.upper_x b hmax (x := x+1) (by omega) hy,
        show x-1-k = x-k-1 by omega, show x+1-k = x-k+1 by omega,
        or_iff_right (by omega : ¬(x = 0 ∧ y = 0)),
        or_iff_right (by omega : ¬(x-k = 0 ∧ y-k = 0))]
  · rw [horizontal (by omega) (by omega), horizontal hj (by omega), s.high hx hy,
        s.upper_y b hj (y := y-1) hx (by omega) (by omega),
        s.high hx (y := y+1) (by omega),
        show y-1-k = y-k-1 by omega, show y+1-k = y-k+1 by omega]

end Sieve
