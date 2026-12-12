import Dyadic.Upper

/-!
The lower exterior copy is turned through a right angle and runs
one stage ahead. Its two closed boundaries come from different causes.
-/

namespace Sieve

open Toothpick

variable {k j x y : ℤ}

theorem Split.lower_x (s : Split k j) (b : Base k) (hj : 0 ≤ j)
    (hx : k-1 ≤ x) (hy : 0 < y) (hyl : y < k) (ho : (x+y)%2 = 1) :
    C (2*k+j) x y ↔ C (j+1) (k-y) (x-k+1) := by
  by_cases hw : x = k-1
  · subst x
    rw [s.on_core b hj (by omega) (by omega) (by omega) (by omega),
        b.side (by omega) hyl, show k-1-k+1 = 0 by omega]
    exact iff_of_false (by omega) (axisX _ (by omega))
  · exact s.low (by omega) hy hyl

theorem Split.lower_y (s : Split k j) (b : Base k) (hmax : j ≤ 2*k)
    (hx : k ≤ x) (hy : 0 ≤ y) (hyl : y ≤ k) (he : (x+y)%2 = 0) :
    C (2*k+j) x y ↔ C (j+1) (k-y) (x-k+1) := by
  by_cases hw : y = k
  · subst y
    rw [s.belt_iff hx, sub_self, axisY _ (by omega)]
    omega
  · by_cases hz : y = 0
    · have hk := b.pos
      subst y
      apply iff_of_false (axisX _ (by omega))
      intro h
      have := bounds_h (by omega) h
      omega
    · exact s.low hx (by omega) (by omega)

theorem Split.advance_low (s : Split k j) (b : Base k) (hj : 0 ≤ j) (hmax : j ≤ 2*k)
    (hx : k ≤ x) (hy : 0 < y) (hyl : y < k) :
    C (2*k+(j+1)) x y ↔ C (j+1+1) (k-y) (x-k+1) := by
  rw [show 2*k+(j+1) = 2*k+j+1 by omega]
  by_cases he : (x+y)%2 = 0
  · rw [vertical (by omega) he, horizontal (by omega) (by omega),
        s.low hx hy hyl,
        s.lower_x b hj (x := x-1) (by omega) hy hyl (by omega),
        s.low (x := x+1) (by omega) hy hyl,
        show x-1-k+1 = x-k+1-1 by omega, show x+1-k+1 = x-k+1+1 by omega,
        or_iff_right (by omega : ¬(x = 0 ∧ y = 0))]
  · rw [horizontal (by omega) (by omega), vertical (by omega) (by omega),
        s.low hx hy hyl,
        s.lower_y b hmax hx (y := y-1) (by omega) (by omega) (by omega),
        s.lower_y b hmax hx (y := y+1) (by omega) (by omega) (by omega),
        show k-(y-1) = k-y+1 by omega, show k-(y+1) = k-y-1 by omega,
        or_iff_right (by omega : ¬(k-y = 0 ∧ x-k+1 = 0)), one_flip]

end Sieve
