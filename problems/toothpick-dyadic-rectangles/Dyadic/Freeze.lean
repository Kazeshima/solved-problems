import Dyadic.Junction

/-! Only the four new corners can grow on the next step. -/

namespace Sieve

variable {k x y : ℤ}

theorem Base.two_steps (b : Base k) (hx : 0 < x) (hxl : x < k) (hy : 0 < y) :
    C (2*k+1+1) x y ↔ C (2*k+1) x y := by
  have s := b.split (j := 2) (by omega) (by omega)
  rw [b.old_still hx hxl hy, show 2*k+1+1 = 2*k+2 by omega]
  by_cases h : y ≤ k
  · exact s.old hx hxl hy h
  · rw [s.high hx (by omega)]
    apply iff_of_false <;> intro ha <;> have := bounds ha <;> omega

theorem Base.upper_still (b : Base k) (hx : 0 < x) (hy : k < y) :
    C (2*k+1) (x-k) (y-k) ↔ C (2*k) (x-k) (y-k) ∨ x = 2*k ∧ y = 2*k := by
  have hk := b.pos
  by_cases h : k < x
  · rw [b.still (by omega) (by omega), show x-k = k ↔ x = 2*k by omega,
        show y-k = k ↔ y = 2*k by omega]
  · rw [or_iff_left (by omega)]
    by_cases hw : x = k
    · subst x
      rw [sub_self, axisY _ (by omega), axisY _ (by omega)]
      omega
    · rw [← symmX, b.old_still (by omega) (by omega) (by omega), symmX]

theorem Base.double_still (b : Base k) (hx : 0 < x) (hy : 0 < y) :
    C (2*(2*k)+1) x y ↔ C (2*(2*k)) x y ∨ x = 2*k ∧ y = 2*k := by
  have hk := b.pos
  have s := b.split (j := 2*k) (by omega) (by omega)
  have t := b.split (j := 2*k+1) (by omega) (by omega)
  rw [show 2*(2*k)+1 = 2*k+(2*k+1) by omega, show 2*(2*k) = 2*k+2*k by omega]
  by_cases hu : k < y
  · rw [s.high hx hu, t.high hx hu]
    exact b.upper_still hx hu
  · rw [or_iff_left (by omega : ¬(x = 2*k ∧ y = 2*k))]
    by_cases hl : x < k
    · rw [s.old hx hl hy (by omega), t.old hx hl hy (by omega)]
    · by_cases hw : y = k
      · subst y
        rw [s.belt_iff (by omega), t.belt_iff (by omega)]
        omega
      · rw [s.low (by omega) hy (by omega), t.low (by omega) hy (by omega)]
        exact b.two_steps (by omega) (by omega) (by omega)

end Sieve
