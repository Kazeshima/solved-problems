import Dyadic.Relocate

/-! The neighborhood of a growing corner at scale z is independent of
the ambient dyadic scale k, on the four arm strips, until local time 2z. -/

namespace Sieve

variable {z k p j x y : ℤ}

theorem corner_match (g : Power z) (h : Power k) (hle : z ≤ k)
    (hj : 0 ≤ j) (hmax : j ≤ 2*z) (hx : 0 < x) (hy : 0 < y)
    (hu : z-1 ≤ x ∨ z ≤ y) :
    C (2*z+j) x y ↔ C (2*k+j) (x+(k-z)) (y+(k-z)) := by
  have a := g.base.split hj (by omega : j ≤ 2*z+1)
  have b := h.base.split hj (by omega : j ≤ 2*k+1)
  by_cases ha : z < y
  · rw [a.high hx ha, b.high (by omega) (by omega),
      show x+(k-z)-k = x-z by omega, show y+(k-z)-k = y-z by omega]
  by_cases hb : z ≤ x
  · by_cases eq : y = z
    · subst y
      rw [show z+(k-z) = k by omega, a.belt hb, b.belt (by omega), show x+(k-z)-k = x-z by omega]
    · rw [a.low hb hy (by omega), b.low (by omega) (by omega) (by omega),
        show k-(y+(k-z)) = z-y by omega, show x+(k-z)-k+1 = x-z+1 by omega]
  rw [a.old hx (by omega) hy (by omega), b.old (by omega) (by omega) (by omega) (by omega)]
  by_cases hc : y = z
  · subst y
    rw [show z+(k-z) = k by omega, g.base.top (by omega) (by omega),
      h.base.top (by omega) (by omega)]
    omega
  · rw [show x+(k-z) = k-1 by omega, show x = z-1 by omega,
      g.base.side (by omega) (by omega), h.base.side (by omega) (by omega)]
    omega

theorem corner_iff (d : Dir) (g : Power z) (h : Power k)
    (hp : 0 < p) (hz : 2*p ≤ z) (hle : z ≤ k) (hj : 0 ≤ j) (hmax : j ≤ 2*z) :
    Face (2*k+j) (part false k d p) ↔ Face (2*z+j) (part false z d p) := by
  have ht : part false k d p = (part false z d p).move (k-z) := by
    cases d <;> simp only [part, Box.move, westArm, southArm, east, north, Box.mk.injEq] <;> omega
  rw [ht]
  apply Copy.iff
  intro x y h₁ h₂ h₃ h₄
  apply corner_match g h hle hj hmax <;> cases d <;>
    simp only [part, Box.move, westArm, southArm, east, north] at * <;> omega

end Sieve
