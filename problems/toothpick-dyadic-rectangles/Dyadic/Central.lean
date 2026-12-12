import Dyadic.Axes

/-! The two central arms in positive directions. Reflection gives the other two. -/

namespace Sieve

def east (p : ℤ) : Box := ⟨p-1,2*p-1,-1,1⟩
def north (p : ℤ) : Box := ⟨-1,1,p,2*p⟩

variable {k p : ℤ}

theorem east_face (h : Power k) (g : Power p) (hp : 2*p ≤ k) :
    Face (2*k) (east p) := by
  have ha := g.pos
  constructor
  · simp only [Box.Proper, east]
    omega
  · intro x y h₁ h₂ h₃ h₄
    simp only [east] at *
    have hv := h.rowV (x := x) (by omega) (by omega)
    rw [between g (by omega) (by omega)] at hv
    have hh : V (2*k) x y ↔ V (2*k) x 0 := by
      by_cases hz : y = 0
      · rw [hz]
      · rw [V_y, show -y-1 = 0 by omega]
    rw [hh, hv]
    omega
  · intro x y h₁ h₂ h₃ h₄
    simp only [east] at *
    by_cases hz : y = 0
    · subst y
      exact iff_of_false (no_horizontal_axis _ _) (by omega)
    · have hh := h.rowH (x := x) (by omega) (by omega)
      refine iff_of_true ?_ (by omega)
      by_cases hw : y = 1
      · rwa [hw]
      · rw [show y = -1 by omega, H_y]
        exact hh

theorem north_face (h : Power k) (g : Power p) (hp : 2*p ≤ k) :
    Face (2*k) (north p) := by
  have ha := g.pos
  constructor
  · simp only [Box.Proper, north]
    omega
  · intro x y h₁ h₂ h₃ h₄
    simp only [north] at *
    by_cases hz : x = 0
    · subst x
      exact iff_of_false (no_vertical_axis _ (by omega)) (by omega)
    · have hv := h.columnV (y := y) (by omega) (by omega) (by omega)
      refine iff_of_true ?_ (by omega)
      by_cases hw : x = 1
      · rwa [hw]
      · rw [show x = -1 by omega, V_x]
        exact hv
  · intro x y h₁ h₂ h₃ h₄
    simp only [north] at *
    have hh : H (2*k) x y ↔ H (2*k) 0 y := by
      by_cases hz : x = 0
      · rw [hz]
      · rw [H_x, show -x-1 = 0 by omega]
    rw [hh, h.columnH (by omega) (by omega) (by omega), between g h₃ h₄]

end Sieve
