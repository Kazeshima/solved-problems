import Dyadic.Bars

/-! The two narrow arms and two wider arms at an internal node. -/

namespace Sieve

def westArm (k p : ℤ) : Box := ⟨k+1-2*p,k+1-p,k,k+1⟩
def southArm (k p : ℤ) : Box := ⟨k-1,k,k+1-2*p,k+1-p⟩

variable {k p : ℤ}

theorem east_move (h : Power k) (g : Power p) (hp : 2*p ≤ k) :
    Face (2*(2*k)) ((east p).move k) := by
  have ha := g.pos
  constructor
  · simp only [Box.Proper, east, Box.move]
    omega
  · intro x y h₁ h₂ h₃ h₄
    simp only [east, Box.move] at *
    have hv : V (2*(2*k)) x y ↔ Power (x-k+1) := by
      by_cases hw : y = k
      · subst y
        exact h.cutRight (by omega) (by omega)
      · rw [show y = k-1 by omega]
        exact h.cutLowerRight (by omega) (by omega) (by omega)
    rw [hv, between g (by omega) (by omega)]
    omega
  · intro x y h₁ h₂ h₃ h₄
    simp only [east, Box.move] at *
    rw [h.across (by omega) (by omega) (by omega) (by omega) (by omega)]
    omega

theorem north_move (h : Power k) (g : Power p) (hp : 2*p ≤ k) :
    Face (2*(2*k)) ((north p).move k) := by
  have ha := g.pos
  apply h.base.copyHigh (north_face h g hp)
  · simp only [north]
    omega
  · exact ha

theorem west_face (h : Power k) (g : Power p) (hp : 2*p ≤ k) :
    Face (2*(2*k)) (westArm k p) := by
  have ha := g.pos
  constructor
  · simp only [Box.Proper, westArm]
    omega
  · intro x y h₁ h₂ h₃ h₄
    simp only [westArm] at *
    rw [show y = k by omega, h.cutLeft (by omega) (by omega), between g (by omega) (by omega)]
    omega
  · intro x y h₁ h₂ h₃ h₄
    simp only [westArm] at *
    exact iff_of_true (h.acrossLeft (by omega) (by omega) h₃ h₄) (by omega)

theorem south_face (h : Power k) (g : Power p) (hp : 2*p ≤ k) :
    Face (2*(2*k)) (southArm k p) := by
  have ha := g.pos
  constructor
  · simp only [Box.Proper, southArm]
    omega
  · intro x y h₁ h₂ h₃ h₄
    simp only [southArm] at *
    exact iff_of_true (h.alongDown h₁ h₂ (by omega) (by omega)) (by omega)
  · intro x y h₁ h₂ h₃ h₄
    simp only [southArm] at *
    rw [show x = k-1 by omega, h.cutDown (by omega) (by omega) (by omega),
        between g (by omega) (by omega)]
    omega

end Sieve
