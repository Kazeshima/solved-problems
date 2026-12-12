import Dyadic.Faces

namespace Sieve

namespace Box

def mirrorX (a : Box) : Box := ⟨-a.r,-a.l,a.b,a.t⟩
def mirrorY (a : Box) : Box := ⟨a.l,a.r,-a.t,-a.b⟩
def move (a : Box) (k : ℤ) : Box := ⟨a.l+k,a.r+k,a.b+k,a.t+k⟩
def turn (a : Box) (k : ℤ) : Box := ⟨k-1+a.b,k-1+a.t,k-a.r,k-a.l⟩

end Box

theorem V_x (n x y : ℤ) : V n (-x) y ↔ V n x y := by
  simp [V, show (-x+y)%2 = (x+y)%2 by omega]

theorem H_y (n x y : ℤ) : H n x (-y) ↔ H n x y := by
  simp [H, show (x + -y)%2 = (x+y)%2 by omega]

theorem V_y (n x y : ℤ) : V n x y ↔ V n x (-y-1) := by
  by_cases he : (x+y)%2 = 0
  · rw [V, V, if_pos he, if_neg (by omega), show -y-1+1 = -y by omega, symmY]
  · rw [V, V, if_neg he, if_pos (by omega), show -y-1 = -(y+1) by omega, symmY]

theorem H_x (n x y : ℤ) : H n x y ↔ H n (-x-1) y := by
  by_cases ho : (x+y)%2 = 1
  · rw [H, H, if_pos ho, if_neg (by omega), show -x-1+1 = -x by omega, symmX]
  · rw [H, H, if_neg ho, if_pos (by omega), show -x-1 = -(x+1) by omega, symmX]

theorem Face.mirrorX {n : ℤ} {a : Box} (f : Face n a) : Face n a.mirrorX := by
  have hp := f.proper
  unfold Box.Proper at hp
  constructor
  · simp only [Box.Proper, Box.mirrorX]
    omega
  · intro x y h₁ h₂ h₃ h₄
    simp only [Box.mirrorX] at *
    rw [← V_x, f.v (by omega) (by omega) h₃ h₄]
    omega
  · intro x y h₁ h₂ h₃ h₄
    simp only [Box.mirrorX] at *
    rw [H_x, f.h (by omega) (by omega) h₃ h₄]

theorem Face.mirrorY {n : ℤ} {a : Box} (f : Face n a) : Face n a.mirrorY := by
  have hp := f.proper
  unfold Box.Proper at hp
  constructor
  · simp only [Box.Proper, Box.mirrorY]
    omega
  · intro x y h₁ h₂ h₃ h₄
    simp only [Box.mirrorY] at *
    rw [V_y, f.v h₁ h₂ (by omega) (by omega)]
  · intro x y h₁ h₂ h₃ h₄
    simp only [Box.mirrorY] at *
    rw [← H_y, f.h h₁ h₂ (by omega) (by omega)]
    omega

end Sieve
