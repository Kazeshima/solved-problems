import Dyadic.Delays

/-! Transport under translations and turns at intermediate times. -/

namespace Sieve

variable {a : Box} {k m n j : ℤ}

def Copy (a : Box) (k n m : ℤ) := ∀ {x y}, a.l ≤ x → x ≤ a.r → a.b ≤ y → y ≤ a.t →
    (C n x y ↔ C m (x+k) (y+k))

theorem Copy.forward (c : Copy a k n m) (f : Face n a) : Face m (a.move k) := by
  have hp := f.proper
  unfold Box.Proper at hp
  constructor
  · simp only [Box.move, Box.Proper]
    omega
  · intro x y h₁ h₂ h₃ h₄
    simp only [Box.move] at *
    have hv : V n (x-k) (y-k) ↔ V m x y := by
      unfold V
      rw [show (x-k+(y-k))%2 = (x+y)%2 by omega]
      split
      · rw [c (by omega) (by omega) (by omega) (by omega), sub_add_cancel, sub_add_cancel]
      · rw [c (by omega) (by omega) (by omega) (by omega), sub_add_cancel, show y-k+1+k = y+1 by omega]
    rw [← hv, f.v (by omega) (by omega) (by omega) (by omega)]
    omega
  · intro x y h₁ h₂ h₃ h₄
    simp only [Box.move] at *
    have hh : H n (x-k) (y-k) ↔ H m x y := by
      unfold H
      rw [show (x-k+(y-k))%2 = (x+y)%2 by omega]
      split
      · rw [c (by omega) (by omega) (by omega) (by omega), sub_add_cancel, sub_add_cancel]
      · rw [c (by omega) (by omega) (by omega) (by omega), sub_add_cancel, show x-k+1+k = x+1 by omega]
    rw [← hh, f.h (by omega) (by omega) (by omega) (by omega)]
    omega

theorem Copy.iff (c : Copy a k n m) : Face m (a.move k) ↔ Face n a := by
  refine ⟨?_, c.forward⟩
  have d : Copy (a.move k) (-k) m n := by
    intro x y h₁ h₂ h₃ h₄
    simp only [Box.move] at *
    rw [c (by omega) (by omega) (by omega) (by omega),
      show x + -k+k = x by omega, show y + -k+k = y by omega]
  intro f
  simpa [Box.move] using d.forward f

theorem Split.upper_iff (s : Split k j) (hl : -k < a.l) (hb : 0 < a.b) :
    Face (2*k+j) (a.move k) ↔ Face j a := by
  apply Copy.iff
  intro x y h₁ _ h₃ _
  rw [s.high (by omega) (by omega), add_sub_cancel_right, add_sub_cancel_right]

end Sieve
