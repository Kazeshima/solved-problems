import Dyadic.Endpoints
import Dyadic.Mirror

/-! Transport of the unit-edge predicates on the three subregions. -/

namespace Sieve

variable {k x y : ℤ}

theorem Base.oldV (b : Base k) (hx : 0 < x) (hxl : x < k) (hy : 0 < y) (hyl : y < k) :
    V (2*(2*k)) x y ↔ V (2*k) x y := by
  unfold V
  split <;> exact b.old hx hxl (by omega) (by omega)

theorem Base.oldH (b : Base k) (hx : 0 < x) (hxl : x+1 < k) (hy : 0 < y) (hyl : y ≤ k) :
    H (2*(2*k)) x y ↔ H (2*k) x y := by
  unfold H
  split <;> exact b.old (by omega) (by omega) hy hyl

theorem Base.highV (b : Base k) (hx : 0 < x) (hy : k < y) :
    V (2*(2*k)) x y ↔ V (2*k) (x-k) (y-k) := by
  unfold V
  rw [show (x-k+(y-k))%2 = (x+y)%2 by omega, show y-k+1 = y+1-k by omega]
  split <;> exact b.high hx (by omega)

theorem Base.highH (b : Base k) (hx : 0 < x) (hy : k < y) :
    H (2*(2*k)) x y ↔ H (2*k) (x-k) (y-k) := by
  unfold H
  rw [show (x-k+(y-k))%2 = (x+y)%2 by omega, show x-k+1 = x+1-k by omega]
  split <;> exact b.high (by omega) hy

theorem Base.lowV (b : Base k) (hx : k ≤ x) (hy : 0 < y) (hyl : y+1 < k) :
    V (2*(2*k)) x y ↔ H (2*k) (k-y-1) (x-k+1) := by
  by_cases he : (x+y)%2 = 0
  · rw [V, if_pos he, H, if_neg (by omega), show k-y-1+1 = k-y by omega]
    exact b.low hx hy (by omega)
  · rw [V, if_neg he, H, if_pos (by omega), show k-y-1 = k-(y+1) by omega]
    exact b.low hx (by omega) hyl

theorem Base.lowH (b : Base k) (hx : k ≤ x) (hy : 0 < y) (hyl : y < k) :
    H (2*(2*k)) x y ↔ V (2*k) (k-y) (x-k+1) := by
  by_cases ho : (x+y)%2 = 1
  · rw [H, if_pos ho, V, if_pos (by omega)]
    exact b.low hx hy hyl
  · rw [H, if_neg ho, V, if_neg (by omega), show x-k+1+1 = x+1-k+1 by omega]
    exact b.low (by omega) hy hyl

def quarter (k : ℤ) : Box := ⟨1,k-1,1,k⟩
def whole (k : ℤ) : Box := ⟨1-k,k-1,-k,k⟩

variable {a : Box}

theorem Base.copyOld (b : Base k) (f : Face (2*k) a) (ha : a.Fits (quarter k)) :
    Face (2*(2*k)) a := by
  simp only [Box.Fits, quarter] at ha
  refine ⟨f.proper, ?_, ?_⟩
  · intro x y h₁ h₂ h₃ h₄
    rw [b.oldV (by omega) (by omega) (by omega) (by omega), f.v h₁ h₂ h₃ h₄]
  · intro x y h₁ h₂ h₃ h₄
    rw [b.oldH (by omega) (by omega) (by omega) (by omega), f.h h₁ h₂ h₃ h₄]

theorem Base.copyHigh (b : Base k) (f : Face (2*k) a) (hl : -k < a.l) (hb : 0 < a.b) :
    Face (2*(2*k)) (a.move k) := by
  have hp := f.proper
  unfold Box.Proper at hp
  constructor
  · simp only [Box.Proper, Box.move]
    omega
  · intro x y h₁ h₂ h₃ h₄
    simp only [Box.move] at *
    rw [b.highV (by omega) (by omega), f.v (by omega) (by omega) (by omega) (by omega)]
    omega
  · intro x y h₁ h₂ h₃ h₄
    simp only [Box.move] at *
    rw [b.highH (by omega) (by omega), f.h (by omega) (by omega) (by omega) (by omega)]
    omega

theorem Base.copyLow (b : Base k) (f : Face (2*k) a) (ha : a.Fits (quarter k)) :
    Face (2*(2*k)) (a.turn k) := by
  have hp := f.proper
  unfold Box.Proper at hp
  simp only [Box.Fits, quarter] at ha
  constructor
  · simp only [Box.Proper, Box.turn]
    omega
  · intro x y h₁ h₂ h₃ h₄
    simp only [Box.turn] at *
    rw [b.lowV (by omega) (by omega) (by omega), f.h (by omega) (by omega) (by omega) (by omega)]
    omega
  · intro x y h₁ h₂ h₃ h₄
    simp only [Box.turn] at *
    rw [b.lowH (by omega) (by omega) (by omega), f.v (by omega) (by omega) (by omega) (by omega)]
    omega

end Sieve
