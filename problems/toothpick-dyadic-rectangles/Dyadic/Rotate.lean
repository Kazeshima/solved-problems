import Dyadic.Relocate

namespace Sieve

variable {k j x y : ℤ}

theorem Split.lowV (b : Split k j) (hx : k ≤ x) (hy : 0 < y) (hyl : y+1 < k) :
    V (2*k+j) x y ↔ H (j+1) (k-y-1) (x-k+1) := by
  by_cases he : (x+y)%2 = 0
  · rw [V, if_pos he, H, if_neg (by omega), show k-y-1+1 = k-y by omega]
    exact b.low hx hy (by omega)
  · rw [V, if_neg he, H, if_pos (by omega), show k-y-1 = k-(y+1) by omega]
    exact b.low hx (by omega) hyl

theorem Split.lowH (b : Split k j) (hx : k ≤ x) (hy : 0 < y) (hyl : y < k) :
    H (2*k+j) x y ↔ V (j+1) (k-y) (x-k+1) := by
  by_cases ho : (x+y)%2 = 1
  · rw [H, if_pos ho, V, if_pos (by omega)]
    exact b.low hx hy hyl
  · rw [H, if_neg ho, V, if_neg (by omega), show x-k+1+1 = x+1-k+1 by omega]
    exact b.low (by omega) hy hyl

theorem Split.turn_iff {a : Box} (b : Split k j) (ha : a.Fits (quarter k)) :
    Face (2*k+j) (a.turn k) ↔ Face (j+1) a := by
  constructor
  · intro f
    have hp := f.proper
    simp only [Box.Proper, Box.turn] at hp
    simp only [Box.Fits, quarter] at ha
    constructor
    · unfold Box.Proper
      omega
    · intro x y h₁ h₂ h₃ h₄
      have hh := f.h (x := k-1+y) (y := k-x) (by simp only [Box.turn]; omega)
        (by simp only [Box.turn]; omega) (by simp only [Box.turn]; omega) (by simp only [Box.turn]; omega)
      rw [b.lowH (by omega) (by omega) (by omega), show k-(k-x) = x by omega,
        show k-1+y-k+1 = y by omega] at hh
      rw [hh]
      simp only [Box.turn]
      omega
    · intro x y h₁ h₂ h₃ h₄
      have hv := f.v (x := k-1+y) (y := k-x-1) (by simp only [Box.turn]; omega)
        (by simp only [Box.turn]; omega) (by simp only [Box.turn]; omega) (by simp only [Box.turn]; omega)
      rw [b.lowV (by omega) (by omega) (by omega), show k-(k-x-1)-1 = x by omega,
        show k-1+y-k+1 = y by omega] at hv
      rw [hv]
      simp only [Box.turn]
      omega
  · intro f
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
