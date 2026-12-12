import Dyadic.Central

/-! Edges transverse to the four arms of an internal cross. -/

namespace Sieve

variable {k x y : ℤ}

theorem even_cut {s : ℤ} (hs : 0 ≤ s) (he : s%2 = 0) : Power (s+1) ↔ s = 0 := by
  constructor
  · intro h
    have := h.base.parity
    omega
  · rintro rfl
    exact power 0

theorem Power.cutRight (h : Power k) (hx : k ≤ x) (hxl : x < 2*k) :
    V (2*(2*k)) x k ↔ Power (x-k+1) := by
  have hp := h.pos
  unfold V
  split
  next he =>
    rw [h.base.belt hx, even_cut (by omega) (by omega)]
    omega
  next ho =>
    rw [h.base.high (by omega) (by omega), show k+1-k = 1 by omega,
        h.row (by omega) (by omega), or_iff_right (by omega)]

theorem Power.cutLowerRight (h : Power k) (hk : 2 ≤ k) (hx : k ≤ x) (hxl : x < 2*k) :
    V (2*(2*k)) x (k-1) ↔ Power (x-k+1) := by
  unfold V
  split
  next he =>
    rw [h.base.low hx (by omega) (by omega), show k-(k-1) = 1 by omega,
        h.column hk (by omega) (by omega), or_iff_right (by omega)]
  next ho =>
    rw [show k-1+1 = k by omega, h.base.belt hx, even_cut (by omega) (by omega)]
    omega

theorem Power.cutLeft (h : Power k) (hx : 1 ≤ x) (hxl : x ≤ k) :
    V (2*(2*k)) x k ↔ Power (k-x+1) := by
  by_cases hw : x = k
  · subst x
    rw [h.cutRight (by omega) (by omega)]
  · unfold V
    split
    next he =>
      rw [h.base.old (by omega) (by omega) (by omega) (by omega),
          h.base.top (by omega) (by omega), even_cut (by omega) (by omega)]
      omega
    next ho =>
      rw [h.base.high (by omega) (by omega), show k+1-k = 1 by omega,
          show x-k = -(k-x) by omega, symmX, h.row (by omega) (by omega),
          or_iff_right (by omega)]

theorem Power.cutDown (h : Power k) (hk : 2 ≤ k) (hy : 1 ≤ y) (hyl : y ≤ k) :
    H (2*(2*k)) (k-1) y ↔ Power (k-y+1) := by
  by_cases hw : y = k
  · subst y
    have hh := h.base.old (x := k-1) (y := k) (by omega) (by omega) (by omega) (by omega)
    rw [H, if_pos (by omega), hh, h.base.top (by omega) (by omega), sub_self]
    exact iff_of_true (by omega) (power 0)
  · unfold H
    split
    next ho =>
      rw [h.base.old (by omega) (by omega) (by omega) (by omega),
          h.base.side (by omega) (by omega), even_cut (by omega) (by omega)]
      omega
    next he =>
      rw [show k-1+1 = k by omega, h.base.low (by omega) (by omega) (by omega),
          show k-k+1 = 1 by omega, h.row (by omega) (by omega), or_iff_right (by omega)]

end Sieve
