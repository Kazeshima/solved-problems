import Dyadic.Transfer

/-! Edges on and adjacent to the two coordinate axes. -/

namespace Sieve

variable {k x y : ℤ}

theorem no_horizontal_axis (n x : ℤ) : ¬ H n x 0 := by
  unfold H
  split <;> exact axisX _ (by omega)

theorem no_vertical_axis (n : ℤ) (hy : 0 < y) : ¬ V n 0 y := by
  unfold V
  split <;> rw [axisY _ (by omega)] <;> omega

theorem Power.rowH (h : Power k) (hx : 0 ≤ x) (hxl : x < k-1) : H (2*k) x 1 := by
  unfold H
  split <;> rw [h.row (by omega) (by omega)] <;> exact .inl (by omega)

theorem Power.columnV (h : Power k) (hk : 2 ≤ k) (hy : 0 ≤ y) (hyl : y < k) :
    V (2*k) 1 y := by
  unfold V
  split <;> rw [h.column hk (by omega) (by omega)] <;> exact .inl (by omega)

theorem Power.rowV (h : Power k) (hx : 0 ≤ x) (hxl : x < k) :
    V (2*k) x 0 ↔ Power (x+1) := by
  have hp := h.pos
  unfold V
  split
  next he =>
    by_cases hz : x = 0
    · subst x
      rw [origin]
      exact iff_of_true (by omega) (power 0)
    · apply iff_of_false (axisX _ hz)
      intro g
      have := g.base.parity
      omega
  next ho =>
    rw [zero_add, h.row hx hxl, or_iff_right (by omega)]

theorem Power.columnH (h : Power k) (hk : 2 ≤ k) (hy : 0 < y) (hyl : y ≤ k) :
    H (2*k) 0 y ↔ Power y := by
  unfold H
  split
  next ho =>
    rw [axisY _ hy]
    constructor
    · rintro ⟨rfl,_⟩
      exact power 0
    · intro g
      have := g.base.parity
      omega
  next he =>
    rw [zero_add, h.column hk hy hyl, or_iff_right (by omega)]

theorem Base.wallH (b : Base k) (hx : 0 ≤ x) (hxl : x < k) : H (2*k) x k := by
  unfold H
  split <;> rw [b.top (by omega) (by omega)] <;> omega

theorem Base.wallV (b : Base k) (hy : 0 ≤ y) (hyl : y < k) : V (2*k) (k-1) y := by
  unfold V
  split <;> rw [b.side (by omega) (by omega)] <;> omega

theorem between {p : ℤ} (h : Power p) {z : ℤ} (hl : p ≤ z) (hu : z ≤ 2*p) :
    Power z ↔ z = p ∨ z = 2*p := by
  by_cases he : z = p
  · subst z
    exact iff_of_true h (.inl rfl)
  · rw [h.last_iff (by omega) hu, or_iff_right he]

end Sieve
