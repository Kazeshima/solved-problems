import Dyadic.Power

/-! Static formulas at the dyadic stopping stages. -/

namespace Sieve

variable {k x y : ℤ}

theorem Base.old (b : Base k) (hx : 0 < x) (hxl : x < k) (hy : 0 < y) (hyl : y ≤ k) :
    C (2*(2*k)) x y ↔ C (2*k) x y := by
  rw [show 2*(2*k) = 2*k+2*k by omega]
  exact (b.split (j := 2*k) (by omega) (by omega)).old hx hxl hy hyl

theorem Base.high (b : Base k) (hx : 0 < x) (hy : k < y) :
    C (2*(2*k)) x y ↔ C (2*k) (x-k) (y-k) := by
  have hk := b.pos
  rw [show 2*(2*k) = 2*k+2*k by omega]
  exact (b.split (j := 2*k) (by omega) (by omega)).high hx hy

theorem Base.low (b : Base k) (hx : k ≤ x) (hy : 0 < y) (hyl : y < k) :
    C (2*(2*k)) x y ↔ C (2*k) (k-y) (x-k+1) := by
  rw [show 2*(2*k) = 2*k+2*k by omega]
  exact ((b.split (j := 2*k) (by omega) (by omega)).low hx hy hyl).trans
    (b.old_still (by omega) (by omega) (by omega))

theorem Base.belt (b : Base k) (hx : k ≤ x) :
    C (2*(2*k)) x k ↔ x = k := by
  have hk := b.pos
  rw [show 2*(2*k) = 2*k+2*k by omega,
      (b.split (j := 2*k) (by omega) (by omega)).belt_iff hx]
  omega

theorem Power.row (h : Power k) (hx : 0 ≤ x) (hxl : x < k) :
    C (2*k) x 1 ↔ x%2 = 0 ∨ Power (x+1) := by
  obtain ⟨m,rfl⟩ := h
  induction m with
  | zero =>
    rw [pow_zero] at *
    have hz : x = 0 := by omega
    subst x
    rw [axisY _ (by omega)]
    exact iff_of_true (by omega) (.inl (by omega))
  | succ m ih =>
    rw [pow_succ, mul_comm ((2:ℤ)^m) 2] at hxl ⊢
    have b := dyadic m
    have hp := b.pos
    by_cases hz : x = 0
    · subst x
      rw [axisY _ (by omega)]
      exact iff_of_true (by omega) (.inl (by omega))
    · by_cases hw : x < 2^m
      · rw [b.old (by omega) hw (by omega) (by omega)]
        exact ih hw
      · rw [(power m).last_iff (by omega) (by omega)]
        by_cases hb : (2:ℤ)^m = 1
        · rw [← hb, b.belt (by omega)]
          omega
        · rw [b.low (by omega) (by omega) (by omega)]
          by_cases ht : x+1 = 2*2^m
          · rw [show x-2^m+1 = 2^m by omega, b.top (by omega) (by omega)]
            omega
          · rw [b.side (by omega) (by omega)]
            omega

theorem Power.column (h : Power k) (hk : 2 ≤ k) (hy : 0 < y) (hyl : y ≤ k) :
    C (2*k) 1 y ↔ y%2 = 1 ∨ Power y := by
  by_cases he : y%2 = 0
  · have b := h.base
    have hs := b.shift (j := 2*k) (t := y-1) (by omega) (by omega) (by omega) (by omega)
    rw [b.old_still (by omega) (by omega) (by omega),
        h.row (by omega) (by omega), show y-1+1 = y by omega,
        or_iff_right (by omega : ¬((y-1)%2 = 0))] at hs
    rw [or_iff_right (by omega : ¬(y%2 = 1)), hs]
  · suffices hc : C (2*k) 1 y from iff_of_true hc (.inl (by omega))
    obtain ⟨m,rfl⟩ := h
    induction m with
    | zero =>
      rw [pow_zero] at hk
      omega
    | succ m ih =>
      rw [pow_succ, mul_comm ((2:ℤ)^m) 2] at hk hyl ⊢
      have b := dyadic m
      have hp := b.pos
      by_cases hw : y ≤ 2^m
      · by_cases hb : (2:ℤ)^m = 1
        · have hz : y = 2^m := by omega
          rw [hz, b.belt (by omega)]
          omega
        · rw [b.old (by omega) (by omega) hy hw]
          exact ih (by omega) hw
      · rw [b.high (by omega) (by omega), show 1-2^m = -(2^m-1) by omega,
            symmX, b.side (by omega) (by omega)]
        omega

end Sieve
