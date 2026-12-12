import Dyadic.Freeze

namespace Sieve

variable {k x y : ℤ}

theorem Base.double_top (b : Base k) (hx : 0 ≤ x) (hxl : x < 2*k) :
    C (2*(2*k)) x (2*k) ↔ (x+2*k)%2 = 1 := by
  have hk := b.pos
  have s := b.split (j := 2*k) (by omega) (by omega)
  rw [show 2*(2*k) = 2*k+2*k by omega]
  by_cases hz : x = 0
  · subst x
    rw [axisY _ (by omega)]
    omega
  · rw [s.high (by omega) (by omega), show 2*k-k = k by omega,
        b.side_signed (by omega) (by omega)]
    omega

theorem Base.double_side (b : Base k) (hy : 0 ≤ y) (hyl : y < 2*k) :
    C (2*(2*k)) (2*k-1) y ↔ (2*k-1+y)%2 = 0 := by
  have hk := b.pos
  have s := b.split (j := 2*k) (by omega) (by omega)
  rw [show 2*(2*k) = 2*k+2*k by omega]
  by_cases hz : y = 0
  · subst y
    exact iff_of_false (axisX _ (by omega)) (by omega)
  · by_cases hu : k < y
    · rw [s.high (by omega) hu, show 2*k-1-k = k-1 by omega, b.side (by omega) (by omega)]
      omega
    · by_cases hw : y = k
      · subst y
        have := b.parity
        rw [s.belt_iff (by omega)]
        omega
      · rw [s.low (by omega) (by omega) (by omega), show 2*k-1-k+1 = k by omega,
            b.old_still (by omega) (by omega) hk, b.top (by omega) (by omega)]
        omega

/-- The diagonal translation and the turned lower branch give the
one-stage shift on the two lines adjacent to the axes. -/
theorem Base.double_shift (b : Base k) {j t : ℤ} (hj : 0 ≤ j) (hm : j ≤ 2*(2*k))
    (ht : 0 < t) (ho : t%2 = 1) : C j t 1 ↔ C (j+1) 1 (t+1) := by
  have hk := b.pos
  have hp := b.parity
  by_cases hl : j ≤ 2*k
  · exact b.shift hj hl ht ho
  · have s := b.split (j := j-2*k) (by omega) (by omega)
    have z := b.split (j := j-2*k+1) (by omega) (by omega)
    have e₁ : 2*k+(j-2*k) = j := by omega
    have e₂ : 2*k+(j-2*k+1) = j+1 := by omega
    by_cases hw : k = 1
    · subst k
      have hh := z.high (x := 1) (y := t+1) (by omega) (by omega)
      have hs := s.belt_iff (x := t) (by omega)
      rw [e₂, sub_self, show t+1-1 = t by omega, axisY _ ht] at hh
      rw [e₁] at hs
      rw [hh, hs]
      omega
    · by_cases he : t < k
      · have hs := s.old ht he (y := 1) (by omega) (by omega)
        have hz := z.old (x := 1) (y := t+1) (by omega) (by omega) (by omega) (by omega)
        rw [e₁] at hs
        rw [e₂] at hz
        rw [hs, hz, b.shift (by omega) (by omega) ht ho, b.old_still (by omega) (by omega) (by omega)]
      · have hs := s.low (x := t) (y := 1) (by omega) (by omega) (by omega)
        have hz := z.high (x := 1) (y := t+1) (by omega) (by omega)
        rw [e₁] at hs
        rw [e₂] at hz
        rw [hs, hz, show 1-k = -(k-1) by omega, symmX, show t+1-k = t-k+1 by omega]

theorem Base.double (b : Base k) : Base (2*k) := by
  have hk := b.pos
  exact ⟨by omega, by omega, b.double_still, b.double_top, b.double_side, b.double_shift⟩

theorem dyadic (m : ℕ) : Base (2^m) := by
  induction m with
  | zero =>
    rw [pow_zero]
    exact first
  | succ m ih =>
    rw [pow_succ, mul_comm]
    exact ih.double

end Sieve
