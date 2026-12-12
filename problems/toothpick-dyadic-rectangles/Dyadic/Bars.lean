import Dyadic.Joints

/-! Edges parallel to the four arms of an internal cross. -/

namespace Sieve

variable {k x y : ℤ}

theorem Power.across (h : Power k) (hk : 2 ≤ k) (hx : k ≤ x) (hxl : x < 2*k-1)
    (hy : k-1 ≤ y) (hyl : y ≤ k+1) :
    H (2*(2*k)) x y ↔ y = k-1 ∨ y = k+1 := by
  by_cases hw : y = k
  · subst y
    apply iff_of_false _ (by omega)
    unfold H
    split <;> rw [h.base.belt (by omega)] <;> omega
  · refine iff_of_true ?_ (by omega)
    by_cases hz : y = k-1
    · subst y
      rw [h.base.lowH hx (by omega) (by omega), show k-(k-1) = 1 by omega]
      exact h.columnV hk (by omega) (by omega)
    · rw [show y = k+1 by omega, h.base.highH (by omega) (by omega), show k+1-k = 1 by omega]
      exact h.rowH (by omega) (by omega)

theorem Power.acrossLeft (h : Power k) (hx : 1 ≤ x) (hxl : x < k)
    (hy : k ≤ y) (hyl : y ≤ k+1) :
    H (2*(2*k)) x y := by
  by_cases hw : y = k
  · subst y
    by_cases hz : x = k-1
    · subst x
      rw [H, if_pos (by omega), h.base.old (by omega) (by omega) (by omega) (by omega),
          h.base.top (by omega) (by omega)]
      omega
    · rw [h.base.oldH (by omega) (by omega) (by omega) (by omega)]
      exact h.base.wallH (by omega) hxl
  · rw [show y = k+1 by omega, h.base.highH (by omega) (by omega),
        show k+1-k = 1 by omega, H_x]
    exact h.rowH (by omega) (by omega)

theorem Power.alongDown (h : Power k) (hx : k-1 ≤ x) (hxl : x ≤ k)
    (hy : 1 ≤ y) (hyl : y < k) : V (2*(2*k)) x y := by
  by_cases hw : x = k
  · subst x
    by_cases hz : y = k-1
    · subst y
      rw [V, if_neg (by omega), show k-1+1 = k by omega, h.base.belt (by omega)]
    · rw [h.base.lowV (by omega) (by omega) (by omega), show k-k+1 = 1 by omega]
      exact h.rowH (by omega) (by omega)
  · rw [show x = k-1 by omega, h.base.oldV (by omega) (by omega) (by omega) (by omega)]
    exact h.base.wallV (by omega) hyl

end Sieve
