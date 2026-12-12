import StateMaximum.FiniteLower
import StateMaximum.LogWindow
import StateMaximum.CouponWindow
import StateMaximum.TailWindow

/-!
For every sufficiently large h and every n>=h this gives an actual
balanced market. The loss is at most an explicit constant plus
floor(log2 floor(log h)) + 1 in the exponent per outside row.
-/

open StableMatching Real
noncomputable section

namespace StateMaximum.RandomBlock
variable {n h m K : ℕ}

def Window.parameters (W : Window h m K) :
    Regime h (cut h m K) m (before h m) (after h m) 10000000000 where
  positive := W.positive
  cap := by have := W.cut_end; omega
  horizon := Nat.mul_le_mul_left _ (show m-8 ≤ m+8 by omega)
  a := rate
  u := shift h
  scales := W.scales
  coupon := W.coupon
  i := m+40000
  K := K
  endLevel := by have := W.cut_end; omega
  B := limits h
  overflow := W.overflow
  cost := W.cost

theorem window_lower (hn : h ≤ n) (W : Window h m K) :
    let b := cut h m K
    let E := (n-h)*(K+10000040000)
    ∃ I : Market n, n.choose h * (b^E * h^(n-h)) ≤ 4 * ((b+1)^E * I.states.card) := by
  have he := finite_lower hn W.parameters
  dsimp only at he
  rw [W.gap,show 40000 + K + 10000000000 = K + 10000040000 by omega] at he
  exact he

theorem explicit_lower (hn : h ≤ n) (hh : exp 100000 ≤ h) :
    let b := cut h (magnitude h) (levels h)
    let E := (n-h)*(levels h + 10000040000)
    ∃ I : Market n, n.choose h * (b^E * h^(n-h)) ≤ 4 * ((b+1)^E * I.states.card) :=
  window_lower hn (log_window hh)

end StateMaximum.RandomBlock
