import Rhombus.Burnside

/-!
# Constant-coefficient recurrences

The first floor in the orbit polynomial increases by one every two rows, the
second by one every row. The same calculation works in both parity classes.
-/

namespace Rhombus
open Finset

set_option maxHeartbeats 800000 in
private theorem recurrence_poly (n k p p' q : ℚ) :
    poly (n+7) k (p'+3) (q+7) - 3*poly (n+6) k (p+3) (q+6) +
    poly (n+5) k (p'+2) (q+5) + 5*poly (n+4) k (p+2) (q+4) -
    5*poly (n+3) k (p'+1) (q+3) - poly (n+2) k (p+1) (q+2) +
    3*poly (n+1) k p' (q+1) - poly n k p q = 0 := by
  unfold poly labelled tri
  ring

/-- The order-seven recurrence starts just after the square in each column. -/
theorem recurrence (n k : ℕ) (hk : 1 ≤ k) (hn : 2*k < n) :
    (count (n+7) k : ℚ) - 3*count (n+6) k +
    count (n+5) k + 5*count (n+4) k - 5*count (n+3) k -
    count (n+2) k + 3*count (n+1) k - count n k = 0 := by
  rw [after_square (n+7) k hk (by omega), after_square (n+6) k hk (by omega),
    after_square (n+5) k hk (by omega), after_square (n+4) k hk (by omega),
    after_square (n+3) k hk (by omega), after_square (n+2) k hk (by omega),
    after_square (n+1) k hk (by omega), after_square n k hk hn]
  unfold value
  rw [show (n+7+k)/2 = (n+1+k)/2 + 3 by omega,
      show (n+6+k)/2 = (n+k)/2 + 3 by omega,
      show (n+5+k)/2 = (n+1+k)/2 + 2 by omega,
      show (n+4+k)/2 = (n+k)/2 + 2 by omega,
      show (n+3+k)/2 = (n+1+k)/2 + 1 by omega,
      show (n+2+k)/2 = (n+k)/2 + 1 by omega,
      show (2*(n+7)-k)/2 = (2*n-k)/2 + 7 by omega,
      show (2*(n+6)-k)/2 = (2*n-k)/2 + 6 by omega,
      show (2*(n+5)-k)/2 = (2*n-k)/2 + 5 by omega,
      show (2*(n+4)-k)/2 = (2*n-k)/2 + 4 by omega,
      show (2*(n+3)-k)/2 = (2*n-k)/2 + 3 by omega,
      show (2*(n+2)-k)/2 = (2*n-k)/2 + 2 by omega,
      show (2*(n+1)-k)/2 = (2*n-k)/2 + 1 by omega]
  push_cast
  exact recurrence_poly _ _ _ _ _

/-- Jeffery's fifth-difference conjecture for the unreduced cores (A233330). -/
theorem labelled_recurrence (n k : ℕ) (hk : 1 ≤ k) (hn : 2*k ≤ n) :
    (∑ i ∈ range 6, (-1 : ℤ)^i * (Nat.choose 5 i : ℤ) *
      ((cores (n+5-i) k).card : ℤ)) = 0 := by
  have hh : ((cores (n+5) k).card : ℚ) - 5*(cores (n+4) k).card +
      10*(cores (n+3) k).card - 10*(cores (n+2) k).card +
      5*(cores (n+1) k).card - (cores n k).card = 0 := by
    rw [card_cores (n+5) k hk (by omega), card_cores (n+4) k hk (by omega),
      card_cores (n+3) k hk (by omega), card_cores (n+2) k hk (by omega),
      card_cores (n+1) k hk (by omega), card_cores n k hk hn]
    push_cast
    unfold labelled tri
    ring
  norm_num [Finset.sum_range_succ, Nat.choose]
  rw [show n+5-2 = n+3 by omega, show n+5-3 = n+2 by omega, show n+5-4 = n+1 by omega]
  apply (show Function.Injective (Int.cast : ℤ → ℚ) from Int.cast_injective)
  push_cast
  linarith

end Rhombus
