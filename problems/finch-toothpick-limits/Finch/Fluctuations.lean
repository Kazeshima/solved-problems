import Finch.Universal
import Finch.Modulus
import Finch.PeakLimit

namespace Finch

theorem complement {r i : ℕ} (hi : i < 2^r) :
    ones (2^r-i-1)+ones i = r := by
  induction r generalizing i with
  | zero =>
    rw [pow_zero] at hi
    simp [show i = 0 by omega]
  | succ r ih =>
    rw [pow_succ'] at hi ⊢
    have hh := ih (i := i/2) (by omega)
    rcases Nat.mod_two_eq_zero_or_one i with he | ho
    · have h := ones_even (i/2)
      rw [show 2*(i/2) = i by omega] at h
      rw [show 2*2^r-i-1 = 2*(2^r-i/2-1)+1 by omega,ones_odd,h]
      omega
    · have h := ones_odd (i/2)
      rw [show 2*(i/2)+1 = i by omega] at h
      rw [show 2*2^r-i-1 = 2*(2^r-i/2-1) by omega,ones_even,h]
      omega

theorem tail_sum {r t : ℕ} (ht : t ≤ 2^r) :
    (tail A r t:ℝ) = 3^r * ∑ i ∈ Finset.range t, 1/(3:ℝ)^ones i := by
  induction t with
  | zero => simp [tail]
  | succ t ih =>
    have he : (3:ℝ)^r * (1/3^ones t) = 3^ones (2^r-t-1) := by
      rw [mul_one_div,div_eq_iff (by positivity),←pow_add,complement ht]
    rw [tail_reversed _ _ ht,Nat.cast_add,ih (by omega),Finset.sum_range_succ,mul_add,he]
    push_cast
    rfl

theorem first_phase {m r : ℕ} (h : m ≤ r) :
    tail A r (2^m) = 3^(r-m)*4^m := standard.tail_dyadic h

theorem second_phase {m r : ℕ} (h : m+2 ≤ r) :
    tail A r (3*2^m) = 3^(r-(m+2))*(15*4^m) := by
  have he : (2:ℕ)^(m+2) = 4*2^m := by rw [pow_succ',pow_succ']; ring
  have hh : (4:ℕ)^(m+2) = 16*4^m := by rw [pow_succ',pow_succ']; ring
  rw [standard.tail_scale h (by omega)]
  have hw : tail A (m+2) (3*2^m) = 15*4^m := by
    unfold tail
    rw [A_pow,show 2^(m+2)-3*2^m = 2^m by omega,A_pow,hh]
    omega
  rw [hw]

end Finch
