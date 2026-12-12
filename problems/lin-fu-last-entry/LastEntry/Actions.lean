import LastEntry.Options

/-! The three transition matrices follow from summing over the outgoing
width and the chosen slot. -/

namespace LastEntry
open PoweredCatalan Op Finset
variable (b z y : ℤ) (u : Col) (k : ℕ)

theorem shrink_sum (low : Bool) {j : ℕ} (hj : j < k) :
    ∑ i ∈ range (j+1), fee b z y low (join i (k-j) (j-i)) = b * mu z j := by
  simp only [fee_join,show k-j ≠ 0 by omega,false_and,if_false]
  rw [← sum_mul,hit_sum,mul_comm]

theorem plain_sum :
    ∑ i ∈ range (k+1), fee b z y true (join i 0 (k-i)) = mu z k := by
  simp only [fee_join,true_or,and_self,if_true,mul_one]
  exact hit_sum z k

theorem unary_hit :
    fee b z y false (join 0 0 k) = b * (if k = 0 then z else 1) := by
  rw [fee_join]; simp [mul_comm]

theorem high_sum :
    ∑ i ∈ range (k+1), fee b z y false (join i 0 (k-i)) =
      mu z k + (b-1) * (if k = 0 then z else 1) := by
  rw [← plain_sum b z y k,sum_range_succ',sum_range_succ',unary_hit]
  have he : (∑ i ∈ range k, fee b z y false (join (i+1) 0 (k-(i+1)))) =
      ∑ i ∈ range k, fee b z y true (join (i+1) 0 (k-(i+1))) := by
    simp [fee_join]
  rw [he,fee_join]
  simp only [Nat.sub_zero,true_or,and_self,if_true,mul_one]
  ring

theorem no_tick_sum :
    ∑ i ∈ range (k+1), mute b z y (join i 0 (k-i)) = shift (mu z) k := by
  cases k with
  | zero => simp [mute_join]
  | succ k =>
    rw [sum_range_succ',sh_succ]
    simp only [mute_join,Nat.succ_ne_zero,not_false_eq_true,and_self,if_true,
      Nat.succ_sub_succ_eq_sub,ne_eq,not_true_eq_false,and_false,if_false,add_zero]
    exact hit_sum z k

theorem advance_tail (low : Bool) :
    advance (fee b z y low) u k =
      (if low then 0 else y) * u (k+1) +
      (b * ∑ j ∈ range k, mu z j * u j +
      (∑ i ∈ range (k+1), fee b z y low (join i 0 (k-i))) * u k) := by
  rw [sum_positions,fee_leaf,sum_range_succ,Nat.sub_self,mul_sum]
  congr 2
  apply sum_congr rfl
  intro j hj
  rw [shrink_sum b z y k low (mem_range.mp hj),mul_assoc]

theorem advance_low : advance (fee b z y true) u k = slow b z u k := by
  rw [advance_tail,plain_sum,slow_apply,if_pos rfl]
  ring

theorem advance_high : advance (fee b z y false) u k = fast b z y u k := by
  rw [advance_tail,high_sum,fast_apply,slow_apply,if_neg Bool.false_ne_true]
  ring

theorem advance_mute : advance (mute b z y) u k = quiet z y u k := by
  rw [sum_positions,sum_range_succ,Nat.sub_self,no_tick_sum,quiet_apply]
  have he : mute b z y leaf = y := by simp [mute,tick]
  rw [he,sum_eq_zero,zero_add]
  intro j hj
  have ht := mem_range.mp hj
  simp [mute_join,show k-j ≠ 0 by omega]

end LastEntry
