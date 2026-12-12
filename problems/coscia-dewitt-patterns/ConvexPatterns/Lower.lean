import ConvexPatterns.Ready

/-! A factorial lower estimate including the last partial block. -/
namespace ConvexPatterns
open LocalConvex List

variable {k n h r : ℕ}

theorem lower_full_blocks (hh : 1 ≤ h) (hk : 2*h ≤ k+1) (hr : r ≤ h) (m : ℕ) :
    h.factorial^m ≤ (ready k h (m*(h+1)+r)).card := by
  induction m with
  | zero =>
    rw [Nat.zero_mul,Nat.zero_add,Nat.pow_zero]
    exact Finset.card_pos.mpr ⟨_,short_ready hh hk hr (Perm.refl _)⟩
  | succ m ih =>
    rw [Nat.succ_mul,Nat.add_comm (m*(h+1)),Nat.add_assoc,pow_succ']
    exact le_trans (Nat.mul_le_mul_left _ ih) (ready_mul hh hk _)

theorem lower_bound (hh : 1 ≤ h) (hk : 2*h ≤ k+1) (n : ℕ) :
    h.factorial^(n/(h+1)) ≤ LocalConvex.count k n := by
  have hr := Nat.mod_lt n (by omega : 0 < h+1)
  have he := lower_full_blocks hh hk (by omega : n%(h+1) ≤ h) (n/(h+1))
  rw [Nat.mul_comm,Nat.div_add_mod] at he
  exact he.trans (ready_le _ _ _)

end ConvexPatterns
