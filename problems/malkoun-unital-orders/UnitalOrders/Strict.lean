import UnitalOrders.Limit

/-! # Strict comparison at every nonzero order -/

open Finset Matrix TraceSchur TraceSchur.Quintic SingularTrace
open scoped Matrix ComplexOrder

namespace UnitalOrders
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A B C X Y : Mat ι}
open MirrorSchur (rotate)
open SingularTrace.Projected
variable {S K : Mat ι}
open Filter SingularTrace.Coeff
open scoped Topology
theorem factor_lt {k : ℕ} (h : 0 < k) {t : ℝ} (ht : 0 ≤ t) (u : t < 1) :
    factor k t < 1 := by
  rcases ht.eq_or_lt with rfl|v
  · simp [factor]
  have hk : 0 < (k : ℝ) := by exact_mod_cast h
  have ha := div_pos (sub_pos.mpr u) hk
  have hc : 0 < 1 + (1-t)/k := add_pos zero_lt_one ha
  unfold factor
  apply (Real.log_lt_log_iff (by positivity) zero_lt_one).mp
  rw [Real.log_one,Real.log_mul v.ne' (by positivity),Real.log_pow]
  have w := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hc) hk.le
  rw [add_sub_cancel_left,mul_div_cancel₀ _ hk.ne'] at w
  linarith only [w,Real.log_lt_sub_one_of_pos v u.ne]

theorem singular_one {M : Mat ι} (h : M.PosSemidef) : singularSum M 1 = tr M := by
  rw [singularSum_one,nuclear_psd h]

theorem Central.trace_le (h : Central A B C) : tr (rhs A B C) ≤ tr (lhs A B C) := by
  rw [← singular_one h.right_psd,← singular_one (lhs_psd h.a h.b h.c)]
  exact h.all_orders 1

theorem Central.strict (h : Central A B C) {k : ℕ} (hk : k+1 ≤ Fintype.card ι)
    (hp : 0 < singularSum (lhs A B C) (k+1)) (hn : tr (rhs A B C) ≠ tr (lhs A B C)) :
    singularSum (rhs A B C) (k+1) < singularSum (lhs A B C) (k+1) := by
  have u := h.trace_le.lt_of_ne hn
  by_cases z : k = 0
  · subst k
    rw [zero_add,singular_one h.right_psd,singular_one (lhs_psd h.a h.b h.c)]
    exact u
  have h0 := Nat.pos_of_ne_zero z
  have ht := tr_nonneg h.right_psd
  have hv := ht.trans_lt u
  apply (h.bound hk h0 hv.ne').trans_lt
  exact mul_lt_of_lt_one_left hp (factor_lt h0 (div_nonneg ht hv.le) ((div_lt_one hv).mpr u))

end
end UnitalOrders
