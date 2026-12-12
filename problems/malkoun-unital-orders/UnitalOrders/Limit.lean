import UnitalOrders.Regular

/-! # All orders when the sum is central, with no invertibility assumption -/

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
def factor (k : ℕ) (t : ℝ) := t * (1+(1-t)/k)^k

theorem Dominates.orders (h : Dominates X Y) (k : ℕ) :
    MirrorSchur.e Y k ≤ MirrorSchur.e X k := by
  obtain ⟨l,r,s⟩ := h
  rw [MirrorSchur.spectrum r.1,MirrorSchur.spectrum l.1]
  exact s.orders l.eigenvalues_pos r.eigenvalues_pos k

theorem Dominates.bound (h : Dominates X Y) {k : ℕ}
    (hk : k+1 ≤ Fintype.card ι) (h0 : 0 < k) :
    MirrorSchur.e Y (k+1) ≤ factor k (tr Y / tr X) * MirrorSchur.e X (k+1) := by
  obtain ⟨l,r,s⟩ := h
  rw [MirrorSchur.spectrum r.1,MirrorSchur.spectrum l.1,trace_spectrum r.1,trace_spectrum l.1]
  exact (div_le_iff₀ (elt_pos (s := univ) (k := k+1) hk l.eigenvalues_pos)).mp
    (s.bound l.eigenvalues_pos r.eigenvalues_pos hk h0 rfl)

theorem Central.right_psd (h : Central A B C) : (rhs A B C).PosSemidef := by
  have ht : (squares A B C).PosSemidef := ((h.a.pow 2).add (h.b.pow 2)).add (h.c.pow 2)
  have hc : Commute (sumM A B C) (squares A B C) :=
    ((h.u.pow_right 2).add_right (h.v.pow_right 2)).add_right (h.w.pow_right 2)
  exact pos_int_scale (psd_prod ((h.a.add h.b).add h.c) ht hc) 5

theorem Central.orders (h : Central A B C) (k : ℕ) :
    MirrorSchur.e (rhs A B C) k ≤ MirrorSchur.e (lhs A B C) k := by
  simpa only [lift_zero] using at_zero
    (cont_e (cont_right A B C) k).continuousAt
    (cont_e (cont_left A B C) k).continuousAt (fun _ ht => (regular h ht).orders k)

/-- All singular-value orders including the determinant for a central sum. -/
theorem Central.all_orders (h : Central A B C) (k : ℕ) :
    singularSum (rhs A B C) k ≤ singularSum (lhs A B C) k := by
  rw [singularSum_psd h.right_psd,singularSum_psd (lhs_psd h.a h.b h.c)]
  exact h.orders k

theorem factor_cont (k : ℕ) : Continuous (factor k) :=
  continuous_id.mul ((continuous_const.add
    ((continuous_const.sub continuous_id).div_const (k:ℝ))).pow k)

theorem Central.bound (h : Central A B C) {k : ℕ} (hk : k+1 ≤ Fintype.card ι) (h0 : 0 < k)
    (ht : tr (lhs A B C) ≠ 0) :
    singularSum (rhs A B C) (k+1) ≤ factor k (tr (rhs A B C) / tr (lhs A B C)) *
      singularSum (lhs A B C) (k+1) := by
  rw [singularSum_psd h.right_psd,singularSum_psd (lhs_psd h.a h.b h.c)]
  have l := cont_left A B C
  have r := cont_right A B C
  have hL : tr (lhs (liftInput A 0) B C) ≠ 0 := by rwa [lift_zero]
  have v : ContinuousAt (fun t => tr (rhs (liftInput A t) B C) /
      tr (lhs (liftInput A t) B C)) 0 :=
    (cont_trace r).continuousAt.div (cont_trace l).continuousAt hL
  have u := ((factor_cont k).continuousAt.comp v).mul (cont_e l (k+1)).continuousAt
  simpa only [Function.comp_apply,lift_zero] using
    at_zero (cont_e r (k+1)).continuousAt u (fun _ t => (regular h t).bound hk h0)

end
end UnitalOrders
