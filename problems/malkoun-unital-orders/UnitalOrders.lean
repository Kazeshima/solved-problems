import UnitalOrders.Strict
import SingularTrace.Exact

/-! # Equality and the determinant specialization for central triples -/

open Finset Matrix TraceSchur TraceSchur.Quintic SingularTrace
open scoped Matrix ComplexOrder

namespace UnitalOrders
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A B C X Y : Mat ι}
open MirrorSchur (rotate)
open SingularTrace.Projected
variable {S K : Mat ι}
/-- Equality in any nonvanishing positive order is equivalent to the
four orthogonal summands of the trace problem. If the order vanishes
on the left, both sides vanish. -/
theorem Central.equality (h : Central A B C) {k : ℕ} (hk : k+1 ≤ Fintype.card ι)
    (hp : 0 < singularSum (lhs A B C) (k+1)) :
    singularSum (rhs A B C) (k+1) = singularSum (lhs A B C) (k+1) ↔ SchurBlocks A B C := by
  constructor
  · intro he
    have e : tr (rhs A B C) = tr (lhs A B C) := by
      by_contra hn
      exact (h.strict hk hp hn).ne he
    rw [rhs,tr_int,Int.cast_ofNat] at e
    exact Cubic.decompose h.a h.b h.c e.symm
  · intro v
    rw [v.identity]

theorem Central.determinant (h : Central A B C) :
    (rhs A B C).det.re ≤ (lhs A B C).det.re := by
  rw [← MirrorSchur.e_top,← MirrorSchur.e_top]
  exact h.orders _

end
end UnitalOrders
