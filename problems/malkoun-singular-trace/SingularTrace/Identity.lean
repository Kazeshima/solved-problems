import SingularTrace.Sound
import SingularTrace.Moves
import SingularTrace.Gram0
import SingularTrace.Gram1
import SingularTrace.Gram2
import SingularTrace.Gram3

/-! # Kernel check of the coefficient identity and the unitary inequality -/

open Matrix TraceSchur TraceSchur.Quintic
open scoped Matrix ComplexOrder

namespace SingularTrace
open Data

set_option maxHeartbeats 128000000 in
set_option maxRecDepth 32768 in
theorem expansion_check :
    checkExpansion hint q0 q1 q2 q3 tails scale = true := by
  decide +kernel

/-- Strengthened inequality against every unitary test matrix. -/
theorem gap_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (W : Uni ι)
    {A B C : Mat ι} (a : A.PosSemidef) (b : B.PosSemidef) (c : C.PosSemidef) :
    0 ≤ gap W A B C := by
  exact weighted_bound W (k := scale) (g₀ := q0) (g₁ := q1) (g₂ := q2) (g₃ := q3)
    (fun _ hw Z => positive0 hw Z) (fun _ hw Z => positive1 hw Z)
    (fun _ hw Z => positive2 hw Z) (fun _ hw Z => positive3 hw Z)
    (by decide) expansion_check a b c

end SingularTrace
