import TraceSchur.Quintic.Reduce
import TraceSchur.Quintic.Identity

open Matrix
open scoped Matrix ComplexOrder

namespace TraceSchur
open Quintic Quintic.Data

/-- All positive semidefinite Hermitian triples satisfy the quintic inequality. -/
theorem schur_three {ι : Type*} [Fintype ι] [DecidableEq ι] {A B C : Mat ι}
    (a : A.PosSemidef) (b : B.PosSemidef) (c : C.PosSemidef) :
    0 ≤ tr (schur 3 A B C) :=
  certificate_sound (hint := hint) (tails := tails) (k := scale)
    (g₀ := q0) (g₁ := q1) (g₂ := q2) (g₃ := q3) (g₄ := q4)
    (fun _ hw => positive0 hw) (fun _ hw => positive1 hw)
    (fun _ hw => positive2 hw) (fun _ hw => positive3 hw) (fun _ hw => positive4 hw)
    (by decide : 0 < scale) quintic_check a b c

end TraceSchur
