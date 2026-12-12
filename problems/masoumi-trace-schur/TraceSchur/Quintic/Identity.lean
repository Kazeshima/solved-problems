import TraceSchur.Quintic.Combine
import TraceSchur.Quintic.Moves
import TraceSchur.Quintic.Gram0
import TraceSchur.Quintic.Gram1
import TraceSchur.Quintic.Gram2
import TraceSchur.Quintic.Gram3
import TraceSchur.Quintic.Gram4

/-! # The trace Schur inequality at exponent three

The certificate is dimension-free. The five Gram matrix tests and the
coefficient identity below are all checked by the kernel on integer data.
-/

open Matrix
open scoped Matrix ComplexOrder

namespace TraceSchur
open Quintic Quintic.Data

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 32768 in
theorem quintic_check :
    checkIdentity hint q0 q1 q2 q3 q4 tails scale = true := by
  decide +kernel

end TraceSchur
