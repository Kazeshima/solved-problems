import StateMaximum.Canonical

/-!
A finite lower certificate. The row indexed by the holder mask contains
the assigned receivers and free-counter limits, packed in base eight.
The kernel checks every assignment and the sum of all certified volumes.
-/

open Finset
open StableMatching
namespace StateMaximum

private def table5 : Table :=
  fun i => ([
    (0, 0), (0, 0), (0, 1), (1, 4608),
    (0, 9), (1, 4616), (8, 4610), (10, 4608),
    (512, 0), (1, 4168), (8, 4162), (10, 4160),
    (64, 4114), (66, 4112), (80, 4099), (83, 4096),
    (4096, 512), (1, 1096), (8, 1090), (10, 1088),
    (64, 1042), (66, 1040), (80, 1027), (83, 1024),
    (4096, 73), (1025, 72), (1032, 67), (1035, 64),
    (1088, 27), (1091, 24), (1112, 4), (1116, 0)
  ] : List (ℕ × ℕ)).getD i (0,0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pair5_lower : 232 ≤ (pair 5 3).states.card := by
  apply certificate_bound (pair 5 3) table5 232
  · decide +kernel
  · decide +kernel
  · decide +kernel

end StateMaximum
