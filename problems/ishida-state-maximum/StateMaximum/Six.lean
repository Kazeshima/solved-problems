import StateMaximum.Canonical

/-!
A finite lower certificate. The row indexed by the holder mask contains
the assigned receivers and free-counter limits, packed in base eight.
The kernel checks every assignment and the sum of all certified volumes.
-/

open Finset
open StableMatching
namespace StateMaximum

private def table6 : Table :=
  fun i => ([
    (0, 0), (0, 0), (0, 1), (1, 37376),
    (0, 9), (1, 37384), (8, 37378), (10, 37376),
    (512, 0), (1, 36936), (8, 36930), (10, 36928),
    (64, 36882), (66, 36880), (80, 36867), (83, 36864),
    (4096, 512), (1, 33864), (8, 33858), (10, 33856),
    (64, 33810), (66, 33808), (80, 33795), (83, 33792),
    (4096, 73), (1025, 32840), (1032, 32835), (1035, 32832),
    (1088, 32795), (1091, 32792), (1112, 32772), (1116, 32768),
    (32768, 4608), (1, 9288), (8, 9282), (10, 9280),
    (64, 9234), (66, 9232), (80, 9219), (83, 9216),
    (32768, 4169), (1025, 8264), (1032, 8259), (1035, 8256),
    (1088, 8219), (1091, 8216), (1112, 8196), (1116, 8192),
    (32768, 1097), (8193, 1608), (8200, 1603), (8203, 1600),
    (8256, 1563), (8259, 1560), (8280, 1540), (8284, 1536),
    (33792, 73), (9729, 72), (9736, 68), (9740, 64),
    (9792, 36), (9796, 32), (9824, 5), (9829, 0)
  ] : List (ℕ × ℕ)).getD i (0,0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pair6_lower : 1091 ≤ (pair 6 3).states.card := by
  apply certificate_bound (pair 6 3) table6 1091
  · decide +kernel
  · decide +kernel
  · decide +kernel

end StateMaximum
