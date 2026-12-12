import MirrorSchur.Numerals
import MirrorSchur.Second

/-!
Malkoun's symmetrized comparison in Edit 3 of MathOverflow answer 492315.

* `MirrorSchur.order_one` proves the original first-order inequality.
* `MirrorSchur.Three.witness` checks the explicit counterexample of order three.
* `MirrorSchur.counterexample` gives positive definite integer inputs for every
  order k ≥ 3 and every dimension n ≥ k.
* `MirrorSchur.absolute_spectrum` and `MirrorSchur.cubic` prove uniform bounds.
* `MirrorSchur.sharp`, `sharp_negative`, `sharp_abs` identify the optimal constants.
* `MirrorSchur.signed_range` and `closed_range` describe the exact open range
  for real positive definite inputs and the closure for integer ones for k ≥ 3.
* `MirrorSchur.first_range` and `first_closure` cover order one. At order two,
  `MirrorSchur.second_inclusion` gives inclusions instead of an exact upper value.
* `MirrorSchur.strict` excludes both endpoints when the denominator is positive.
* `MirrorSchur.quadratic` proves a stronger form of the quadratic comparison.

The elementary function `e` agrees with `esymm` of the eigenvalues by
`MirrorSchur.spectrum`. No simultaneous diagonalization is assumed.
-/
