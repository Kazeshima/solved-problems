import SmallCoupling.Exponent
import SmallCoupling.Spectrum
import SmallCoupling.Counts
import SmallCoupling.PhysicalCharge
import SmallCoupling.Crossing

/-! Small-coupling theory of the periodic extended Nicolai model.

The chain is indexed by `n` cells (physical length `2*n`). `physical` accepts the
original odd/even annihilators as a `Chain`; `holes` changes the sign and takes
adjoints on the even sublattice for the transformed supercharge `Chain.Q`.
See `tests/Audit.lean` for the public entry points. -/
