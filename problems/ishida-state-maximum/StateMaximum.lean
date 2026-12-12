-- Audit.lean and Replay.lean also check the entire companion library.
import StableMatching
import StateMaximum.High
import StateMaximum.Residual
import StateMaximum.Compressed
import StateMaximum.Asymptotic
import StateMaximum.Tail
import StateMaximum.HigherBound
import StateMaximum.Represented
import StateMaximum.Groups
import StateMaximum.Five
import StateMaximum.Six
import StateMaximum.Seven
import StateMaximum.Eight

/-!
Extremal state counts for serial deferred acceptance. The kernel checks
the structural formulas, finite lower certificates and general bounds,
including both sides of the logarithmic correction. Specialized upper
enumerations, classifications and the Bell comparison are in the paper.
-/
