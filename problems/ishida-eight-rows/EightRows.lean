import StableMatching
import StateMaximum
import EightRows.Layers
import EightRows.ProjectionBound
import EightRows.Witness
import EightRows.Examples
import EightRows.GapExamples
import EightRows.Missing
import EightRows.Peel
import EightRows.WeightedLoss

/-!
Extremal deferred acceptance on eight rows. The kernel checks the
rank bound from visible words, projection bounds, the restricted
grid count, quantitative tail losses and the exact histograms
of eight explicit witnesses.
The finite upper certificate remains external.
-/

/-- Unconditional lower bound on the same unrestricted maximum as
in the companion project. The finite upper exclusion is external. -/
theorem StateMaximum.maximum8_lower : 35764 ≤ StateMaximum.maximum 8 := by
  rw [← StateMaximum.witness8_exact]
  exact StateMaximum.le_maximum _
