import Lean
import MaximizerStructure

/-! Audit all theorem declarations, including private auxiliary
theorems, in the three local projects. -/

open Lean StableMatching

#check Market.Move.exact_count
#check Market.Move.balance
#check Market.Move.growth
#check Market.Move.loss_exists
#check Market.Move.sole_exact
#check Market.Move.matching
#check Market.Move.vectors_strict
#check Market.Sole.complete
#check Market.Terminal.prime_extension
#check Market.Terminal.prime_of_maximal
#check Market.EssentialBefore.witness
#check Market.Protected.after_deletion
#check Market.Protected.nonfirst
#check Market.Protected.intersection
#check Market.Protected.two_bidders
#check Market.Protected.last_only
#check Market.Protected.duplicate
#check Market.Protected.targets
#check Market.Represents.execute
#check Market.TwoPieces.boost
#check Market.Protected.combine
#check StateMaximum.optimal_protected
#check StateMaximum.maximizing_structure
#check StateMaximum.maximum_prime
#check StateMaximum.deficit_bound
#check StateMaximum.product_gain
#check StateMaximum.product_strict
#check StateMaximum.shifted_product
#check StateMaximum.small_failure
#check StateMaximum.shift_optimal

#check Market.together_second
#check Market.Protected.payout
#check Market.penultimate
#check StateMaximum.product_scaled
#check StateMaximum.rational_other
#check StateMaximum.admissible_iff
#check StateMaximum.admissible_max
#check StateMaximum.shift_tight
#check Market.board
#check Market.energy_bound
#check Market.star
#check Market.full_four
#check StateMaximum.exact_three
#check StateMaximum.exact_four
#check StateMaximum.four_structure
#check StateMaximum.four_histogram
#check StateMaximum.pair22_four
#check StateMaximum.pair31_four
#check StateMaximum.common_four
#check Market.Move.loss_iff
#check Market.vacancy
#check Market.Vacant.forces
#check Market.Vacant.sole
#check Market.Sole.vacant
#check Market.Protected.vacancy
#check Market.Move.occupied_iff
#check Market.Move.bonus_iff
#check Market.Move.preserved
#check Market.Move.truncated
#check Market.Move.new_winner
#check Market.Move.damages
#check Market.Move.matching_iff
#check Market.Terminal.last_iff
#check Market.Terminal.vacant_iff
#check Market.Terminal.unanimous_iff
#check Market.Terminal.unique_sole_iff
#check StateMaximum.maximizing_vacancy

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let env ← getEnv
  let mut own := 0
  let mut checked := 0
  let mut privateCount := 0
  -- Lean.collectAxioms runs this same traversal with an empty state.
  -- Reuse the visited set across roots to inspect each dependency once.
  let mut audit : CollectAxioms.State := {}
  for (name, info) in env.constants do
    if let some idx := env.getModuleIdxFor? name then
      let mod := env.header.moduleNames[idx.toNat]!
      if (`StableMatching).isPrefixOf mod || (`StateMaximum).isPrefixOf mod ||
          (`MaximizerStructure).isPrefixOf mod then
        match info with
        | .thmInfo _ =>
          audit := (((CollectAxioms.collect name).run env).run audit).2
          for ax in audit.axioms do
            unless allowed.contains ax do
              throwError "{name} uses the unexpected axiom {ax}"
          checked := checked + 1
          if (`MaximizerStructure).isPrefixOf mod then own := own + 1
          if privateToUserName name != name then
            privateCount := privateCount + 1
        | .axiomInfo _ =>
          unless info.isUnsafe && name.isInternal do
            throwError "Unexpected axiom declaration {name}"
          logInfo m!"Internal unsafe compiler declaration {name}"
        | _ => pure ()
  if own == 0 || own == checked || privateCount == 0 then throwError "Project theorem scan failed"
  logInfo m!"Audited {checked} theorems including {privateCount} private. Of these, {own} in MaximizerStructure. Axioms used: {audit.axioms}"
