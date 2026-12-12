import Lean
import EightRows

/-! Audit all theorem declarations, including private auxiliary
theorems, in the three local projects. -/

open Lean StableMatching

#check Market.count_formula
#check Market.Record.holders_unique
#check Market.clipped_usable
#check Market.clipped_occupancy
#check Market.rank_expansion
#check EightRows.nat_mean
#check Market.rank_incidence
#check Market.rank_envelope
#check Market.rank_envelope_eight
#check Market.profile_envelope_eight
#check Market.RankDominates.score
#check Market.Words.exists_words
#check Market.Words.Reads.offered
#check Market.Words.Reads.cover
#check Market.Words.Reads.envelope_bound
#check Market.Words.Reads.high_bound
#check Market.lowStates_sum
#check Market.eight_high
#check Market.Words.Reads.total_bound
#check Market.slots_exist
#check Market.Slots.known_exists
#check Market.Slots.last_unique
#check Market.Slots.other_rank
#check Market.Slots.past_gap
#check Market.PrefixRun.occupied
#check Market.PrefixRun.holders_fixed
#check Market.PrefixRun.eligible_fixed
#check Market.Initial.top_weight
#check Market.Initial.missing_weight
#check Market.Initial.missing_weight_full
#check Market.occupied_formula
#check Market.Reach.project
#check Market.Reach.outside_winner
#check Market.recover_projection
#check Market.Lift.optional_subset
#check Market.Lift.optional_nonempty
#check Market.lifts_plain
#check Market.lifts_returning
#check Market.projection_bound
#check StateMaximum.witness8_lower
#check StateMaximum.maximum8_lower
#check StateMaximum.upperLayer_bound
#check StateMaximum.witness8_exact
#check StateMaximum.witness8_histogram
#check EightRows.of_evidence
#check EightRows.example44
#check EightRows.example53
#check EightRows.example431
#check EightRows.example332
#check EightRows.example422
#check EightRows.example521
#check EightRows.exampleGapOne
#check EightRows.exampleGapTwelve
#check EightRows.crossing_min
#check EightRows.weighted_hits
#check EightRows.weighted_loss
#check Market.Initial.disagreement_loss
#check EightRows.transfer_sum
#check EightRows.top_weight
#check EightRows.coatom_weight
#check EightRows.transfer_weights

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
          (`EightRows).isPrefixOf mod then
        match info with
        | .thmInfo _ =>
          audit := (((CollectAxioms.collect name).run env).run audit).2
          for ax in audit.axioms do
            unless allowed.contains ax do
              throwError "{name} uses the unexpected axiom {ax}"
          checked := checked + 1
          if (`EightRows).isPrefixOf mod then own := own + 1
          if privateToUserName name != name then
            privateCount := privateCount + 1
        | .axiomInfo _ =>
          unless info.isUnsafe && name.isInternal do
            throwError "Unexpected axiom declaration {name}"
          logInfo m!"Internal unsafe compiler declaration {name}"
        | _ => pure ()
  if own == 0 || own == checked || privateCount == 0 then throwError "Project theorem scan failed"
  logInfo m!"Audited {checked} theorems including {privateCount} private. Of these, {own} in EightRows. Axioms used: {audit.axioms}"
