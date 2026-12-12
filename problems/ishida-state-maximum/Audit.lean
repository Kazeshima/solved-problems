import Lean
import StableMatching
import StateMaximum

/-! Inspect the main statements and the transitive axiom footprint of
all theorem declarations in both the project and its local dependency.
Reject additional safe axioms in these modules. The Lean compiler also
emits internal unsafe executable declarations for function closures.
These are outside the kernel proof language and reported separately. -/

open Lean StableMatching

#check Market.state_count
#check Market.count_formula
#check Market.full_support_formula
#check Market.prefix_formula
#check Market.represented_total
#check Market.protects_iff
#check Market.trim_states
#check Market.Transfer.card
#check Market.Initial.decomposition
#check Market.Initial.promoted_upper
#check Market.Initial.weighted_iff
#check Market.suffix_multiplicity
#check Market.Initial.count_by_suffix
#check Market.Initial.weight_by_suffix
#check StateMaximum.crossing_gap
#check Market.Initial.five_strict
#check Market.front_trials
#check Market.frontier_mono
#check Market.frontier_advance
#check Market.Initial.spill_count
#check Market.force_roots
#check StateMaximum.Level.prune_loss
#check StateMaximum.Level.expansion_count
#check StateMaximum.Level.Expansion.recover
#check StateMaximum.Trace.mass_chain
#check StateMaximum.Trace.compatible_count
#check StateMaximum.Trace.record_count
#check Market.Initial.large_bound
#check Market.large_bound
#check Market.deficit_cumulative
#check Market.clipped_grid
#check Market.excess_count
#check Market.compressed_layer
#check Market.ranked_strict
#check Market.Reach.next_designated
#check Market.Reach.collision_load
#check Market.load_insert
#check Market.Running.next
#check Market.Filled.allowance_safe
#check Market.Filled.grid_lower
#check Market.ranked_lower
#check StateMaximum.Allocation.Reader.history_unchanged
#check StateMaximum.Allocation.Reader.law
#check StateMaximum.RandomBlock.Plan.law
#check StateMaximum.RandomBlock.Plan.outside_law
#check StateMaximum.RandomBlock.Plan.coupled
#check StateMaximum.RandomBlock.Plan.completion
#check StateMaximum.Allocation.coverage_bounds
#check StateMaximum.Allocation.spread_bound
#check StateMaximum.Allocation.point_drift
#check StateMaximum.Allocation.sampled_charge
#check StateMaximum.Allocation.potential_bound
#check StateMaximum.Allocation.first_level
#check StateMaximum.Allocation.overflow_bound
#check StateMaximum.Allocation.coupon_tails
#check StateMaximum.Allocation.overflow_tail
#check StateMaximum.Allocation.loss_tail
#check StateMaximum.RandomBlock.Plan.many_good
#check StateMaximum.RandomBlock.finite_lower
#check StateMaximum.RandomBlock.log_window
#check StateMaximum.RandomBlock.explicit_lower
#check StateMaximum.Band.small_upper
#check StateMaximum.Band.few
#check StateMaximum.Band.upper
#check StateMaximum.Band.peak_cost
#check StateMaximum.Band.lower
#check StateMaximum.two_sided
#check StateMaximum.logarithmic_correction
#check StateMaximum.maximum_attained
#check StateMaximum.le_maximum
#check StateMaximum.maximum_bounds
#check StateMaximum.superpolynomial
#check StateMaximum.error_bound
#check StateMaximum.power_law
#check StateMaximum.asymptotic
#check Market.exceptional_moments
#check Market.occupancy_factorial
#check Market.moment_upper
#check Market.eight_upper
#check Market.state_upper
#check Market.occupancy_moment
#check StateMaximum.six_reduction
#check StateMaximum.seven_reduction
#check StateMaximum.deterministic
#check StateMaximum.pair5_lower
#check StateMaximum.pair6_lower
#check StateMaximum.witness7_lower
#check StateMaximum.witness8_lower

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
      if (`StableMatching).isPrefixOf mod || (`StateMaximum).isPrefixOf mod then
        match info with
        | .thmInfo _ =>
          audit := (((CollectAxioms.collect name).run env).run audit).2
          for ax in audit.axioms do
            unless allowed.contains ax do
              throwError "{name} uses the unexpected axiom {ax}"
          checked := checked + 1
          if (`StateMaximum).isPrefixOf mod then own := own + 1
          if privateToUserName name != name then
            privateCount := privateCount + 1
        | .axiomInfo _ =>
          unless info.isUnsafe && name.isInternal do
            throwError "Unexpected axiom declaration {name}"
          logInfo m!"Internal unsafe compiler declaration {name}"
        | _ => pure ()
  if own == 0 || own == checked || privateCount == 0 then throwError "Project theorem scan failed"
  logInfo m!"Audited {checked} theorems including {privateCount} private. Of these, {own} in StateMaximum. Axioms used: {audit.axioms}"
