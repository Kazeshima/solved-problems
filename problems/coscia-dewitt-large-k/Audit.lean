import ConvexLarge
import Lean

open Lean

/-!
Check transitive dependencies for every project theorem, including private
and generated ones. Also print individual results for the principal claims.
The command fails if the kernel's axiom collector finds anything beyond
the three declarations used by ordinary classical Lean proofs.
-/

set_option maxHeartbeats 10000000 in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let targets := [
    ``ConvexLarge.large_k, ``ConvexLarge.growth_constants,
    ``ConvexLarge.between_rates, ``ConvexLarge.eventually_lower,
    ``ConvexLarge.eventually_upper, ``ConvexLarge.lower_uniform,
    ``ConvexLarge.upper_uniform, ``ConvexLarge.lower_uniform_log,
    ``ConvexLarge.upper_uniform_log, ``ConvexLarge.lower_scale,
    ``ConvexLarge.upper_scale, ``ConvexLarge.integer_scale,
    ``ConvexLarge.scale_budget, ``ConvexLarge.capacity_bounds,
    ``ConvexLarge.Flat.log_lower, ``ConvexLarge.Flat.log_tables,
    ``ConvexLarge.rate_le_upper, ``ConvexLarge.log_upper,
    ``ConvexLarge.log_factorial, ``ConvexLarge.Flat.lower_rate,
    ``ConvexLarge.upper_rate, ``ConvexLarge.Flat.finite_lower,
    ``ConvexLarge.finite_upper, ``ConvexLarge.weighted_upper,
    ``ConvexLarge.upper_power, ``ConvexLarge.Flat.log_lift,
    ``ConvexLarge.log_scale, ``ConvexLarge.radius_budget,
    ``ConvexLarge.radius_close, ``ConvexLarge.quotient_good,
    ``ConvexLarge.lift_good, ``ConvexLarge.lift_count,
    ``ConvexLarge.Histogram.lift, ``ConvexLarge.sort_injective,
    ``ConvexLarge.construct, ``ConvexLarge.reconstruct,
    ``ConvexLarge.bins_card, ``ConvexLarge.Encodes.unique,
    ``ConvexLarge.Encodes.exists, ``ConvexLarge.Flat.word_family,
    ``ConvexLarge.Flat.many_assignments, ``ConvexLarge.tour_count,
    ``ConvexLarge.tour_word, ``ConvexLarge.Flat.schedule_tours,
    ``ConvexLarge.Flat.schedule_compatible, ``ConvexLarge.Flat.schedule_legal,
    ``ConvexLarge.Flat.network_balanced, ``ConvexLarge.Flat.network_inj,
    ``ConvexLarge.row_restore, ``ConvexLarge.row_legal,
    ``ConvexLarge.row_balance, ``ConvexLarge.row_length,
    ``ConvexLarge.table_position, ``ConvexLarge.table_count,
    ``ConvexLarge.tables_count, ``ConvexLarge.banded_count,
    ``ConvexLarge.banded_step, ``ConvexLarge.Moves.legal,
    ``ConvexLarge.routes, ``ConvexLarge.opposite,
    ``ConvexLarge.partner_exists, ``ConvexLarge.Connected.guide,
    ``ConvexLarge.Tour.rebuild, ``ConvexLarge.euler]
  let env ← getEnv
  let mut checked : NameSet := {}
  let mut names : Array Name := #[]
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless (`ConvexLarge).isPrefixOf mod || (`ConvexGrowth).isPrefixOf mod ||
        (`ConvexPatterns).isPrefixOf mod ||
        mod == `LocalConvex.Shape do continue
    let mut count := 0
    for ci in env.header.moduleData[i]!.constants do
      if let .thmInfo info := ci then
        let decl := info.name
        names := names.push decl
        if targets.contains decl then
          let used ← Lean.collectAxioms decl
          for ax in used do
            unless allowed.contains ax do
              throwError m!"disallowed axiom {ax} in {decl}"
          logInfo m!"checked {decl} with {used}"
        checked := checked.insert decl
        count := count + 1
    logInfo m!"{mod} ({count} theorem declarations)"
  for decl in targets do
    unless checked.contains decl do
      throwError m!"missing audited theorem {decl}"
  -- Same traversal as Lean.collectAxioms, sharing the visited set over all roots.
  let (_, state) := ((names.forM Lean.CollectAxioms.collect).run env).run {}
  for ax in state.axioms do
    unless allowed.contains ax do
      throwError m!"disallowed axiom {ax} in project theorem dependencies"
  logInfo m!"All transitive axioms: {state.axioms}"
  logInfo m!"{names.size} theorem declarations passed, including {targets.length} principal claims"
