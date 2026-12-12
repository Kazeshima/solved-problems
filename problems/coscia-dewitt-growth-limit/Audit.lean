import ConvexGrowth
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
    ``ConvexGrowth.one_lt_rate, ``ConvexGrowth.Repeatable.eventual,
    ``ConvexGrowth.Repeatable.bound, ``ConvexGrowth.repeatable_of_recovery,
    ``ConvexGrowth.finiteCode_of_recovery, ``ConvexGrowth.FiniteCode.bound,
    ``ConvexGrowth.code_implies_growth, ``ConvexGrowth.arm_bend,
    ``ConvexGrowth.arm_bottom, ``ConvexGrowth.arm_last,
    ``ConvexGrowth.valley_collision, ``ConvexGrowth.filler_free,
    ``ConvexGrowth.valley_shift, ``ConvexGrowth.fresh_interval,
    ``ConvexGrowth.through_end, ``ConvexGrowth.path_splice,
    ``ConvexGrowth.cycle_splice, ``ConvexGrowth.final_top,
    ``ConvexGrowth.wire_unique, ``ConvexGrowth.wire_cover,
    ``ConvexGrowth.wire_last, ``ConvexGrowth.filler_bend,
    ``ConvexGrowth.rotate, ``ConvexGrowth.close_prefix,
    ``ConvexGrowth.absorb_cycle, ``ConvexGrowth.marker_width,
    ``ConvexGrowth.rotate_width, ``ConvexGrowth.create_width,
    ``ConvexGrowth.absorb_width, ``ConvexGrowth.empty_band,
    ``ConvexGrowth.port_count, ``ConvexGrowth.long_injection,
    ``ConvexGrowth.sparse_patch, ``ConvexGrowth.marker_adjustment,
    ``ConvexGrowth.marked_windows, ``ConvexGrowth.marked_gaps,
    ``ConvexGrowth.three_windows, ``ConvexGrowth.total_loss,
    ``ConvexGrowth.dense_cost, ``ConvexGrowth.dense_losses,
    ``ConvexGrowth.restore_deficits, ``ConvexGrowth.cycle_sum,
    ``ConvexGrowth.path_sum, ``ConvexGrowth.loss_codes,
    ``ConvexGrowth.excursion_codes, ``ConvexGrowth.sparse_bytes,
    ``ConvexGrowth.far_reduce, ``ConvexGrowth.few_short,
    ``ConvexGrowth.code_implies_supremum, ``ConvexGrowth.record_budget,
    ``ConvexGrowth.codes_of_maps, ``ConvexGrowth.maps_imply_growth,
    ``ConvexGrowth.frame_mul, ``ConvexGrowth.frame_copies,
    ``ConvexGrowth.frame_bound, ``ConvexGrowth.framed_growth,
    ``ConvexGrowth.framed_supremum, ``ConvexGrowth.finish_stack,
    ``ConvexGrowth.ready_framed, ``ConvexGrowth.joint_growth,
    ``ConvexGrowth.overlap_mul, ``ConvexGrowth.scaled_bound,
    ``ConvexGrowth.scaled_growth, ``ConvexGrowth.scaled_supremum,
    ``ConvexGrowth.Window.bounded, ``ConvexGrowth.Window.advance_tracks,
    ``ConvexGrowth.Window.write_inj, ``ConvexGrowth.Window.closed_perm,
    ``ConvexGrowth.Window.framed_walk, ``ConvexGrowth.Window.return_le,
    ``ConvexGrowth.Window.return_eq, ``ConvexGrowth.Window.return_mul,
    ``ConvexGrowth.Window.walkRate_mono, ``ConvexGrowth.Window.inner_limit,
    ``ConvexGrowth.Window.outer_limit, ``ConvexGrowth.Window.ways_le,
    ``ConvexGrowth.Window.ways_succ, ``ConvexGrowth.Window.Iterates.ways_bound,
    ``ConvexGrowth.Window.Certificate.walk_bound, ``ConvexGrowth.Window.certificate_count,
    ``ConvexGrowth.Window.certificate_growth, ``ConvexGrowth.Window.k3_certificate,
    ``ConvexGrowth.Window.goodEdge_spec, ``ConvexGrowth.Window.table_path,
    ``ConvexGrowth.Window.table_powers, ``ConvexGrowth.Window.table_count,
    ``ConvexGrowth.Window.table_growth, ``ConvexGrowth.Window.witness_ok,
    ``ConvexGrowth.Window.witness_lower, ``ConvexGrowth.Window.above_two]
  let env ← getEnv
  let mut checked : NameSet := {}
  let mut names : Array Name := #[]
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless (`ConvexGrowth).isPrefixOf mod || (`ConvexPatterns).isPrefixOf mod ||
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
