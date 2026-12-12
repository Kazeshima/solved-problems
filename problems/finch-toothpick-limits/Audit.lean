import Finch
import Lean

open Lean

/-!
Check transitive dependencies for every project theorem, including private
and generated ones. Also print individual results for the principal claims.
The command fails if the kernel's axiom collector finds anything beyond
the three declarations used by ordinary classical Lean proofs.
-/

set_option maxHeartbeats 50000000 in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let targets := [
    ``Toothpick.ordinary_eq, ``Sieve.power,
    ``Finch.Lattice.generation_color, ``Finch.Lattice.step_union,
    ``Finch.Lattice.doubling, ``Finch.Lattice.has_parent,
    ``Finch.Lattice.incidence, ``Finch.Lattice.count_even,
    ``Finch.Lattice.count_odd, ``Finch.Lattice.same_degree,
    ``Finch.Lattice.digital, ``Finch.Frame.degree,
    ``Finch.cubic_formula, ``Finch.twisted_count,
    ``Finch.square_degree, ``Finch.ulam_rule,
    ``Finch.profile, ``Finch.A_scale,
    ``Finch.A_block, ``Finch.mass_cascade,
    ``Finch.A_mass, ``Finch.weight_formula,
    ``Finch.weight_bound, ``Finch.toothpick_count,
    ``Finch.sites_card, ``Finch.quad_union,
    ``Finch.quad_size, ``Finch.toothpick_rec,
    ``Finch.T_recur, ``Finch.T_double,
    ``Finch.toothpick_profile, ``Finch.B_pow,
    ``Finch.B_block, ``Finch.Cascade.compare,
    ``Finch.Cascade.wrap, ``Finch.Cascade.window,
    ``Finch.Cascade.tail_scale, ``Finch.Cascade.modulus,
    ``Finch.Cascade.profile_error, ``Finch.Cascade.uniform,
    ``Finch.toothpick_drift, ``Finch.A_le_B,
    ``Finch.shifted_error, ``Finch.scale_gap,
    ``Finch.gap_limit, ``Finch.T_limit,
    ``Finch.U_limit, ``Finch.difference_limit,
    ``Finch.T_liminf, ``Finch.U_liminf,
    ``Finch.finch, ``Finch.ratio,
    ``Finch.T_limsup, ``Finch.U_limsup,
    ``Finch.joint_iff, ``Finch.mean_pow,
    ``Finch.mean_liminf, ``Finch.avg_square,
    ``Finch.coupled, ``Finch.deficit,
    ``Finch.uniform_upper, ``Finch.uniform_lower,
    ``Finch.peak_estimate, ``Finch.peak_error,
    ``Finch.peak_relative, ``Finch.peak_limit,
    ``Finch.step_test, ``Finch.greedy_eq,
    ``Finch.Winner.support, ``Finch.Winner.odd,
    ``Finch.ulam_odd, ``Finch.round_down,
    ``Finch.candidates_length, ``Finch.Winner.candidate,
    ``Finch.gridSearch_spec, ``Finch.gridSearch_nonempty,
    ``Finch.gridSearch_U, ``Finch.grid_interval,
    ``Finch.effective, ``Finch.strict_min,
    ``Finch.sample_eq, ``Finch.cut_sound,
    ``Finch.global_lower, ``Finch.interval_of_certificate,
    ``Finch.lowerCheck, ``Finch.upperCheck,
    ``Finch.digits, ``Finch.digits_U,
    ``Finch.locate_sound, ``Finch.locationCheck,
    ``Finch.sampleCheck, ``Finch.witness_above,
    ``Finch.location_natural, ``Finch.location,
    ``Finch.toothpick_positions, ``Finch.ulam_positions,
    ``Finch.ties₄, ``Finch.ties₈,
    ``Finch.complement, ``Finch.tail_sum,
    ``Finch.first_phase, ``Finch.second_phase]
  let env ← getEnv
  let mut checked : NameSet := {}
  let mut names : Array Name := #[]
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless (`Toothpick).isPrefixOf mod || (`Finch).isPrefixOf mod || (`Dyadic).isPrefixOf mod do continue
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
