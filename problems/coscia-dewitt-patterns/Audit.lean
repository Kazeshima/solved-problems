import ConvexPatterns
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
    ``ConvexPatterns.universal, ``ConvexPatterns.size_formula,
    ``ConvexPatterns.no_classical_obstruction, ``ConvexPatterns.host_perm,
    ``ConvexPatterns.host_good, ``ConvexPatterns.host_order,
    ``ConvexPatterns.shortest_length, ``ConvexPatterns.shortest_iff,
    ``ConvexPatterns.shortest_card, ``ConvexPatterns.forced,
    ``ConvexPatterns.basis_iff, ``ConvexPatterns.basis_subset,
    ``ConvexPatterns.basis_unbounded, ``ConvexPatterns.basis_infinite,
    ``ConvexPatterns.exact_infinite, ``ConvexPatterns.steep_minimal,
    ``ConvexPatterns.returnLow_minimal, ``ConvexPatterns.gap,
    ``ConvexPatterns.rising_occurs, ``ConvexPatterns.rising_bad,
    ``ConvexPatterns.no_consecutive_description, ``ConvexPatterns.slope_guard,
    ``ConvexPatterns.upper_slope, ``ConvexPatterns.lower_slope,
    ``ConvexPatterns.symbol_strict, ``ConvexPatterns.encode_inj,
    ``ConvexPatterns.count_bound, ``ConvexPatterns.central_bound,
    ``ConvexPatterns.subexponential, ``ConvexPatterns.eventual_count,
    ``ConvexPatterns.limsup_bound, ``ConvexPatterns.ready_mul,
    ``ConvexPatterns.lower_bound, ``ConvexPatterns.liminf_bound]
  let env ← getEnv
  let mut checked : NameSet := {}
  let mut names : Array Name := #[]
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless (`ConvexPatterns).isPrefixOf mod || mod == `LocalConvex.Shape do continue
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
