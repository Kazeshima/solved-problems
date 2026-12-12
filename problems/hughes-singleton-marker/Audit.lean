import Marker
import Lean

open Lean

/-!
Check transitive dependencies for every project theorem, including private
and generated ones. Also print individual results for the principal claims.
The command fails if the kernel's axiom collector finds anything beyond
the three declarations used by ordinary classical Lean proofs.
-/

set_option maxHeartbeats 5000000 in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let targets := [
    ``Hughes.Gap.Expansion.mono, ``Hughes.Gap.Expansion.join, ``Hughes.Gap.marked_lower,
    ``Hughes.Gap.Side.pay, ``Hughes.Gap.certify, ``Hughes.Gap.single_side,
    ``Hughes.Gap.triple, ``Hughes.Gap.Missing.necessary, ``Hughes.Gap.Missing.boundary,
    ``Hughes.Gap.below_boundary, ``Hughes.Gap.marker_bound, ``Hughes.Gap.window_of_full,
    ``Hughes.Gap.full_of_window, ``Hughes.Gap.full_iff, ``Hughes.Gap.boundary_witness,
    ``Hughes.Gap.marker_interval, ``Hughes.Gap.base_split, ``Hughes.Gap.FreeFirst.cost,
    ``Hughes.Gap.single_base, ``Hughes.Gap.triple_base, ``Hughes.Gap.Absent.necessary,
    ``Hughes.Gap.Absent.boundary, ``Hughes.Gap.window_witness, ``Hughes.Gap.base_marker_bound,
    ``Hughes.Gap.base_full_iff, ``Hughes.Gap.base_interior, ``Hughes.Gap.edge_witness,
    ``Hughes.Gap.edge_iff, ``Hughes.Gap.exterior, ``Hughes.Gap.base_marker_interval,
    ``Hughes.Gap.either_marker_interval]
  let env ← getEnv
  let mut checked : NameSet := {}
  let mut names : Array Name := #[]
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless (`Marker).isPrefixOf mod || (`NoGap).isPrefixOf mod || (`Singleton).isPrefixOf mod do continue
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
