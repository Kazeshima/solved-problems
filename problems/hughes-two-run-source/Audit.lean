import Transition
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
    ``Hughes.Gap.Transition.Tight.cap, ``Hughes.Gap.Transition.Tight.make,
    ``Hughes.Gap.Transition.guarded, ``Hughes.Gap.Transition.pin,
    ``Hughes.Gap.Transition.tight_exact, ``Hughes.Gap.Transition.guarded_exact,
    ``Hughes.Gap.Transition.interior, ``Hughes.Gap.Transition.transition_slots,
    ``Hughes.Gap.Transition.inside, ``Hughes.Gap.Transition.first_merged,
    ``Hughes.Gap.Transition.room_of_degree, ``Hughes.Gap.Transition.clash,
    ``Hughes.Gap.Transition.locked, ``Hughes.Gap.Transition.edge_degree,
    ``Hughes.Gap.Transition.Tight.double, ``Hughes.Gap.Transition.simple_edge,
    ``Hughes.Gap.Transition.doubled_edge, ``Hughes.Gap.Transition.edge,
    ``Hughes.Gap.Transition.attainable, ``Hughes.Gap.Transition.le_score,
    ``Hughes.Gap.Transition.envelope, ``Hughes.Gap.Transition.highest,
    ``Hughes.Gap.Transition.third_score, ``Hughes.Gap.Transition.third_maximum,
    ``Hughes.Gap.Transition.no_gap, ``Hughes.Gap.inserted_two_run,
    ``Hughes.Gap.base_two_run, ``Hughes.Gap.either_two_run]
  let env ← getEnv
  let mut checked : NameSet := {}
  let mut names : Array Name := #[]
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless (`Transition).isPrefixOf mod || (`Marker).isPrefixOf mod || (`NoGap).isPrefixOf mod || (`Singleton).isPrefixOf mod do continue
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
