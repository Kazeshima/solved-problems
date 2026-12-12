import NoGap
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
    ``Hughes.Gap.Stalled.shape, ``Hughes.Gap.Shape.all_one, ``Hughes.Gap.stalled_iff,
    ``Hughes.Gap.all_one_iff, ``Hughes.Gap.stabilization, ``Hughes.Gap.two_iff,
    ``Hughes.Gap.no_gap_two, ``Hughes.Gap.through_three,
    ``Hughes.Gap.Weave.upper, ``Hughes.Gap.lower, ``Hughes.Gap.Weave.capacity,
    ``Hughes.Gap.source_bound, ``Hughes.Gap.aligned_witness, ``Hughes.Gap.aligned_interval,
    ``Hughes.Gap.buffer, ``Hughes.Gap.rigid_cuts_iff, ``Hughes.Gap.Same.split, ``Hughes.Gap.slide_transfer,
    ``Hughes.Gap.adjacent_bound, ``Hughes.Gap.apart_interval,
    ``Hughes.Gap.one_common_interval, ``Hughes.Gap.two_runs_interval,
    ``Hughes.Gap.terminal_bound, ``Hughes.Gap.terminal_witness,
    ``Hughes.Gap.terminal_interval, ``Hughes.Gap.initial_interval,
    ``Hughes.Gap.jump_family, ``Hughes.Gap.adjacent_jump,
    ``Hughes.Gap.base_terminal_bound, ``Hughes.Gap.dual_witness,
    ``Hughes.Gap.base_terminal_interval, ``Hughes.Gap.base_initial_interval]
  let env ← getEnv
  let mut checked : NameSet := {}
  let mut names : Array Name := #[]
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless (`NoGap).isPrefixOf mod || (`Singleton).isPrefixOf mod do continue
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
