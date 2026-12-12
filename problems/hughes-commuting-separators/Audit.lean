import Separation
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
    ``Hughes.Separation.M.quadratic, ``Hughes.Separation.integral_zero,
    ``Hughes.Separation.M.singular, ``Hughes.Separation.M.coef_minor,
    ``Hughes.Separation.M.trace_rigid, ``Hughes.Separation.encode_inj,
    ``Hughes.Separation.middle_trace, ``Hughes.Separation.two_powers,
    ``Hughes.Separation.unique_power, ``Hughes.Separation.other_exponents,
    ``Hughes.Separation.split_power, ``Hughes.Separation.root_commuting, ``Hughes.Separation.exchange_cases,
    ``Hughes.Separation.minimum.classify, ``Hughes.Separation.commuting_iff,
    ``Hughes.Separation.repair, ``Hughes.Separation.commuting_descent]
  let env ← getEnv
  let mut checked : NameSet := {}
  let mut names : Array Name := #[]
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless (`Separation).isPrefixOf mod || (`Singleton).isPrefixOf mod do continue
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
