import LocalConvex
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
    ``LocalConvex.ends, ``LocalConvex.peel,
    ``LocalConvex.cards_step, ``LocalConvex.count_le,
    ``LocalConvex.ordinary, ``LocalConvex.B_step,
    ``LocalConvex.B_limit, ``LocalConvex.series_eq,
    ``LocalConvex.P_analytic, ``LocalConvex.P_rec,
    ``LocalConvex.positive_tail, ``LocalConvex.normalized,
    ``LocalConvex.quotient, ``LocalConvex.row_trio,
    ``LocalConvex.changes_local, ``LocalConvex.many_changes,
    ``LocalConvex.boundary_zero, ``LocalConvex.poles,
    ``LocalConvex.quot_iter, ``LocalConvex.ode_continue,
    ``LocalConvex.pole_forces, ``LocalConvex.not_DFinite,
    ``LocalConvex.analytic_obstruction, ``LocalConvex.Represents.deriv,
    ``LocalConvex.formal_to_analytic, ``LocalConvex.descend,
    ``LocalConvex.conjecture_6_1, ``LocalConvex.first_series,
    ``LocalConvex.second_series, ``LocalConvex.intermediate_change,
    ``LocalConvex.distinct_poles, ``LocalConvex.algebraic_real,
    ``LocalConvex.homogeneous_relation, ``LocalConvex.transcendental]
  let env ← getEnv
  let mut checked : NameSet := {}
  let mut names : Array Name := #[]
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless (`LocalConvex).isPrefixOf mod do continue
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
