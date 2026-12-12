import Rhombus
import Lean

open Lean

/-!
Check transitive dependencies for every project theorem, including private
and generated ones. Also print individual results for the principal claims.
The command fails if the kernel's axiom collector finds anything beyond
the three declarations used by ordinary classical mathlib proofs.
-/

set_option maxHeartbeats 5000000 in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let targets := [
    ``Rhombus.card_cores, ``Rhombus.count_formula,
    ``Rhombus.labelled_recurrence, ``Rhombus.recurrence,
    ``Rhombus.all_columns, ``Rhombus.reduced_columns, ``Rhombus.first_column, ``Rhombus.first_column_shift,
    ``Rhombus.mem_uniqueValues, ``Rhombus.even_formula, ``Rhombus.even_bisection,
    ``Rhombus.Corona.mem_words, ``Rhombus.Corona.card_words,
    ``Rhombus.Corona.card_pals, ``Rhombus.Corona.patch_count,
    ``Rhombus.Corona.total_formula, ``Rhombus.Corona.congruence,
    ``Rhombus.Corona.column_recurrence, ``Rhombus.Corona.orbit_formula,
    ``Rhombus.Corona.four_one, ``Rhombus.Corona.orbit_recurrence,
    ``Rhombus.Corona.closed_counts, ``Rhombus.Corona.patch_recurrence,
    ``Rhombus.Corona.patch_congruence, ``Rhombus.Corona.four_one_fixed]
  let env ← getEnv
  let mut checked : NameSet := {}
  let mut names : Array Name := #[]
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless (`Rhombus).isPrefixOf mod do continue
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
