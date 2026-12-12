import Lean
import Shared

/-! Audit theorem declarations in this package and both local dependencies. -/

open Lean Hughes.Gap.Shared

#check Protected
#check Clean.protected
#check Clean.from_nodup
#check Clean.from_apart
#check split_step
#check pin
#check marked_swap
#check advance
#check right_descent
#check left_descent
#check degree_exact
#check exact_shifts
#check Protected.predecessor
#check Protected.interval
#check Clean.interval
#check nodup_interval
#check adjacent_bridge
#check adjacent_interpolate
#check realize_left
#check realize_right
#check ideal_interval
#check filter_interval
#check Example.sharp
#check Example.sharp_adjacent
#check short_adjacent

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let env ← getEnv
  let mut own := 0
  let mut checked := 0
  let mut privateCount := 0
  -- Lean.collectAxioms runs this same traversal with an empty state.
  -- Reuse the visited set across roots to inspect each dependency once.
  let mut audit : CollectAxioms.State := {}
  for (name, info) in env.constants do
    if let some idx := env.getModuleIdxFor? name then
      let mod := env.header.moduleNames[idx.toNat]!
      if (`Singleton).isPrefixOf mod || (`NoGap).isPrefixOf mod ||
          (`Shared).isPrefixOf mod then
        match info with
        | .thmInfo _ =>
          audit := (((CollectAxioms.collect name).run env).run audit).2
          for ax in audit.axioms do
            unless allowed.contains ax do
              throwError "{name} uses the unexpected axiom {ax}"
          checked := checked + 1
          if (`Shared).isPrefixOf mod then own := own + 1
          if privateToUserName name != name then
            privateCount := privateCount + 1
        | .axiomInfo _ =>
          unless info.isUnsafe && name.isInternal do
            throwError "Unexpected axiom declaration {name}"
          logInfo m!"Internal unsafe compiler declaration {name}"
        | _ => pure ()
  if own == 0 || own == checked || privateCount == 0 then throwError "Project theorem scan failed"
  logInfo m!"Audited {checked} theorems including {privateCount} private. Of these, {own} in Shared. Axioms used: {audit.axioms}"
