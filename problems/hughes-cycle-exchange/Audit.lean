import Lean
import Cycle

/-! Audit theorem declarations in this package and both local dependencies. -/

open Lean Hughes.Cycle

#check Near.augment
#check Near.tight
#check descent
#check Coherent.minimum_iff
#check Coherent.exchange
#check Triple.exact
#check Only.direct
#check three_active
#check direct_small
#check Reads.exchange
#check Reads.direct
#check From.exchange
#check PartialBijection.extend
#check Reversible.streams
#check Reversible.exchange
#check Reversible.direct
#check Reversible.interval
#check Wheel.exchange
#check Wheel.interval
#check Obstruction.reduce
#check counterexample_factor
#check Hereditary.interval
#check private_interval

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
          (`Cycle).isPrefixOf mod then
        match info with
        | .thmInfo _ =>
          audit := (((CollectAxioms.collect name).run env).run audit).2
          for ax in audit.axioms do
            unless allowed.contains ax do
              throwError "{name} uses the unexpected axiom {ax}"
          checked := checked + 1
          if (`Cycle).isPrefixOf mod then own := own + 1
          if privateToUserName name != name then
            privateCount := privateCount + 1
        | .axiomInfo _ =>
          unless info.isUnsafe && name.isInternal do
            throwError "Unexpected axiom declaration {name}"
          logInfo m!"Internal unsafe compiler declaration {name}"
        | _ => pure ()
  if own == 0 || own == checked || privateCount == 0 then throwError "Project theorem scan failed"
  logInfo m!"Audited {checked} theorems including {privateCount} private. Of these, {own} in Cycle. Axioms used: {audit.axioms}"
