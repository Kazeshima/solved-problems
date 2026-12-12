import Transversal
import Lean

/-! Audit all project modules, including generated equation theorems and private lemmas.
The shared traversal follows the pattern in masoumi-trace-schur/tests/Audit.lean. -/

open Lean

#check Transversal.achievable
#check Transversal.High.all_twists
#check Transversal.DiagonalBasis.finite_order
#check Transversal.Exceptional.no_eigenbasis
#check Transversal.realized_iff_of_census
#check Transversal.eigenbasis_iff_of_census

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let env ← getEnv
  let mut names : Array Name := #[]
  let mut modules := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`Transversal).isPrefixOf mod then
      modules := modules + 1
      for info in data.constants do
        -- Lean serializes some unsafe compiler specializations as axiomInfo.
        -- Safe axioms are forbidden even when no theorem refers to them.
        if !info.isUnsafe && !info.isPartial then
          if info matches .axiomInfo _ then throwError "Unexpected project axiom {info.name}"
        if info matches .thmInfo _ then names := names.push info.name
  if names.isEmpty then throwError "No project theorems found"
  let (_, s) := ((names.forM CollectAxioms.collect).run env).run {}
  for ax in s.axioms do
    unless allowed.contains ax do
      throwError "Unexpected axiom {ax} in project theorems"
  logInfo m!"Audited {names.size} theorem entries across {modules} Transversal modules."
  logInfo m!"Axioms used: {s.axioms}"
