import Lean
import Ising

/-! Audit all proof dependencies, including private theorems. -/
open Lean Ising

#check Data.q_mono
#check Data.q_couplings
#check Data.q_nonneg
#check Data.ratio_nonneg
#check Data.mass
#check Data.LT'_difference
#check Tower.LT'
#check Data.response_expansion
#check Data.LT
#check Data.LocalIntersection
#check Data.LT_local
#check Data.loss_good
#check Data.scaled_response
#check Data.transfer_term
#print axioms Ising.Data.q_mono
#print axioms Ising.Tower.LT'
#print axioms Ising.Data.LT_local

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let env ← getEnv
  let mut names : Array Name := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`Ising).isPrefixOf mod then
      for info in data.constants do
        if info matches .thmInfo _ then names := names.push info.name
  if names.isEmpty then throwError "No theorems found"
  let (_, s) := ((names.forM CollectAxioms.collect).run env).run {}
  for ax in s.axioms do
    unless allowed.contains ax do
      throwError "Unexpected axiom {ax}"
  logInfo m!"Audited {names.size} theorems in Ising. Axioms used: {s.axioms}"
