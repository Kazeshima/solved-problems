import Lean
import UnitalOrders

/-! Audit transitive axiom dependencies of this project and all imported
theorems in the three sibling packages, including private results. -/
open Lean UnitalOrders

#check UnitalOrders.Lift.first_check
#check UnitalOrders.Lift.second_check
#check UnitalOrders.two_tests
#check UnitalOrders.spectral_support
#check UnitalOrders.unital
#check UnitalOrders.unital_sharpened
#check UnitalOrders.normalize
#check UnitalOrders.Central.all_orders
#check UnitalOrders.Central.bound
#check UnitalOrders.Central.strict
#check UnitalOrders.Central.equality
#check UnitalOrders.Central.determinant
#print axioms UnitalOrders.Lift.first_check
#print axioms UnitalOrders.Lift.second_check
#print axioms UnitalOrders.two_tests
#print axioms UnitalOrders.spectral_support
#print axioms UnitalOrders.unital
#print axioms UnitalOrders.unital_sharpened
#print axioms UnitalOrders.normalize
#print axioms UnitalOrders.Central.all_orders
#print axioms UnitalOrders.Central.bound
#print axioms UnitalOrders.Central.strict
#print axioms UnitalOrders.Central.equality
#print axioms UnitalOrders.Central.determinant

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let env ← getEnv
  let mut names : Array Name := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`UnitalOrders).isPrefixOf mod || (`SingularTrace).isPrefixOf mod || (`MirrorSchur).isPrefixOf mod || (`TraceSchur).isPrefixOf mod then
      for info in data.constants do
        if !info.isUnsafe && !info.isPartial then
          if info matches .axiomInfo _ then throwError "Unexpected project axiom {info.name}"
        if info matches .thmInfo _ then names := names.push info.name
  if names.isEmpty then throwError "No theorems found"
  let (_, s) := ((names.forM CollectAxioms.collect).run env).run {}
  for ax in s.axioms do
    unless allowed.contains ax do
      throwError "Unexpected axiom {ax}"
  logInfo m!"Audited {names.size} theorems in UnitalOrders, SingularTrace and the imported MirrorSchur and TraceSchur modules. Axioms used: {s.axioms}"
