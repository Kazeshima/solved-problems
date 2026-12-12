import Lean
import SingularTrace

/-! Audit transitive axiom dependencies of this project and all imported
theorems in the two sibling packages, including private results. -/
open Lean SingularTrace

#check SingularTrace.singularValues
#check SingularTrace.singularSum
#check SingularTrace.nuclear_eq
#check SingularTrace.singular_nonneg
#check SingularTrace.attains
#check SingularTrace.gap_nonneg
#check SingularTrace.stability
#check SingularTrace.first_order
#check SingularTrace.equality
#check SingularTrace.matrix_equality
#check SingularTrace.sharp
#check SingularTrace.unrestricted
#check SingularTrace.projections
#check SingularTrace.Coeff.crossing
#check SingularTrace.Obstruction.concrete
#print axioms SingularTrace.expansion_check
#print axioms SingularTrace.gap_nonneg
#print axioms SingularTrace.attains
#print axioms SingularTrace.stability
#print axioms SingularTrace.first_order
#print axioms SingularTrace.equality
#print axioms SingularTrace.matrix_equality
#print axioms SingularTrace.sharp
#print axioms SingularTrace.unrestricted
#print axioms SingularTrace.projections
#print axioms SingularTrace.Obstruction.concrete

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let env ← getEnv
  let mut names : Array Name := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`SingularTrace).isPrefixOf mod || (`MirrorSchur).isPrefixOf mod || (`TraceSchur).isPrefixOf mod then
      for info in data.constants do
        if !info.isUnsafe && !info.isPartial then
          if info matches .axiomInfo _ then throwError "Unexpected project axiom {info.name}"
        if info matches .thmInfo _ then names := names.push info.name
  if names.isEmpty then throwError "No theorems found"
  let (_, s) := ((names.forM CollectAxioms.collect).run env).run {}
  for ax in s.axioms do
    unless allowed.contains ax do
      throwError "Unexpected axiom {ax}"
  logInfo m!"Audited {names.size} theorems in SingularTrace and the imported MirrorSchur and TraceSchur modules. Axioms used: {s.axioms}"
