import Lean
import SemiBaxter

/-! Audit all proof dependencies, including private theorems. -/
open Lean SemiBaxter

#check SemiBaxter.Trace.factors
#check SemiBaxter.Trace.contains13
#check SemiBaxter.Trace.contains24
#check SemiBaxter.Trace.flip
#check SemiBaxter.Trace.involution
#check SemiBaxter.Trace.flip_perm
#check SemiBaxter.Trace.flip_cross
#check SemiBaxter.Trace.cross_flip
#check SemiBaxter.Trace.conjecture_6_1_2
#print axioms SemiBaxter.Trace.conjecture_6_1_2
#check occurs
#check avoiders
#check extensions
#check recordBits
#check record_weighted
#check joint
#check equidistribution
#check conjecture_6_1_1
#check weighted
#check insert_iff
#check update_correct
#check grow_mem
#check grow_nodup
#check equation
#check equal_walks
#print axioms SemiBaxter.joint
#print axioms SemiBaxter.equidistribution
#print axioms SemiBaxter.conjecture_6_1_1

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let env ← getEnv
  let mut names : Array Name := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`SemiBaxter).isPrefixOf mod then
      for info in data.constants do
        if !info.isUnsafe && !info.isPartial then
          if info matches .axiomInfo _ then throwError "Unexpected project axiom {info.name}"
        if info matches .thmInfo _ then names := names.push info.name
  if names.isEmpty then throwError "No theorems found"
  let (_, s) := ((names.forM CollectAxioms.collect).run env).run {}
  for ax in s.axioms do
    unless allowed.contains ax do
      throwError "Unexpected axiom {ax}"
  logInfo m!"Audited {names.size} theorems in SemiBaxter. Axioms used: {s.axioms}"
