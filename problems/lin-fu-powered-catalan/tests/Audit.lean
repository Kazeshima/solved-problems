import Lean
import PoweredCatalan

/-! Audit all proof dependencies, including private theorems. -/
open Lean PoweredCatalan

#check mem_perms
#check mem_inversions
#check swap_pivot
#check right_flags
#check Weave.decompose
#check Weave.unique
#check history_split
#check permutation_split
#check match_all
#check unroll_image
#check unroll_inj
#check unroll_age
#check unroll_view
#check bad_example
#check incompatible
#check simultaneous
#check conjecture_4_2
#check six_statistics
#check marked_statistics
#print axioms PoweredCatalan.conjecture_4_2
#print axioms PoweredCatalan.six_statistics
#print axioms PoweredCatalan.marked_statistics

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let env ← getEnv
  let mut names : Array Name := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`PoweredCatalan).isPrefixOf mod then
      for info in data.constants do
        if !info.isUnsafe && !info.isPartial then
          if info matches .axiomInfo _ then throwError "Unexpected project axiom {info.name}"
        if info matches .thmInfo _ then names := names.push info.name
  if names.isEmpty then throwError "No theorems found"
  let (_, s) := ((names.forM CollectAxioms.collect).run env).run {}
  for ax in s.axioms do
    unless allowed.contains ax do
      throwError "Unexpected axiom {ax}"
  logInfo m!"Audited {names.size} theorems in PoweredCatalan. Axioms used: {s.axioms}"
