import Lean
import LastEntry

/-! Audit all proof dependencies, including private theorems. -/
open Lean PoweredCatalan LastEntry

#check mem_perms
#check mem_inversions
#check no120_spec
#check mem_vinc
#check conv_assoc
#check leibniz
#check cuts_law
#check Rules.transfer
#check change_row
#check perm_table
#check tally_closed
#check fixed_mass
#check four_statistics
#check drops_card
#check end_recur
#check full_transport
#check value_statistics
#check proposition_3_4
#check conjecture_4_3
#print axioms LastEntry.four_statistics
#print axioms LastEntry.value_statistics
#print axioms LastEntry.proposition_3_4
#print axioms LastEntry.conjecture_4_3

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let env ← getEnv
  let mut names : Array Name := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`PoweredCatalan).isPrefixOf mod || (`LastEntry).isPrefixOf mod then
      for info in data.constants do
        if !info.isUnsafe && !info.isPartial then
          if info matches .axiomInfo _ then throwError "Unexpected project axiom {info.name}"
        if info matches .thmInfo _ then names := names.push info.name
  if names.isEmpty then throwError "No theorems found"
  let (_, s) := ((names.forM CollectAxioms.collect).run env).run {}
  for ax in s.axioms do
    unless allowed.contains ax do
      throwError "Unexpected axiom {ax}"
  logInfo m!"Audited {names.size} theorems in PoweredCatalan and LastEntry. Axioms used: {s.axioms}"
