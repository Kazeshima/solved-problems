import Lean
import TraceSchur

/-! Audit the advertised results and all project theorems, including private lemmas. -/
open Lean TraceSchur

#check masoumi_conjecture_two
#check schur_nonneg
#check schur_two
#check schur_sharp
#check equal_pair
#check energy_shift
#check Suranyi.counterexample
#check Suranyi.eight_exact
#check Higher.fixed_counterexample

#print axioms TraceSchur.masoumi_conjecture_two
#print axioms TraceSchur.schur_sharp
#print axioms TraceSchur.Suranyi.counterexample
#print axioms TraceSchur.Higher.fixed_counterexample

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let env ← getEnv
  let mut names : Array Name := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`TraceSchur).isPrefixOf mod then
      for info in data.constants do
        if info matches .thmInfo _ then names := names.push info.name
  if names.isEmpty then throwError "No theorems found"
  -- The traversal from Lean.collectAxioms, sharing the visited set over all roots.
  let (_, s) := ((names.forM CollectAxioms.collect).run env).run {}
  for ax in s.axioms do
    unless allowed.contains ax do
      throwError "The project depends on the unexpected axiom {ax}"
  logInfo m!"Audited {names.size} theorems in TraceSchur. Axioms used: {s.axioms}"
