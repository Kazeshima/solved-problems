import Lean
import DegreeSpectrum

/-!
Run from the project directory with `lake env lean Audit.lean`.
Check the transitive axiom dependencies of every theorem in the
project modules, and print the precise statements of the main results.
-/

open Lean DegreeSpectrum

#check singleton_spectrum
#check classification
#check finite_classification
#check finite_homogeneous
#check above_gap_min_length
#check arbitrary_profile
#check Example.finite_erasure
#check Example.unique_degree_three
#check Example.gap
#check Example.plateau

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let env ← getEnv
  let mut names : Array Name := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`DegreeSpectrum).isPrefixOf mod then
      for info in data.constants do
        if info matches .thmInfo _ then names := names.push info.name
  if names.isEmpty then throwError "No theorems found"
  -- The traversal from Lean.collectAxioms, sharing the visited set over all roots.
  let (_, s) := ((names.forM CollectAxioms.collect).run env).run {}
  for ax in s.axioms do
    unless allowed.contains ax do
      throwError "The project depends on the unexpected axiom {ax}"
  logInfo m!"Audited {names.size} theorems in DegreeSpectrum. Axioms used: {s.axioms}"
