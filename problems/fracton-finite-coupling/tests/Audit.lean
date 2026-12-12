import FiniteCoupling
import Lean

/-! Audit all project modules, including generated equation theorems and private lemmas.
The shared traversal follows the pattern in masoumi-trace-schur/tests/Audit.lean. -/

open Lean

#check FiniteCoupling.LocalDerivative.positive
#check FiniteCoupling.doublets
#check FiniteCoupling.Symmetry.quartet
#check FiniteCoupling.Clifford.rigid_scalar
#check FiniteCoupling.Momentum.contract
#check FiniteCoupling.Edges.extract
#check FiniteCoupling.weight_cut
#check FiniteCoupling.Split.count
#check FiniteCoupling.strong
#check FiniteCoupling.active_four
#check FiniteCoupling.wide
#check FiniteCoupling.two
#check FiniteCoupling.Kramers.divisible
#check FiniteCoupling.Exchange.divisible
#check FiniteCoupling.Halves.count
#check FiniteCoupling.IndexOne.count
#check FiniteCoupling.RotatedTest.count
#check FiniteCoupling.Certificate.rounded
#check FiniteCoupling.Certificate.bernstein
#check FiniteCoupling.Certificate.subinterval
#check FiniteCoupling.Certificate.bisect
#check FiniteCoupling.limits
#check FiniteCoupling.finite_width
#check FiniteCoupling.finite_height

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let env ← getEnv
  let mut names : Array Name := #[]
  let mut modules := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`FiniteCoupling).isPrefixOf mod then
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
  logInfo m!"Audited {names.size} theorem entries across {modules} FiniteCoupling modules."
  logInfo m!"Axioms used: {s.axioms}"
