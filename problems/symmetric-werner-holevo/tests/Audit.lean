import WernerHolevo
import Lean

/-! Audit all project modules, including generated equation theorems and private lemmas.
The shared traversal follows the pattern in masoumi-trace-schur/tests/Audit.lean. -/

open Lean

#check WernerHolevo.channel
#check WernerHolevo.mixture
#check WernerHolevo.Operator
#check WernerHolevo.target
#check WernerHolevo.Uniform
#check WernerHolevo.Good
#check WernerHolevo.Table
#check WernerHolevo.Optimal
#check WernerHolevo.implements_iff
#check WernerHolevo.rank_lower
#check WernerHolevo.reconstruct
#check WernerHolevo.forced_symmetry
#check WernerHolevo.weighted_hs
#check WernerHolevo.hs_orthogonal
#check WernerHolevo.weight_unique
#check WernerHolevo.Packet
#check WernerHolevo.Valid
#check WernerHolevo.Packet.table
#check WernerHolevo.Five.good
#check WernerHolevo.Ports.grow_alloc
#check WernerHolevo.Ports.main_cycle
#check WernerHolevo.Ports.even_cycle
#check WernerHolevo.Loops.last_pack
#check WernerHolevo.Schedule.solve
#check WernerHolevo.Schedule.promote
#check WernerHolevo.SchedulePlus.solve
#check WernerHolevo.Rounds.odd_solutions
#check WernerHolevo.Rounds.even_solution
#check WernerHolevo.Nineteen.solution
#check WernerHolevo.Rounds.plus_solution
#check WernerHolevo.even_order
#check WernerHolevo.odd_large
#check WernerHolevo.Quad.valid
#check WernerHolevo.Quad.no_carry
#check WernerHolevo.Quad.checked_of_fast
#check WernerHolevo.Small.solved3
#check WernerHolevo.Small.solved5
#check WernerHolevo.Small.solved7
#check WernerHolevo.Small.solved9
#check WernerHolevo.Small.solved11
#check WernerHolevo.Small.Root.package
#check WernerHolevo.Small.construct
#check WernerHolevo.optimal
#check WernerHolevo.girard_conjecture
#check WernerHolevo.equality_case

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let env ← getEnv
  let mut names : Array Name := #[]
  let mut modules := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`WernerHolevo).isPrefixOf mod then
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
  logInfo m!"Audited {names.size} theorem entries across {modules} WernerHolevo modules."
  logInfo m!"Axioms used: {s.axioms}"
