import PauliPeriod
import Lean

/-! Audit all project modules, including generated equation theorems and private lemmas.
The shared traversal follows the pattern in masoumi-trace-schur/tests/Audit.lean. -/

open Lean

#check PauliPeriod.Stage
#check PauliPeriod.Level
#check PauliPeriod.ExactLevel
#check PauliPeriod.Period
#check PauliPeriod.Paulis
#check PauliPeriod.ctrl
#check PauliPeriod.Witness
#check PauliPeriod.Realized
#check PauliPeriod.ProjectivePeriod
#check PauliPeriod.controlled_square
#check PauliPeriod.exact_controlled_square
#check PauliPeriod.sharp_zero
#check PauliPeriod.sharp_one
#check PauliPeriod.period_necessary
#check PauliPeriod.clifford_rule
#check PauliPeriod.period_examples
#check PauliPeriod.scalar_power
#check PauliPeriod.projective_upper
#check PauliPeriod.raw_unbounded
#check PauliPeriod.exact_raw
#check PauliPeriod.Lead.complement
#check PauliPeriod.Drives.last_degree
#check PauliPeriod.Drives.moves
#check PauliPeriod.counter_tick
#check PauliPeriod.pipeline_nonconstant
#check PauliPeriod.belt_nonconstant
#check PauliPeriod.exact_main
#check PauliPeriod.exact_switch
#check PauliPeriod.exact_halves
#check PauliPeriod.Flag.Tri.member
#check PauliPeriod.linear_period
#check PauliPeriod.fixed_two
#check PauliPeriod.fixed_three
#check PauliPeriod.fixed_any
#check PauliPeriod.linear_all
#check PauliPeriod.padded_two
#check PauliPeriod.padded_any
#check PauliPeriod.exact_linear
#check PauliPeriod.exact_two
#check PauliPeriod.exact_any
#check PauliPeriod.unbounded
#check PauliPeriod.hierarchy_action
#check PauliPeriod.probe_power
#check PauliPeriod.ptm_rigid
#check PauliPeriod.ptm_coded
#check PauliPeriod.finite_test
#check PauliPeriod.algebraic_test
#check PauliPeriod.controlled_test
#check PauliPeriod.recover_ctrl
#check PauliPeriod.Hit.encode
#check PauliPeriod.mem_answers
#check PauliPeriod.optimum_spec
#check PauliPeriod.answers_congr
#check PauliPeriod.L_spec
#check PauliPeriod.L_zero
#check PauliPeriod.L_one
#check PauliPeriod.L_clifford
#check PauliPeriod.L_unbounded
#check PauliPeriod.hierarchy_table
#check PauliPeriod.canonical_ptm
#check PauliPeriod.finite_at_level
#check PauliPeriod.mem_periods
#check PauliPeriod.period_spec
#check PauliPeriod.M_spec
#check PauliPeriod.M_phase
#check PauliPeriod.M_counter
#check PauliPeriod.linear_estimate

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let env ← getEnv
  let mut names : Array Name := #[]
  let mut modules := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`PauliPeriod).isPrefixOf mod then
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
  logInfo m!"Audited {names.size} theorem entries across {modules} PauliPeriod modules."
  logInfo m!"Axioms used: {s.axioms}"
