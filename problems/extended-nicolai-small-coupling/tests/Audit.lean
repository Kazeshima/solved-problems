import SmallCoupling
import Lean

/-! Audit all project modules, including generated equation theorems and private lemmas.
The shared traversal follows the pattern in masoumi-trace-schur/tests/Audit.lean. -/

open Lean

#check SmallCoupling.physical_spec
#check SmallCoupling.Chain.physical_quartic
#check SmallCoupling.Chain.contraction
#check SmallCoupling.Chain.trial
#check SmallCoupling.cell_bounds
#check SmallCoupling.quasi
#check SmallCoupling.perCell_tendsto
#check SmallCoupling.finite_error
#check SmallCoupling.thermo_bounds
#check SmallCoupling.thermo_pos
#check SmallCoupling.thermo_exponent
#check SmallCoupling.finite_exponent
#check SmallCoupling.Chain.no_third
#check SmallCoupling.Chain.expansion_identity
#check SmallCoupling.Chain.residue_inverse
#check SmallCoupling.Chain.finite_coefficient
#check SmallCoupling.Chain.cell_coefficient
#check SmallCoupling.Chain.physical_basis
#check SmallCoupling.Chain.quartic_level
#check SmallCoupling.Chain.quadratic_level
#check SmallCoupling.Chain.separated_level
#check SmallCoupling.Chain.periodic_full
#check SmallCoupling.Chain.residue_classes
#check SmallCoupling.Chain.quartic_count
#check SmallCoupling.Chain.slow_twice
#check SmallCoupling.Chain.quadratic_count
#check SmallCoupling.Graded.weighted_step
#check SmallCoupling.Graded.signed_closed
#check SmallCoupling.Chain.signed_multiplicity
#check SmallCoupling.Chain.exponential
#check SmallCoupling.Chain.four_dvd
#check SmallCoupling.Chain.eventual_fourfold
#check SmallCoupling.Chain.physical_quarter
#check SmallCoupling.Sign.no_root
#check SmallCoupling.Sign.Single.exists_pos
#check SmallCoupling.Sign.Single.unique
#check SmallCoupling.Sign.Single.simple
#check SmallCoupling.Sign.excluded
#check SmallCoupling.Sign.isolated
#check SmallCoupling.constant_below
#check SmallCoupling.crossing

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let env ← getEnv
  let mut names : Array Name := #[]
  let mut modules := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`SmallCoupling).isPrefixOf mod || (`Fracton).isPrefixOf mod then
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
  logInfo m!"Audited {names.size} theorem entries across {modules} SmallCoupling and Fracton modules."
  logInfo m!"Axioms used: {s.axioms}"
