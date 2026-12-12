import Lean
import NextMoment

/-! Audit all proof dependencies, including private theorems. -/
open Lean NextMoment

#check Cover.Failed.skeleton
#check Cover.fork_count
#check Cover.extension_cost
#check Cover.split_bound
#check Parameters.drift_pos
#check Cover.removal_mass
#check Cover.aggregate
#check Cover.nextTerm_pos
#check jet_mul
#check Gas.jet_Z
#check Gas.jet_N
#check Cover.mayer
#check Cover.ratio_jet
#check Cover.Model.response
#check Cover.Model.failed
#check Cover.both_failed
#check Cover.survives_iff
#check Cover.double_defect
#check Cover.response_vanish
#check Cover.response_key
#check Cover.response_repeat
#check Cover.First.leading
#check Cover.First.second
#check HighField.linear_basis
#check HighField.Represents.unique
#check HighField.change_variable
#check Cover.q_spec
#check Cover.First.leading_exact
#check Cover.First.next_exact
#check Cover.First.lower_bound
#check Cover.First.ratio_bound
#check Cover.First.strict
#check Cover.dichotomy
#check Cover.through_three
#check Cover.connected_equal_iff
#check Cover.Sparse.compare
#check Cover.Simple.through_four
#check Cover.physical_q
#check Cover.root_skeleton
#check Cover.acyclic_root
#check Cover.no_branch
#check Cover.Cyclic.rest
#check Cover.group_cost
#check Cover.charge_delete
#check Cover.charge_weight
#check Cover.slack_pos
#check Cover.type_strict
#check Cover.refined
#check Cover.q_one
#check Cover.First.mixed
#check Cover.First.sharp
#check Cover.First.twice
#check Cover.GirthGE.gap
#check Cover.GirthGE.equality
#check Cover.GirthGE.centered
#check Cover.second_to_third
#check Cover.Simple.third_to_fourth
#check Cover.unicyclic
#check Shape.connected
#check Shape.girth
#check Shape.girth_exact
#check Shape.first
#check Shape.delta_first
#check Shape.delta_next
#check Shape.Setting.mean
#check Shape.Setting.ratio_le
#check Shape.approach
#check Shape.Realizes
#check Shape.ratios
#check Shape.infimum
#check Cover.prefix_iff
#check Cover.prefix_plus_two
#check Cover.spin_comparison
#print axioms NextMoment.Shape.infimum
#print axioms NextMoment.Cover.spin_comparison
#print axioms NextMoment.Cover.First.mixed
#print axioms NextMoment.Cover.First.sharp
#print axioms NextMoment.Cover.GirthGE.equality
#print axioms NextMoment.Cover.GirthGE.centered
#print axioms NextMoment.Cover.second_to_third
#print axioms NextMoment.Cover.Simple.third_to_fourth
#print axioms NextMoment.Cover.First.next_exact
#print axioms NextMoment.Cover.connected_equal_iff
#print axioms NextMoment.Cover.through_three
#print axioms NextMoment.Cover.Simple.through_four
#print axioms NextMoment.Cover.prefix_iff
#print axioms NextMoment.Cover.prefix_plus_two

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let env ← getEnv
  let mut names : Array Name := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`NextMoment).isPrefixOf mod then
      for info in data.constants do
        if !info.isUnsafe && !info.isPartial then
          if info matches .axiomInfo _ then throwError "Unexpected project axiom {info.name}"
        if info matches .thmInfo _ then names := names.push info.name
  if names.isEmpty then throwError "No theorems found"
  let (_, s) := ((names.forM CollectAxioms.collect).run env).run {}
  for ax in s.axioms do
    unless allowed.contains ax do
      throwError "Unexpected axiom {ax}"
  logInfo m!"Audited {names.size} theorems in NextMoment. Axioms used: {s.axioms}"
