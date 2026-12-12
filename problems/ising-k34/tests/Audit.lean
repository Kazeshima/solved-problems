import Lean
import StarCover

/-! Audit all proof dependencies, including private theorems. -/
open Lean StarCover

#check poly_base
#check end_price
#check crossing
#check balancing
#check angle_floor
#check phase_bound
#check View.Triangle.mono
#check edge_realization
#check star_triangle
#check cube_pos
#check conditional_ratio
#check Ensemble.center_eq
#check Ensemble.tilted_eq
#check Ensemble.vanish_eq
#check Ensemble.Six.compare
#check Ensemble.uniform_sign
#check layer_sum
#check K34.reduced_factor
#check K34.one_eq
#check K34.one_nonpos
#check K34.strict
#check K34.time_floor
#check K34.response_le
#check K34.profile_le_average
#check K34.explicit_bound
#print axioms StarCover.balancing
#print axioms StarCover.Ensemble.uniform_sign
#print axioms StarCover.K34.one_nonpos
#print axioms StarCover.K34.strict
#print axioms StarCover.K34.explicit_bound

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let env ← getEnv
  let mut names : Array Name := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`StarCover).isPrefixOf mod then
      for info in data.constants do
        if !info.isUnsafe && !info.isPartial then
          if info matches .axiomInfo _ then throwError "Unexpected project axiom {info.name}"
        if info matches .thmInfo _ then names := names.push info.name
  if names.isEmpty then throwError "No theorems found"
  let (_, s) := ((names.forM CollectAxioms.collect).run env).run {}
  for ax in s.axioms do
    unless allowed.contains ax do
      throwError "Unexpected axiom {ax}"
  logInfo m!"Audited {names.size} theorems in StarCover. Axioms used: {s.axioms}"
