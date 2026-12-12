import Lean
import StableMatching

/-! Inspect the main statements and the transitive axiom footprint of
all public and private theorem declarations in this project's modules.
Reject additional safe axioms in these modules. The Lean compiler also
emits internal unsafe executable declarations for function closures.
These are outside the kernel proof language and reported separately. -/

open Lean StableMatching

#check Market.pointers_step
#check Market.held_step
#check Market.state_count
#check Market.Reach.ready_iff
#check Market.Terminal.event_iff
#check Market.Terminal.no_event_cut_iff
#check Market.doublyPrime_iff
#check lower_frontier
#check attain
#check unrestricted
#check Market.Collision.layer_formula
#check Market.fixed_total_iff
#check Market.sharp_prime
#check minimum_states
#check minimizer_iff
#check proposal_spectrum
#check Forest.realization
#check Forest.input_iff_spare
#check Market.Visiting.optimum
#check Forest.joint_iff

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let env ← getEnv
  let mut checked := 0
  let mut privateCount := 0
  let mut used : List Name := []
  for (name, info) in env.constants do
    if let some idx := env.getModuleIdxFor? name then
      if (`StableMatching).isPrefixOf env.header.moduleNames[idx.toNat]! then
        match info with
        | .thmInfo _ =>
          let axioms ← collectAxioms name
          for ax in axioms do
            unless allowed.contains ax do
              throwError "{name} uses the unexpected axiom {ax}"
            unless used.contains ax do
              used := ax :: used
          checked := checked + 1
          if privateToUserName name != name then
            privateCount := privateCount + 1
        | .axiomInfo _ =>
          unless info.isUnsafe && name.isInternal do
            throwError "Unexpected axiom declaration {name}"
          logInfo m!"Internal unsafe compiler declaration {name}"
        | _ => pure ()
  if checked == 0 || privateCount == 0 then throwError "Project theorem scan failed"
  logInfo m!"Audited {checked} theorems including {privateCount} private. Axioms used: {used}"
