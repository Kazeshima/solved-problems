import Transversal
import Lean

open Lean

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``Transversal.achievable, ``Transversal.High.all_twists,
      ``Transversal.same_affine_relations,
      ``Transversal.Full.card, ``Transversal.Fibres.smaller_power,
      ``Transversal.Frame.full, ``Transversal.Realized.reduction,
      ``Transversal.phase_reduction, ``Transversal.Frame.residue_model,
      ``Transversal.Exceptional.impossible, ``Transversal.realized_iff_of_census] do
    let used ← Lean.collectAxioms decl
    for ax in used do
      unless allowed.contains ax do
        throwError m!"disallowed axiom {ax} in {decl}"
    logInfo m!"checked {decl} with {used}"
