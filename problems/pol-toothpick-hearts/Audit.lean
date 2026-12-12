import Toothpick
import Lean

open Lean

/-!
Check transitive dependencies for every project theorem, including private
and generated ones. Also print individual results for the principal claims.
The command fails if the kernel's axiom collector finds anything beyond
the three declarations used by ordinary classical Lean proofs.
-/

set_option maxHeartbeats 10000000 in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let targets := [
    ``Toothpick.ordinary_eq, ``Toothpick.speed,
    ``Toothpick.corner_path, ``Toothpick.diag,
    ``Toothpick.gate_passage, ``Toothpick.column_passage,
    ``Toothpick.q_reflect, ``Toothpick.folding,
    ``Toothpick.q_formula, ``Toothpick.johnston_eq,
    ``Toothpick.heart_swap, ``Toothpick.seam_no_heart,
    ``Toothpick.left_inputs, ``Toothpick.down_input,
    ``Toothpick.no_wall_right, ``Toothpick.left_iff,
    ``Toothpick.right_iff, ``Toothpick.up_iff,
    ``Toothpick.down_iff, ``Toothpick.local_iff,
    ``Toothpick.toFrame_spec, ``Toothpick.toHeart_spec,
    ``Toothpick.rectangle_iff, ``Toothpick.faces_eq,
    ``Toothpick.anchor_iff, ``Toothpick.site_iff,
    ``Toothpick.cell_count, ``Toothpick.rectangles_finite,
    ``Toothpick.cells_finite, ``Toothpick.faces_finite,
    ``Toothpick.forward_spec, ``Toothpick.backward_spec,
    ``Toothpick.pol_shift, ``Toothpick.pol,
    ``Toothpick.pol_johnston]
  let env ← getEnv
  let mut checked : NameSet := {}
  let mut names : Array Name := #[]
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless (`Toothpick).isPrefixOf mod do continue
    let mut count := 0
    for ci in env.header.moduleData[i]!.constants do
      if let .thmInfo info := ci then
        let decl := info.name
        names := names.push decl
        if targets.contains decl then
          let used ← Lean.collectAxioms decl
          for ax in used do
            unless allowed.contains ax do
              throwError m!"disallowed axiom {ax} in {decl}"
          logInfo m!"checked {decl} with {used}"
        checked := checked.insert decl
        count := count + 1
    logInfo m!"{mod} ({count} theorem declarations)"
  for decl in targets do
    unless checked.contains decl do
      throwError m!"missing audited theorem {decl}"
  -- Same traversal as Lean.collectAxioms, sharing the visited set over all roots.
  let (_, state) := ((names.forM Lean.CollectAxioms.collect).run env).run {}
  for ax in state.axioms do
    unless allowed.contains ax do
      throwError m!"disallowed axiom {ax} in project theorem dependencies"
  logInfo m!"All transitive axioms: {state.axioms}"
  logInfo m!"{names.size} theorem declarations passed, including {targets.length} principal claims"
