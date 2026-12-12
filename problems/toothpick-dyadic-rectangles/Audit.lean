import Dyadic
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
    ``Sieve.original, ``Sieve.bounds,
    ``Sieve.axisX, ``Sieve.axisY,
    ``Sieve.Base.split, ``Sieve.Base.double,
    ``Sieve.dyadic, ``Sieve.face_geom,
    ``Sieve.Face.unique, ``Sieve.Face.persist,
    ``Sieve.Power.row, ``Sieve.Power.column,
    ``Sieve.Power.rowH, ``Sieve.Power.columnV,
    ``Sieve.Power.rowV, ``Sieve.Power.columnH,
    ``Sieve.Base.wallH, ``Sieve.Base.wallV,
    ``Sieve.Power.cutRight, ``Sieve.Power.cutLowerRight,
    ``Sieve.Power.cutLeft, ``Sieve.Power.cutDown,
    ``Sieve.chart_face, ``Sieve.part_face,
    ``Sieve.zone_cover, ``Sieve.locate_size,
    ``Sieve.locate_spec, ``Sieve.tile_cover,
    ``Sieve.tile_distinct, ``Sieve.locate_inj,
    ``Sieve.tile_exact, ``Sieve.dyadic_exact,
    ``Sieve.Face.at_dyadic, ``Sieve.rectangles,
    ``Sieve.words_card, ``Sieve.cross_size,
    ``Sieve.cross_disjoint, ``Sieve.cross_partition,
    ``Sieve.level_count, ``Sieve.cluster_count,
    ``Sieve.pol, ``Sieve.birth,
    ``Sieve.thick_release, ``Sieve.thin_release,
    ``Sieve.spectrum, ``Sieve.possible,
    ``Sieve.Split.turn_iff, ``Sieve.corner_iff,
    ``Sieve.Debut.chart, ``Sieve.first_part,
    ``Sieve.first_locate, ``Sieve.chronology,
    ``Sieve.clock_consistent]
  let env ← getEnv
  let mut checked : NameSet := {}
  let mut names : Array Name := #[]
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless (`Toothpick).isPrefixOf mod || (`Dyadic).isPrefixOf mod do continue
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
