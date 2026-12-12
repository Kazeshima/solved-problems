import SparseWH
import Lean

/-! Audit all project modules, including generated equation theorems and private lemmas.
The shared traversal follows the pattern in masoumi-trace-schur/tests/Audit.lean. -/

open Lean

#check SparseWH.Achieves
#check SparseWH.Witness.achieves
#check SparseWH.packet_four
#check SparseWH.original_four
#check SparseWH.odd_lower
#check SparseWH.positive
#check SparseWH.even
#check SparseWH.one
#check SparseWH.Qutrit.two
#check SparseWH.from_squares
#check SparseWH.Partitions.witness
#check SparseWH.Cycle.Cert.expand
#check SparseWH.Bow.packed
#check SparseWH.Tri.packed
#check SparseWH.Zig.links
#check SparseWH.Zig.solution
#check SparseWH.three_mod_one
#check SparseWH.three_mod_three
#check SparseWH.three_large
#check SparseWH.Frame.assemble
#check SparseWH.Houses.family
#check SparseWH.Houses.all_orders
#check SparseWH.two_square_orders
#check SparseWH.sharp_square_orders
#check SparseWH.hollow_lower
#check SparseWH.diagonal_lower
#check SparseWH.Five.Family.all_match
#check SparseWH.Five.Family.triple
#check SparseWH.Five.no_two
#check SparseWH.RestrictedRank
#check SparseWH.unrestricted_iff
#check SparseWH.sharp_one
#check SparseWH.sharp_even
#check SparseWH.sharp_three
#check SparseWH.sharp_five
#check SparseWH.sharp_eight
#check SparseWH.Triad.double_row
#check SparseWH.Triad.Loom.solve
#check SparseWH.Triad.Certificate.order15
#check SparseWH.Triad.Certificate.order27
#check SparseWH.Triad.expand
#check SparseWH.Triad.Fabric.loom
#check SparseWH.Triad.all_orders
#check SparseWH.sharp_twelve
#check SparseWH.at_most_three

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let env ← getEnv
  let mut names : Array Name := #[]
  let mut modules := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`SparseWH).isPrefixOf mod || (`WernerHolevo).isPrefixOf mod then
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
  logInfo m!"Audited {names.size} theorem entries across {modules} SparseWH and WernerHolevo modules."
  logInfo m!"Axioms used: {s.axioms}"
