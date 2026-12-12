import Lean
import MirrorSchur

/-! Audit transitive axiom dependencies, including private theorems and
the two imported modules of the trace Schur project. -/
open Lean MirrorSchur

#check MirrorSchur.spectrum
#check MirrorSchur.coeff_spectrum
#check MirrorSchur.det_abs_sub
#check MirrorSchur.sandwich
#check MirrorSchur.absolute_spectrum
#check MirrorSchur.cubic
#check MirrorSchur.quadratic
#check MirrorSchur.quadratic_signed
#check MirrorSchur.trace_difference
#check MirrorSchur.order_one
#check MirrorSchur.lower_trace
#check MirrorSchur.lower_trace_strict
#check MirrorSchur.first_range
#check MirrorSchur.first_closure
#check MirrorSchur.second_inclusion
#check MirrorSchur.signed_range
#check MirrorSchur.closed_range
#check MirrorSchur.strict
#check MirrorSchur.Three.witness
#check MirrorSchur.Three.limits
#check MirrorSchur.Four.limits
#check MirrorSchur.Four.negative
#check MirrorSchur.Two.negative
#check MirrorSchur.both
#check MirrorSchur.reach
#check MirrorSchur.approximation
#check MirrorSchur.real_mem_closure
#check MirrorSchur.sharp
#check MirrorSchur.sharp_negative
#check MirrorSchur.sharp_abs
#check MirrorSchur.counterexample
#print axioms MirrorSchur.order_one
#print axioms MirrorSchur.first_range
#print axioms MirrorSchur.second_inclusion
#print axioms MirrorSchur.signed_range
#print axioms MirrorSchur.closed_range
#print axioms MirrorSchur.strict
#print axioms MirrorSchur.quadratic
#print axioms MirrorSchur.absolute_spectrum
#print axioms MirrorSchur.sharp
#print axioms MirrorSchur.sharp_negative
#print axioms MirrorSchur.sharp_abs
#print axioms MirrorSchur.counterexample
#print axioms MirrorSchur.Three.witness

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let env ← getEnv
  let mut names : Array Name := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`MirrorSchur).isPrefixOf mod || (`TraceSchur).isPrefixOf mod then
      for info in data.constants do
        if !info.isUnsafe && !info.isPartial then
          if info matches .axiomInfo _ then throwError "Unexpected project axiom {info.name}"
        if info matches .thmInfo _ then names := names.push info.name
  if names.isEmpty then throwError "No theorems found"
  let (_, s) := ((names.forM CollectAxioms.collect).run env).run {}
  for ax in s.axioms do
    unless allowed.contains ax do
      throwError "Unexpected axiom {ax}"
  logInfo m!"Audited {names.size} theorems in MirrorSchur and the imported TraceSchur modules. Axioms used: {s.axioms}"
