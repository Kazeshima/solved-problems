/- Adapted from problems/mabk-uniform-randomness/review/KernelReplay.lean. -/
import Lean.Replay
import Lean.Util.Path

open Lean

private structure ProjectData where
  visited : NameSet := ∅
  external : NameSet := ∅
  modules : Array (Name × Array ConstantInfo) := #[]
  compilerHelpers : Nat := 0

private partial def gather (moduleName : Name) (data : IO.Ref ProjectData) : IO Unit := do
  if (← data.get).visited.contains moduleName then return
  data.modify fun d => {d with visited := d.visited.insert moduleName}
  let (mod, _) ← readModuleData (← findOLean moduleName)
  for dep in mod.imports do
    if (`TraceSchur).isPrefixOf dep.module then gather dep.module data
    else data.modify fun d => {d with external := d.external.insert dep.module}
  let mut mathematical := #[]
  for ci in mod.constants do
    if ci.isUnsafe || ci.isPartial then
      let name := ci.name.toString
      -- Lean can emit an unsafe executable companion for a structurally
      -- recursive definition, or helpers for compiled lambdas. Their safe
      -- parent is always replayed with the batch.
      let helper := name.endsWith "._unsafe_rec" || (name.splitOn "._elambda_").length > 1
      let companion := helper && mod.constants.any (fun src =>
        src.name == ci.name.getPrefix && !src.isUnsafe && !src.isPartial)
      if !companion && (name.splitOn "._cstage").length < 2 &&
          (name.splitOn "._spec_").length < 2 then
        throw <| IO.userError s!"Non-replayable project declaration {ci.name}"
      data.modify fun d => {d with compilerHelpers := d.compilerHelpers+1}
    else
      if ci matches .axiomInfo _ then throw <| IO.userError s!"Project axiom {ci.name}"
      mathematical := mathematical.push ci
  data.modify fun d => {d with modules := d.modules.push (moduleName,mathematical)}

/-- Use the pinned Lean kernel to check the serialized project declarations
again, starting from an environment containing only external dependencies. -/
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let root := (args.headD "TraceSchur").toName
  let state ← IO.mkRef ({} : ProjectData)
  gather root state
  let d ← state.get
  let imports := d.external.toList.toArray.map fun n => ({module := n} : Import)
  let mut checked ← importModules imports {} 0
  let mut count := 0
  for (moduleName,batch) in d.modules do
    let mut constants : Std.HashMap Name ConstantInfo := ∅
    for ci in batch do
      match checked.toKernelEnv.find? ci.name with
      | none => constants := constants.insert ci.name ci
      | some prev =>
        -- Independent imports can request the very same generated equation.
        -- Require the already checked theorem and its proof to agree exactly.
        match prev, ci with
        | .thmInfo a, .thmInfo b =>
          unless a.levelParams == b.levelParams && a.type == b.type && a.value == b.value do
            throw <| IO.userError s!"Conflicting repeated theorem: {ci.name}"
        | _, _ => throw <| IO.userError s!"Project declaration already in base: {ci.name}"
    let next ← Environment.replay constants checked
    -- Reset the elaborator's per-module table of private names. Preserve precisely
    -- the kernel environment that just checked the preceding module.
    checked := Environment.ofKernelEnv next.toKernelEnv
    for ci in batch do
      if (checked.toKernelEnv.find? ci.name).isNone then throw <| IO.userError s!"Missing replayed declaration: {ci.name}"
    count := count + constants.size
    IO.println s!"{moduleName}: {constants.size} declarations rechecked"
  IO.println s!"Kernel replay succeeded for {count} declarations across {d.visited.size} project modules."
  IO.println s!"Compiler-generated staging helpers outside the logic: {d.compilerHelpers}."
