import Lean.Replay
open Lean

/-- Load only the dependencies into a fresh environment. Read each project
module as data and ask the Lean kernel to check its declarations again. -/
def main (files : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  if files.isEmpty then throw (IO.userError "No project modules supplied")
  let mut imports : Array Import := #[]
  let mut table : Std.HashMap Name ConstantInfo := {}
  let mut skipped : NameSet := {}
  let mut repeated := 0
  let mut generated := 0
  let mut theorems := 0
  for file in files do
    let (m, _) ← readModuleData file
    for i in m.imports do
      if !(`CycleLengths).isPrefixOf i.module && !imports.any (·.module == i.module) then
        imports := imports.push i
    for c in m.constants do
      if c.isUnsafe || c.isPartial then
        if let .thmInfo _ := c then throw (IO.userError s!"Unsafe theorem {c.name}")
        skipped := skipped.insert c.name
        continue
      if let .axiomInfo _ := c then throw (IO.userError s!"Project axiom {c.name}")
      if table.contains c.name then
        repeated := repeated + 1
        if table[c.name]!.type != c.type then throw (IO.userError s!"Ambiguous declaration {c.name}")
      else
        if let .thmInfo _ := c then theorems := theorems + 1
        if !(`CycleLengths).isPrefixOf c.name then generated := generated + 1
        table := table.insert c.name c
  IO.println s!"Read {files.length} project modules, {table.size} distinct constants, {theorems} theorem constants."
  IO.println s!"Outside the project namespace {generated}, repeated entries {repeated}."
  IO.println s!"Skipped {skipped.toList.length} nonlogical compiler constants as in Lean.Environment.replay."
  for (name, ci) in table do
    for dep in ci.getUsedConstantsAsSet do
      if skipped.contains dep then throw (IO.userError s!"Dependency from {name} to skipped constant {dep}")
  let base ← importModules imports {} 0
  if base.header.moduleNames.any ((`CycleLengths).isPrefixOf ·) then
    throw (IO.userError "Unexpected project import")
  for (name, _) in table do
    if base.contains name then throw (IO.userError s!"Already in base environment {name}")
  let checked ← base.replay table
  for (name, _) in table do
    if !checked.contains name then throw (IO.userError s!"Missing replayed constant {name}")
  IO.println s!"Kernel replay passed for {table.size} distinct constants. No project axioms or dependencies on skipped constants."
