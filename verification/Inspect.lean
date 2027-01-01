module

import Lean

/-!
Read-only, after the build. Check the complete project module list, then traverse
declarations from the kernel environment, including type and proof dependencies.
No inspection code is imported by either theorem.
-/
open Lean

#eval show CoreM Unit from do
  -- An ordinary module import omits proof bodies of transitive imports.
  -- Read the entire compiled Solution, including private data, at trust level 0.
  let env ← importModules #[{module := `Solution}] {} (trustLevel := 0) (level := .private)
  let kernel := env.toKernelEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let fromProject := fun n : Name =>
    n == `Solution || n == `Paper || n == `Audit || (`STLC).isPrefixOf n
  let mut roots : NameHashSet := {}
  let mut modules : Nat := 0
  let mut theorems : Nat := 0
  for i in [:env.header.moduleNames.size] do
    let modName := env.header.moduleNames[i]!
    if (`Challenge).isPrefixOf modName then throwError "Solution imports the Challenge"
    if !fromProject modName then continue
    modules := modules + 1
    let data := env.header.moduleData[i]!
    let imports := (data.imports.map (·.module)).filter (· != `Init)
    if modName == `Paper && !imports.all ((`Mathlib).isPrefixOf ·) then
      throwError "Unexpected Paper import {imports}"
    let mut count : Nat := 0
    for name in data.constNames do
      let some info := kernel.find? name | throwError "Unknown declaration {name}"
      if info.isAxiom || info.isUnsafe || info.isPartial then
        throwError "Unexpected project declaration {name}"
      if info.isTheorem then count := count + 1
      roots := roots.insert name
    theorems := theorems + count
    IO.println s!"{modName}: {data.constNames.size} declarations, {count} theorem entries, imports {imports}"
  unless modules == 26 do throwError "Unexpected project module count {modules}"
  let main := #[`STLC.theorem_1_1, `STLC.theorem_1_2, `Paper.check11, `Paper.check12,
    `Paper.theorem_1_1, `Paper.theorem_1_2]
  for name in main do
    unless roots.contains name do throwError "Missing {name}"
    let some (.thmInfo _) := kernel.find? name | throwError "Expected a proved theorem {name}"
  for (name, dep) in [(`Paper.theorem_1_1, `Paper.check11), (`Paper.theorem_1_2, `Paper.check12),
      (`Paper.check11, `STLC.theorem_1_1), (`Paper.check12, `STLC.theorem_1_2)] do
    let some (.thmInfo th) := kernel.find? name | throwError "Missing theorem {name}"
    unless th.value.getUsedConstants.contains dep do throwError "{name} does not use {dep}"
    IO.println s!"Proof dependency: {name} uses {dep}"
  IO.println s!"Project: {modules} modules, {roots.size} distinct declarations, {theorems} theorem entries"
  let mut todo := roots.toArray
  let mut seen : NameHashSet := {}
  let mut used : NameHashSet := {}
  while !todo.isEmpty do
    let name := todo.back!
    todo := todo.pop
    if seen.contains name then continue
    seen := seen.insert name
    let some info := kernel.find? name | throwError "Missing transitive dependency {name}"
    if info.isUnsafe || info.isPartial then throwError "Non-kernel dependency {name}"
    if info.isAxiom then
      unless allowed.contains name do throwError "Unexpected dependency {name}"
      used := used.insert name
    for dep in info.getUsedConstantsAsSet do
      if !seen.contains dep then todo := todo.push dep
  IO.println s!"Transitive kernel declarations visited: {seen.size}"
  IO.println s!"Axiom union: {used.toArray.qsort Name.lt}"
  unless allowed.all (used.contains ·) do throwError "Unexpected axiom union"
  IO.println "PASS"
