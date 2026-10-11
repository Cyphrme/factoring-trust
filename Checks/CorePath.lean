import Checks.Roots
import Lean.Elab.Command

/-!
# Checks.CorePath — the modules the headline rests on

`Checks.lean`'s front matter names the core path: the modules a reviewer
reads to check the headline, with the rest of the development refining or
instantiating them. They are the import closure of `coreModule`, the module
that states the representation theorem and its verdict form, taken within the
project's libraries (`Checks.Roots.projectRoots`).

`corePath` names that closure once, in reading order. `#core_path_guard`
computes the closure from the imports of the file that invokes it and fails
the build when it is not `corePath`, as a set, so a module that enters or
leaves the closure changes `corePath` and the paragraph naming it, or the
build fails. The message it prints when it passes lists the modules, so the
pinned message beside the paragraph is the list itself.
-/

namespace Checks.CorePath

open Lean Elab Command

/-- The module whose import closure is the core path. -/
def coreModule : Name := `Core.Owed.NonCrossing

/-- The core path, in reading order. -/
def corePath : Array Name :=
  #[`Core.Verification.Model, `Core.Verification.Characterization, `Core.Operations.Design,
    `Core.Owed.Owes, `Core.Owed.NonCrossing]

/-- The modules of `env` that `m` imports, directly or transitively, with `m`
    itself, keeping those rooted in the project's libraries; `none` when `m`
    is not among `env`'s modules. -/
def projectClosure (env : Environment) (m : Name) : Option (Array Name) := Id.run do
  let names := env.header.moduleNames
  let data := env.header.moduleData
  let idxOf : Std.HashMap Name Nat := names.zipIdx.foldl (fun acc (n, i) => acc.insert n i) {}
  let some start := idxOf[m]? | return none
  let mut seen : Std.HashSet Nat := ({} : Std.HashSet Nat).insert start
  let mut todo : Array Nat := #[start]
  -- An index enters `todo` only when it enters `seen`, so at most
  -- `names.size` indices are ever popped, and the loop's bound is never
  -- what stops it.
  for _ in [0:names.size] do
    let some i := todo.back? | break
    todo := todo.pop
    for imp in data[i]!.imports do
      if let some j := idxOf[imp.module]? then
        unless seen.contains j do
          seen := seen.insert j
          todo := todo.push j
  let mods := seen.toArray.map (names[·]!)
  return some (mods.filter fun n => Checks.Roots.projectRoots.contains n.getRoot)

/-- `#core_path_guard`: the project closure of `coreModule`'s imports is
    exactly `corePath`, as the module documentation states. -/
elab "#core_path_guard" : command => do
  let env ← getEnv
  let some found := projectClosure env coreModule
    | throwError "core_path_guard: {coreModule} is not imported here"
  let extra := found.filter (!corePath.contains ·)
  let missing := corePath.filter (!found.contains ·)
  unless extra.isEmpty && missing.isEmpty do
    throwError "core_path_guard: the import closure of {coreModule} is not corePath: \
      in the closure and not named {extra.toList}; named and not in the closure \
      {missing.toList}"
  logInfo m!"the core path, the import closure of {coreModule}, is {corePath.toList}"

end Checks.CorePath
