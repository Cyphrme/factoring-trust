import Checks.Roots
import Checks.Tags
import Lean.Elab.Command

/-!
# Checks.CorePath — the headline rests on the foundation, and on it alone

`Checks.lean`'s front matter names the core path: the modules a reviewer
reads to check the headline, the rest of the development refining or
instantiating them. The core path is the foundation, `Core.Foundation`, the
rank whose modules state the characterization and the representation
(`Checks.Tags`). Its headline module is `headline`, which states the
representation theorem and its verdict form; its running example, the log,
is `runningExample`.

`#core_path_guard` computes, from the imports of the file that invokes it,
the import closure of the headline within the project's libraries
(`Checks.Roots.projectRoots`), and fails the build unless

* every module in it is a foundation module, so the headline reaches no
  higher rank;
* the running example imports only foundation modules; and
* every foundation module is in the closure or is the running example, so
  the foundation holds nothing the headline does not rest on.

Modules are placed by `Checks.Tags.destination`, so before the tree is
moved a module still at its old path counts as the module it moves to. The
message it prints when it passes lists the core path in import order, so
the pinned message beside the front matter's paragraph is the list itself.
-/

namespace Checks.CorePath

open Lean Elab Command Checks.Tags

/-- The module that states the representation theorem: the headline. -/
def headline : Name := `Core.Foundation.Representation

/-- The foundation's running example, the log, which reads the
    characterization at the log and is no part of the headline. -/
def runningExample : Name := `Core.Foundation.AtTheLog

/-- The project modules of `env` that the modules `starts` import, directly or
    transitively, with `starts` themselves, in `env`'s import order. -/
def projectClosure (env : Environment) (starts : Array Name) : Array Name :=
    Id.run do
  let names := env.header.moduleNames
  let data := env.header.moduleData
  let idxOf : Std.HashMap Name Nat := names.zipIdx.foldl (fun acc (n, i) => acc.insert n i) {}
  let mut seen : Std.HashSet Nat := {}
  let mut todo : Array Nat := #[]
  for m in starts do
    if let some i := idxOf[m]? then
      seen := seen.insert i
      todo := todo.push i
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
  return names.zipIdx.filterMap fun (n, i) =>
    let own := Checks.Roots.projectRoots.contains n.getRoot
    if seen.contains i && own then some n else none

/-- `#core_path_guard`: the headline's import closure is exactly the
    foundation, the running example aside, as the module documentation
    states. -/
elab "#core_path_guard" : command => do
  let env ← getEnv
  let mods := env.header.moduleNames
  let at_ (d : Name) := mods.filter (destination · == d)
  let heads := at_ headline
  if heads.isEmpty then
    throwError "core_path_guard: no module is, or moves to, {headline}"
  let foundation := mods.filter (moduleRank · == some .foundation)
  let core := projectClosure env heads
  let ex := at_ runningExample
  let place (m : Name) : String :=
    let r := match moduleRank m with
      | some r => toString r
      | none => "no rank"
    if destination m == m then s!"{m} ({r})"
    else s!"{m} (moving to {destination m}, {r})"
  let mut problems : Array String := #[]
  for m in core do
    unless foundation.contains m do
      problems := problems.push s!"the headline's closure holds {place m}"
  for m in projectClosure env ex do
    unless foundation.contains m do
      problems := problems.push
        s!"the running example's closure holds {place m}"
  for m in foundation do
    unless core.contains m || ex.contains m do
      problems := problems.push
        s!"the foundation holds {place m}, outside the headline's closure"
  unless problems.isEmpty do
    let lines := problems.toList.map toMessageData
    throwError m!"core_path_guard:\n{MessageData.joinSep lines "\n"}"
  logInfo m!"the core path, the import closure of {headline}, is {core.toList}"

end Checks.CorePath
