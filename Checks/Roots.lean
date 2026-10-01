import Lean.Elab.Command

/-!
# Checks.Roots — the project's libraries, named once

Three scans read "this project's own declarations": the axiom-declaration
check at the end of `Checks.lean`, `#axiom_scan` (`Checks.AxiomScan`) and the
`#rests_on` traversal (`Checks.Laws`). Each decides what is the project's by
a module's root, and each reads the roots from `projectRoots`, here, so no
library can be inside one scan and outside another.

A library left out of `projectRoots` would escape all three scans at once,
silently. `#roots_guard` closes that from the two places a library enters
the build:

* `lakefile.toml`: the `[[lean_lib]]` names and the `defaultTargets` list
  must each be exactly `projectRoots`, as sets;
* the imports of the file that invokes it (`Checks.lean`, which imports
  every library): every imported module's root is in `projectRoots` or in
  `dependencyRoots`, and every root in `projectRoots` has at least one
  imported module, so that a library the scans cannot see fails here rather
  than passing them vacuously.

The same command enforces the trusted base's other boundary: `Core`, `Log`
and `Evidence` (`mathlibFreeRoots`) do not import Mathlib or any package it
brings, directly or through another module. Only `Effective`, the
computable stratum, and `Checks` above it may.

A change that creates or deletes a library therefore changes
`projectRoots`, the lakefile's `[[lean_lib]]` and its `defaultTargets`
together, or the build fails.
-/

namespace Checks.Roots

open Lean Elab Command

/-- This project's libraries: the module roots every scan treats as the
    project's own. -/
def projectRoots : Array Name :=
  #[`Core, `Log, `Effective, `Evidence, `Checks]

/-- The roots of the dependencies an imported module may come from: Lean's
    own, and Mathlib with the packages it brings. -/
def dependencyRoots : Array Name :=
  #[`Init, `Lean, `Std, `Lake, `Mathlib, `Batteries, `Aesop, `Qq, `ProofWidgets, `Plausible,
    `ImportGraph, `LeanSearchClient]

/-- The libraries kept free of Mathlib: none of their modules imports, even
    transitively, a module whose root is a dependency root other than Lean's
    own. -/
def mathlibFreeRoots : Array Name := #[`Core, `Log, `Evidence]

/-- Lean's own roots, which every module may import. -/
def leanRoots : Array Name := #[`Init, `Lean, `Std, `Lake]

/-- The modules of `mathlibFreeRoots` that reach, through their imports, a
    module rooted at a dependency other than Lean's own, each with one such
    module it reaches. -/
def mathlibReached (env : Environment) : Array (Name × Name) := Id.run do
  let names := env.header.moduleNames
  let data := env.header.moduleData
  let idxOf : Std.HashMap Name Nat := names.zipIdx.foldl (fun m (n, i) => m.insert n i) {}
  let foreign (n : Name) : Bool :=
    dependencyRoots.contains n.getRoot && !leanRoots.contains n.getRoot
  -- `reach[i]`: a foreign module reachable from module `i`, if any. Modules
  -- appear after their imports in `moduleNames`, so one pass in order sees
  -- every import already resolved.
  let mut reach : Array (Option Name) := Array.replicate names.size none
  for i in [0:names.size] do
    let mut found : Option Name := none
    for imp in data[i]!.imports do
      if found.isNone then
        if foreign imp.module then found := some imp.module
        else if let some j := idxOf[imp.module]? then
          if let some f := reach[j]! then found := some f
    reach := reach.set! i found
  let mut out := #[]
  for i in [0:names.size] do
    if mathlibFreeRoots.contains names[i]!.getRoot then
      if let some f := reach[i]! then out := out.push (names[i]!, f)
  return out

/-- The double-quoted strings on one line, in order. -/
def quoted (line : String) : Array String :=
  ((line.splitOn "\"").toArray.zipIdx.filter (·.2 % 2 == 1)).map (·.1)

/-- The `[[lean_lib]]` names and the `defaultTargets` entries of a
    `lakefile.toml`. The file is read line by line: a line opening with `[`
    starts a table, a `name = "…"` line inside a `[[lean_lib]]` table names a
    library, and `defaultTargets` is read from its one line. A
    `defaultTargets` array spread over several lines is an error, never a
    partial read. -/
def readLakefile (text : String) : Except String (Array String × Array String) := do
  let mut table := ""
  let mut libs : Array String := #[]
  let mut targets : Option (Array String) := none
  for raw in text.splitOn "\n" do
    let line := raw.trimAscii.toString
    if line.startsWith "[" then
      table := line
    else if table == "[[lean_lib]]" && line.startsWith "name" then
      libs := libs ++ quoted line
    else if table.isEmpty && line.startsWith "defaultTargets" then
      unless line.endsWith "]" do
        throw "defaultTargets must be written on one line"
      targets := some (quoted line)
  match targets with
  | some ts => pure (libs, ts)
  | none => throw "no defaultTargets line before the first table"

/-- `#roots_guard`: `projectRoots` against the lakefile and against the
    imports of the invoking file, as the module documentation states. -/
elab "#roots_guard" : command => do
  let env ← getEnv
  let roots := env.header.moduleNames.map (·.getRoot)
  let stray := roots.filter fun r => !projectRoots.contains r && !dependencyRoots.contains r
  unless stray.isEmpty do
    throwError "roots_guard: imported modules with a root in neither projectRoots nor \
      dependencyRoots: {stray.toList.eraseDups}"
  let reached := mathlibReached env
  unless reached.isEmpty do
    throwError "roots_guard: modules of {mathlibFreeRoots.toList} that import a dependency \
      beyond Lean's own: {reached.toList}"
  let unseen := projectRoots.filter (!roots.contains ·)
  unless unseen.isEmpty do
    throwError "roots_guard: project roots with no module imported here: {unseen.toList}"
  let text ← match ← (IO.FS.readFile "lakefile.toml").toBaseIO with
    | .ok t => pure t
    | .error e => throwError "roots_guard: cannot read lakefile.toml: {e}"
  let (libs, targets) ← match readLakefile text with
    | .ok r => pure r
    | .error msg => throwError "roots_guard: lakefile.toml: {msg}"
  let expected := projectRoots.map toString
  let same (xs : Array String) := xs.all expected.contains && expected.all xs.contains
  unless same libs do
    throwError "roots_guard: lakefile.toml's [[lean_lib]] names {libs.toList} are not \
      projectRoots {expected.toList}"
  unless same targets do
    throwError "roots_guard: lakefile.toml's defaultTargets {targets.toList} are not \
      projectRoots {expected.toList}"
  logInfo "every imported module's root is a project or dependency root, Core, Log and \
    Evidence import no dependency beyond Lean's own, and the lakefile's libraries and \
    default targets are the project roots"

end Checks.Roots
