import Core
import Lean.Elab.Command

/-!
# Checks.ListsOnly — the list model stays at the log

`Core` states its results over any growth relation. The list model (records
as lists, growth as extension) is one instance of it, and its statements
belong in the modules named `AtTheLog`, never in the general ones.

`#lists_only` fails the build when a `Core` module whose name does not end
in `AtTheLog`:

* declares a constant whose type or value uses one of `listConstants`
  directly;
* mentions `prefixGrowth` anywhere in its source text. This is the same
  test as the acceptance block's `git grep`, and it also sees an `example`,
  which never enters the environment the first test reads, and a doc that
  names the constant; or
* imports a module whose name ends in `AtTheLog`, so that nothing a general
  module states can rest on the log.

A module `Core.X.Y` is the file `Core/X/Y.lean`, and `Core` itself is
`Core.lean`. The root `Core` imports every module of the library, so it is
the one general module allowed to import an `AtTheLog` module; it declares
nothing.
-/

namespace Checks.ListsOnly

open Lean Elab Command

/-- The list model's own constants: the growth relation and the extension
    order it is built from. -/
def listConstants : Array Name := #[``Factoring.prefixGrowth, ``Factoring.Ext]

/-- The source file of a module, relative to the package root. -/
def sourceFile (m : Name) : System.FilePath :=
  System.mkFilePath (m.components.map toString) |>.addExtension "lean"

/-- A module at the log. -/
def atTheLog (m : Name) : Bool := m matches .str _ "AtTheLog"

/-- Whether the module is one the gate governs at all: under `Core`, and
    not named `AtTheLog`. -/
def governed (m : Name) : Bool :=
  m.getRoot == `Core && !atTheLog m

/-- `#lists_only`: the three tests of the module documentation. -/
elab "#lists_only" : command => do
  let env ← getEnv
  let mods := env.header.moduleNames.filter governed
  let mut problems : Array MessageData := #[]
  for m in mods do
    let text ← match ← (IO.FS.readFile (sourceFile m)).toBaseIO with
      | .ok t => pure t
      | .error e => throwError "lists_only: cannot read {sourceFile m}: {e}"
    if (text.splitOn "prefixGrowth").length > 1 then
      problems := problems.push m!"{sourceFile m} mentions prefixGrowth"
  for (m, d) in env.header.moduleNames.zip env.header.moduleData do
    unless governed m && m != `Core do continue
    for i in d.imports do
      if atTheLog i.module then
        problems := problems.push m!"{m} imports {i.module}"
  for (n, ci) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[idx]!
    unless governed m do continue
    let used := ci.type.getUsedConstants ++ (ci.value?.map (·.getUsedConstants)).getD #[]
    for c in listConstants do
      if used.contains c then
        problems := problems.push m!"{n} (in {m}) uses {c}"
  unless problems.isEmpty do
    throwError m!"lists_only: the list model outside the log:\n{MessageData.joinSep problems.toList "\n"}"
  logInfo "the list model appears only at the log"

end Checks.ListsOnly
