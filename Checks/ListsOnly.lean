import Core
import Lean.Elab.Command

/-!
# Checks.ListsOnly — the list model stays at the log

`Core` states its results over any growth relation. The list model (records
as lists, growth as extension) is one instance of it, and its statements
belong in the modules named `AtTheLog`, never in the general ones. This
module enforces that as a ratchet.

`#lists_only` fails the build when a `Core` module whose name does not end
in `AtTheLog`, and which is not in `allowlist`:

* declares a constant whose type or value uses one of `listConstants`
  directly; or
* mentions `prefixGrowth` anywhere in its source text. This is the same
  test as the acceptance block's `git grep`, and it also sees an `example`,
  which never enters the environment the first test reads.

The allowlist is the set of `Core` modules that mention the list model
today. It only shrinks: `#lists_only` also fails when an allowlisted module
no longer exists or no longer mentions `prefixGrowth`, so a module cleaned
of the list model leaves the list in the same commit. A module `Core.X.Y` is
the file `Core/X/Y.lean`, and `Core` itself is `Core.lean`.
-/

namespace Checks.ListsOnly

open Lean Elab Command

/-- The list model's own constants: the growth relation and the extension
    order it is built from. -/
def listConstants : Array Name := #[``Factoring.prefixGrowth, ``Factoring.Ext]

/-- The `Core` modules still allowed to use the list model. -/
def allowlist : Array Name :=
  #[`Core, `Core.CollisionExtraction, `Core.Commitment, `Core.Corollaries, `Core.Factoring,
    `Core.Growth, `Core.Model, `Core.Schemes]

/-- The source file of a module, relative to the package root. -/
def sourceFile (m : Name) : System.FilePath :=
  System.mkFilePath (m.components.map toString) |>.addExtension "lean"

/-- Whether the module is one the gate governs at all: under `Core`, and
    not named `AtTheLog`. -/
def governed (m : Name) : Bool :=
  m.getRoot == `Core && !(m matches .str _ "AtTheLog")

/-- `#lists_only`: the two tests and the ratchet of the module
    documentation. -/
elab "#lists_only" : command => do
  let env ← getEnv
  let mods := env.header.moduleNames.filter governed
  let mentions (m : Name) : CommandElabM Bool := do
    let text ← match ← (IO.FS.readFile (sourceFile m)).toBaseIO with
      | .ok t => pure t
      | .error e => throwError "lists_only: cannot read {sourceFile m}: {e}"
    pure ((text.splitOn "prefixGrowth").length > 1)
  let mut problems : Array MessageData := #[]
  for m in allowlist do
    if !mods.contains m then
      problems := problems.push m!"allowlisted module {m} is not imported"
    else if !(← mentions m) then
      problems := problems.push m!"allowlisted module {m} no longer mentions prefixGrowth: \
        remove it from the allowlist"
  for m in mods do
    if !allowlist.contains m && (← mentions m) then
      problems := problems.push m!"{sourceFile m} mentions prefixGrowth"
  for (n, ci) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[idx]!
    unless governed m && !allowlist.contains m do continue
    let used := ci.type.getUsedConstants ++ (ci.value?.map (·.getUsedConstants)).getD #[]
    for c in listConstants do
      if used.contains c then
        problems := problems.push m!"{n} (in {m}) uses {c}"
  unless problems.isEmpty do
    throwError m!"lists_only: the list model outside the log:\n{MessageData.joinSep problems.toList "\n"}"
  logInfo "the list model appears only in allowlisted Core modules and at the log"

end Checks.ListsOnly
