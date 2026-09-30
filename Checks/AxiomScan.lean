import Core
import Effective
import Transport
import Witness
import Ceiling
import Instance
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-!
# Checks.AxiomScan — the project-wide axiom footprint

`Checks.lean`'s per-flagship `#print axioms` guards only see what a named
flagship reaches; a stray axiom in a declaration none of them calls would
pass every one of those guards untouched. This module closes that gap
directly: `#axiom_scan` collects, for **every** `def`, `theorem` and
`opaque` this project declares — not a selection of flagships — the axioms
`Lean.collectAxioms` finds it transitively depends on (the same traversal
`#print axioms` itself runs), and fails the build the moment one falls
outside Lean's own `propext`, `Classical.choice` and `Quot.sound`. A `sorry`
anywhere in the project surfaces this way as `sorryAx`, wherever it sits,
reachable from a flagship or not.

## Scope

`projectDecls` enumerates every `def`/`theorem`/`opaque` whose module falls
under this project's own libraries (`Core`, `Effective`, `Transport`,
`Witness`, `Ceiling`, `Instance`, `Checks`), or has no recorded module at all
— which means it was declared directly in the file currently being
elaborated, i.e. `Checks.lean` itself invoking `#axiom_scan` at its own end.
Treating that case as foreign would silently exempt the invoking file from
the very check it runs, so it counts as owned instead.

`structure`, `inductive`, constructor and recursor declarations carry no
value of their own to search for axioms, only a type; nothing is lost by
leaving them out, since `Lean.collectAxioms`'s traversal follows every
constant a value mentions, so an axiom hiding behind one of those surfaces
regardless the moment anything in `projectDecls` uses it. `axiom` itself is
excluded here on purpose: the `run_cmd` at the end of `Checks.lean` already
fails the build on any `axiom` declared in a project module, and duplicating
that check here would just charge every one of its findings to itself as a
"dependency" of nothing.
-/

namespace Checks.AxiomScan

open Lean Elab Command

/-- This project's own library roots — the module roots `#axiom_scan`
    treats as in scope. -/
def projectRoots : List Name :=
  [`Core, `Effective, `Transport, `Witness, `Ceiling, `Instance, `Checks]

/-- Whether `n` belongs to this project: its module's root is one of
    `projectRoots`, or it has no recorded module because it was declared
    directly in the file currently being elaborated (see the module
    doc). -/
def ownedByProject (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx => projectRoots.contains env.header.moduleNames[idx]!.getRoot
  | none => true

/-- The three axioms this development declares itself free of adding to. -/
def allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Every `def`, `theorem` and `opaque` this project declares (see the
    module doc for why those three kinds are the whole of what needs
    checking). -/
def projectDecls (env : Environment) : Array Name :=
  env.constants.toList.toArray.filterMap fun (n, ci) =>
    match ci with
    | .defnInfo _ | .thmInfo _ | .opaqueInfo _ => if ownedByProject env n then some n else none
    | _ => none

/-- `#axiom_scan`: for every declaration `projectDecls` names, collect the
    axioms it transitively depends on and fail, naming every offending
    declaration and axiom together (not just the first), the moment one
    falls outside `allowed`. On success it reports how many declarations it
    scanned, so a reader sees the coverage rather than taking it on
    faith. -/
elab "#axiom_scan" : command => do
  let env ← getEnv
  let decls := projectDecls env
  let mut offenders : Array (Name × Name) := #[]
  for n in decls do
    let axs ← Lean.collectAxioms n
    for a in axs do
      unless allowed.contains a do
        offenders := offenders.push (n, a)
  if offenders.isEmpty then
    logInfo m!"all {decls.size} project declarations use at most propext, Classical.choice, Quot.sound"
  else
    let lines := offenders.toList.map fun (n, a) => m!"{n} depends on axiom {a}"
    throwError m!"axiom_scan: {offenders.size} project declaration(s) depend on a foreign axiom:\n\
      {MessageData.joinSep lines "\n"}"

end Checks.AxiomScan
