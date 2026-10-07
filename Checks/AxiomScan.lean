import Core
import Effective
import Log
import Evidence
import Checks.Roots
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Lean.Compiler.ExternAttr
import Lean.Compiler.ImplementedByAttr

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
under this project's own libraries (`Checks.Roots.projectRoots`), or has no
recorded module at all
— which means it was declared directly in the file currently being
elaborated, i.e. `Checks.lean` itself invoking `#axiom_scan` at its own end.
Treating that case as foreign would silently exempt the invoking file from
the very check it runs, so it counts as owned instead.

`structure` and `inductive` declarations, their constructors and Lean's
generated recursors carry no value of their own to search, only a type the
kernel already checked — but that is not why leaving them off
`projectDecls` is safe. The reason is that Lean generates a `def` for every
one of their derived operations (`casesOn`, `recOn`, `noConfusion`, each
field projection, `_sizeOf`), and each generated `def`'s own type mentions
whatever the fields or indices mention; `projectDecls` already enumerates
those generated defs directly, the same as any other, so an axiom hiding in
a `structure`'s field type or an `inductive`'s constructor surfaces there —
not by transitive luck, from something else happening to use it. `axiom`
itself is excluded here on purpose: the `run_cmd` at the end of
`Checks.lean` already fails the build on any `axiom` declared in a project
module, and duplicating that check here would just charge every one of its
findings to itself as a "dependency" of nothing.

An `example`, by contrast, is not a declaration this scan — or anything
built from `env.constants` — can see at all: Lean elaborates it
`withoutModifyingEnv`, so whatever it would have added to the environment is
discarded once elaboration finishes, warnings and all diagnostics aside. A
`sorry` inside an `example` therefore never becomes a `sorryAx` dependency
this module can trace; it is caught only by the build's zero-warnings
acceptance bar, via the "declaration uses `sorry`" warning that elaboration
still emits before discarding the declaration itself.

## The flagship pin

`#flagship n` prints `n`'s statement, as `#check @n` does, and its axiom
footprint, as `#print axioms n` does. Under `#guard_msgs` it pins both, so a
hypothesis that moves onto or off a flagship fails the build as surely as a
foreign axiom in its proof. `Checks.lean` pins every flagship this way.
-/

namespace Checks.AxiomScan

open Lean Elab Command

/-- Whether `n` belongs to this project: its module's root is one of
    `Checks.Roots.projectRoots`, or it has no recorded module because it was
    declared directly in the file currently being elaborated (see the module
    doc). -/
def ownedByProject (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx => Checks.Roots.projectRoots.contains env.header.moduleNames[idx]!.getRoot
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

/-- `#axiom_scan`: a fast path first, shared across every declaration
    `projectDecls` names — one pass of `Lean.CollectAxioms.collect` over all
    of them at once, with a single shared `visited` set, rather than the
    (correct, but far more expensive) approach of calling `Lean.collectAxioms`
    fresh per declaration: the same traversal `#print axioms` runs, just not
    re-walked from scratch once per declaration when most of the dependency
    graph is shared between them. `Lean.CollectAxioms.collect` marks a
    constant `visited` before it recurses into it, so this cannot loop on the
    self-referential constants Lean generates for well-founded recursion, the
    same as calling it once per declaration cannot. When the merged axiom set
    the fast pass finds is already within `allowed`, that single fact settles
    the whole scan and `#axiom_scan` says so, without a count: how many
    declarations were scanned moves with every one added or removed —
    including the compiler's own `match_`/`proof_`/`eq_` auxiliaries — so
    printing it here would pin a number nothing in this module's own change
    need touch. Only when the merged set is not within `allowed` does
    `#axiom_scan` fall back to the slower per-declaration pass, exactly so it
    can name which declaration is at fault and with which axiom —
    information the shared, merged pass discards by design. -/
elab "#axiom_scan" : command => do
  let env ← getEnv
  let decls := projectDecls env
  let (_, shared) := ((decls.forM CollectAxioms.collect).run env).run {}
  if shared.axioms.all allowed.contains then
    logInfo "every project declaration uses at most propext, Classical.choice, Quot.sound"
  else
    let mut offenders : Array (Name × Name) := #[]
    for n in decls do
      let axs ← Lean.collectAxioms n
      for a in axs do
        unless allowed.contains a do
          offenders := offenders.push (n, a)
    let lines := offenders.toList.map fun (n, a) => m!"{n} depends on axiom {a}"
    throwError m!"axiom_scan: {offenders.size} project declaration(s) depend on a foreign axiom:\n\
      {MessageData.joinSep lines "\n"}"

/-- The flagship registry: every name `#flagship` has pinned, in the order
    pinned. `Checks.Hypotheses`' `#hypothesis_scan` reads it, so it does not
    need its own duplicated list of what to scan. -/
initialize flagshipExt : SimplePersistentEnvExtension Name (Array Name) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun ass => ass.foldl (· ++ ·) #[]
  }

/-- Every name `#flagship` has pinned so far. -/
def flagships (env : Environment) : Array Name := flagshipExt.getState env

/-- Records `n` in the flagship registry; `#flagship`'s third step. -/
elab "#register_flagship " n:ident : command => do
  let name ← resolveGlobalConstNoOverload n
  modifyEnv fun env => flagshipExt.addEntry env name

/-- `#flagship n`: `n`'s statement and its axiom footprint, as the module
    documentation states, and its name recorded for `#hypothesis_scan`. -/
macro "#flagship " n:ident : command => `(#check @$n
#print axioms $n
#register_flagship $n)

/-! ## The trust-escape scan

A hypothesis the registry cites, or an axiom the scan above forbids, is a
*declared* trust boundary — visible, and so arguable. `opaque`, `@[extern]`
and `@[implemented_by]` instead swap a declaration's own proof term, or its
compiled behavior, for something the kernel never checks against its
stated type; an `unsafe` declaration bypasses the kernel's termination and
positivity checks entirely. Each is a trust escape of a different, unnamed
kind, so the build forbids all four in the mathematical development, the
same way it already forbids a project `axiom`.

The scan excludes `Checks` itself: the build's own metaprograms
(`#rests_on`'s traversal, `#flagship`'s registry) are Lean tooling, not
mathematics, and legitimately use a `partial def` or an `initialize`d
environment extension — both compiled as `opaque` by Lean itself, with no
claim about `Core`, `Log`, `Evidence` or `Effective` riding on either. -/

/-- `#trust_escape_scan`: fails if any declaration of the mathematical
    development (`#axiom_scan`'s `projectDecls`, less `Checks` itself) is
    `opaque`, `unsafe`, or carries `@[extern]` or `@[implemented_by]`. -/
elab "#trust_escape_scan" : command => do
  let env ← getEnv
  let decls := (projectDecls env).filter (·.getRoot != `Checks)
  let mut offenders : Array (Name × String) := #[]
  for n in decls do
    match env.find? n with
    | some (.opaqueInfo _) => offenders := offenders.push (n, "opaque")
    | some (.defnInfo d) =>
      if d.safety matches .unsafe then offenders := offenders.push (n, "unsafe")
    | _ => pure ()
    if (Lean.Compiler.getImplementedBy? env n).isSome then
      offenders := offenders.push (n, "@[implemented_by]")
    if Lean.isExtern env n then
      offenders := offenders.push (n, "@[extern]")
  unless offenders.isEmpty do
    let lines := offenders.toList.map fun (n, k) => m!"{n} is {k}"
    throwError m!"trust_escape_scan: {offenders.size} project declaration(s) escape the kernel's check:\n\
      {MessageData.joinSep lines "\n"}"
  logInfo "no opaque, unsafe, @[extern] or @[implemented_by] declarations anywhere in this project"

end Checks.AxiomScan
