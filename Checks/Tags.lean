import Checks.AxiomScan
import Checks.Laws
import Lean.Elab.Command

/-!
# Checks.Tags — every flagship classified on three axes

`flagship_tags <name> <layer> <role>` tags one pinned flagship. Layer is one
of `foundation` (the characterization, trust owed, duality/the
representation theorem, locality, adequacy), `calculus` (Term, typing,
soundness, limits, the boundary iff, the language), `eusynoptic` (succinct
enduring certificates: width, compact range, the window schemes and their
costs), `ceiling` (the evidence record's least surface, `seeds_least`, and
what an artifact stands on), `threshold` (the provenance threshold and the
party relied on) or `classes` (admission, the grades, faults); a domain
instance (consistency, equivocation, surety-lite, self-instance, trace)
takes the layer it instantiates. Role is one of `law` (registered in
`Checks.Laws`), `limit` (necessity, impossibility, best-possible), `example`
(a satisfying instance or a realizing counterexample) or `domain` (a result
about a particular domain). "Witness" is reserved for the trusted party
(`Factoring.Owes`'s witness); a satisfying instance or a realizing
counterexample, non-vacuity included, is an example instead. Component is
derived from the module path, never declared.

`#tag_scan` fails the build unless every pinned flagship has exactly one
tag, every tagged name is a pinned flagship, and role `law` and
law-registration (`Checks.Laws.laws`, `.sufficiency`, `.halves`) agree
exactly both ways. It prints, and `Checks.lean` pins, the layer × role ×
component counts, so that a flagship added or moved changes the tally the
build checks.
-/

namespace Checks.Tags

open Lean Elab Command Checks.AxiomScan Checks.Laws

/-- One flagship's tag: its layer and role, as strings (validated against
    the fixed vocabulary at `flagship_tags` time, not by the type). -/
structure Tag where
  name : Name
  layer : String
  role : String
  deriving Inhabited

initialize tagExt : SimplePersistentEnvExtension Tag (Array Tag) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun ass => ass.foldl (· ++ ·) #[]
  }

def tags (env : Environment) : Array Tag := tagExt.getState env

def layers : List String := ["foundation", "calculus", "eusynoptic", "ceiling", "threshold", "classes"]
def roles : List String := ["law", "limit", "example", "domain"]

/-- `flagship_tags <name> <layer> <role>`. -/
syntax (name := flagshipTagsCmd) "flagship_tags " ident ident ident : command

/-- `flagship_tags`'s own elaborator, a plain `def` (not `elab_rules`) so
    the declaration index records an ordinary name. -/
@[command_elab flagshipTagsCmd] def elabFlagshipTags : CommandElab := fun stx => do
  match stx with
  | `(flagship_tags $n:ident $l:ident $r:ident) => do
    let name ← resolveGlobalConstNoOverload n
    let layer := l.getId.toString
    let role := r.getId.toString
    unless layers.contains layer do
      throwErrorAt l s!"flagship_tags: '{layer}' is not a layer"
    unless roles.contains role do
      throwErrorAt r s!"flagship_tags: '{role}' is not a role"
    modifyEnv fun env => tagExt.addEntry env { name, layer, role }
  | _ => throwUnsupportedSyntax

/-- The component: the module a flagship is declared in. -/
def component (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some idx => env.header.moduleNames[idx]!
  | none => n.getRoot

/-- Every declaration `Checks.Laws` registers against a law: the laws'
    own, `sufficiency`'s, and every registered biconditional's. -/
def lawRegisteredNames : Array Name :=
  (laws.push sufficiency).foldl (fun a l => a ++ l.decls) #[] ++ halves.map (·.decl)

/-- `#tag_scan`: every pinned flagship has exactly one tag, every tag names
    a pinned flagship, and role `law` holds exactly of the law-registered
    declarations; prints the layer × role × component counts. -/
elab "#tag_scan" : command => do
  let env ← getEnv
  let flg := flagships env
  let ts := tags env
  for f in flg do
    let n := (ts.filter (·.name == f)).size
    if n == 0 then throwError s!"#tag_scan: {f} has no flagship_tags entry"
    if n > 1 then throwError s!"#tag_scan: {f} has {n} flagship_tags entries"
  for t in ts do
    unless flg.contains t.name do
      throwError s!"#tag_scan: flagship_tags {t.name} does not name a pinned flagship"
  let lawNames := lawRegisteredNames
  for t in ts do
    let isLaw := lawNames.contains t.name
    if isLaw && t.role != "law" then
      throwError s!"#tag_scan: {t.name} is registered in a law but tagged role '{t.role}'"
    if !isLaw && t.role == "law" then
      throwError s!"#tag_scan: {t.name} is tagged role 'law' but is registered in no law"
  let mut counts : Std.HashMap (String × String × Name) Nat := {}
  for t in ts do
    let c := component env t.name
    let k := (t.layer, t.role, c)
    counts := counts.insert k ((counts.getD k 0) + 1)
  let sorted := counts.toList.mergeSort (fun a b => toString a.1 < toString b.1)
  let lines := sorted.map fun ((l, r, c), n) => s!"{l} {r} {c}: {n}"
  logInfo (String.intercalate "\n" lines)

end Checks.Tags
