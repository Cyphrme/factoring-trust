import Checks.AxiomScan
import Checks.Roots
import Lean.Elab.Command

/-!
# Checks.Tags — every declaration's rank and role

The development is one object, trust owed, studied at four ranks. Rank is
what varies, the claim being held last, and each rank holds fixed what the
next varies:

* `foundation` — the predicate: the characterization, its collapse and
  legs, and the representation with its faces;
* `given` — the parameters: what the commitment function and the growth
  must be, read off the verdicts at the oracle;
* `maps` — the transport of the three bits: the formers and the calculus,
  the exits, the design, retractions and carrying;
* `structures` — the models: the log, the evidence record and the
  computable stratum, each contributing only what no lower rank gives.

## Rank is derived, never declared

A declaration's rank is its module's, and a module's rank is read off its
path: `Core.Foundation` is `foundation`, `Core.Given` is `given`,
`Core.Maps` is `maps`, and the libraries `Log`, `Evidence` and `Effective`
are `structures`. `Checks` is the build's own tooling and has no rank, and
neither has the root module `Core`, which only maps its modules.

Until the tree is moved to those directories, a module still at its old
path is ranked by its destination (`destinations`): the module it moves to,
or merges into. A module the move splits across two ranks is ranked by its
higher destination, so that the guard reports nothing the split itself
removes; its lower half is checked once it moves. An entry whose module no
longer exists fails `#rank_guard`, so the table empties as the move lands
and is then deleted.

A declaration the move takes out of its module is ranked by its own
destination (`declDestinations`), and so are its auxiliary declarations:
the headline `characterization_cohesive` and `certifiable_iff_det_given_at`
go down from the design to the foundation, the commitment forms
`characterization` and `characterization_given` go to the deployed
instance at the given, and `record_all_least_owed`, `OwesUnder` and
`owesUnder_const_iff` go to the design at the maps; `Binding`,
`cohesive_of_binding` and `cohesive_discrete_iff_binding` go to the given,
where binding is cohesion along equality, and so do the readings of
cohesion at the oracle (`oracle_cohesive_iff`, `cohesive_of_uniform_oracle`,
`binding_of_uniform_snapshot`, `noncohesive_pair_of_failure`) and the
kernel invariant (`snapshot_kernel_necessity`,
`snapshot_eq_iff_kernel_eq`). An entry whose declaration is gone, or
already sits in a module bound for its destination, fails `#rank_guard`
the same way.

## The rank guard

`#rank_guard` reads every declaration of a ranked module, and every
constant its type or value uses: none may sit at a higher rank. On a
violation the build fails, naming each offender as
`D (rank r) uses E (rank r')`. A declaration in a project module that has
no rank fails it too, so no module escapes the guard by sitting outside
the four directories.

## Role is tagged

Every flagship (`Checks.AxiomScan.flagships`) carries exactly one role,
declared by `flagship_role <name> <role>`:

* `theorem` — independent content;
* `corollary` — a one-line reading of a lower-rank result, registered in
  `Checks.Laws` and checked there by `#corollary_check`;
* `realization` — exhibits that a lower-rank value occurs, or that a
  premise is met;
* `necessity` — a necessity witness: shows that a premise cannot be
  dropped, paired with the premise in `Checks.Hypotheses`;
* `domain` — a domain reading: a lower-rank result read at a named domain.

A declaration that is not a flagship has role `lemma`. "Witness" alone is
reserved for the trusted party (`Factoring.Owes`'s witness); a necessity
witness is always named in full.

`#tag_scan` fails the build unless every pinned flagship has exactly one
role and every role names a pinned flagship. It prints, and `Checks.lean`
pins, the rank × role counts, so a flagship added, moved or recast changes
the tally the build checks.
-/

namespace Checks.Tags

open Lean Elab Command Checks.AxiomScan

/-! ## Rank -/

/-- The four ranks, in order. -/
inductive Rank where
  | foundation
  | given
  | maps
  | structures
  deriving DecidableEq, Inhabited, Repr

/-- A rank's place in the order. -/
def Rank.toNat : Rank → Nat
  | .foundation => 0
  | .given => 1
  | .maps => 2
  | .structures => 3

instance : LE Rank := ⟨fun a b => a.toNat ≤ b.toNat⟩
instance (a b : Rank) : Decidable (a ≤ b) :=
  inferInstanceAs (Decidable (a.toNat ≤ b.toNat))

instance : ToString Rank where
  toString
    | .foundation => "foundation"
    | .given => "given"
    | .maps => "maps"
    | .structures => "structures"

/-- The rank a module path names, if it names one. -/
def rankOfPath (m : Name) : Option Rank :=
  match m.components with
  | `Core :: `Foundation :: _ => some .foundation
  | `Core :: `Given :: _ => some .given
  | `Core :: `Maps :: _ => some .maps
  | `Log :: _ | `Evidence :: _ | `Effective :: _ => some .structures
  | _ => none

/-- Each module still at its old path, with the module the move takes it
    to (the build plan's target tree). `Core.Carrying.AtTheLog` splits
    between `Core.Maps.AtTheLog` and `Log.Equivocation`, and is ranked by
    the higher. -/
def destinations : Array (Name × Name) := #[
  (`Core.Verification.Model, `Core.Foundation.Model),
  (`Core.Verification.Characterization, `Core.Foundation.Characterization),
  (`Core.Verification.AtTheLog, `Core.Foundation.AtTheLog),
  (`Core.Owed.Owes, `Core.Foundation.Representation),
  (`Core.Owed.NonCrossing, `Core.Foundation.Representation),
  (`Core.Parameters.Signature, `Core.Given.Signature),
  (`Core.Parameters.Commitment, `Core.Given.Deployed),
  (`Core.Parameters.Erasure, `Core.Given.Erasure),
  (`Core.Parameters.AtTheLog, `Core.Given.AtTheLog),
  (`Core.Operations.Connectives, `Core.Maps.Formers),
  (`Core.Owed.Calculus, `Core.Maps.Calculus),
  (`Core.Owed.Repairs, `Core.Maps.Exits),
  (`Core.Operations.Design, `Core.Maps.Design),
  (`Core.Owed.DesignReduction, `Core.Maps.DesignReduction),
  (`Core.Operations.Reindex, `Core.Maps.Reindex),
  (`Core.Carrying.Conservation, `Core.Maps.Reindex),
  (`Core.Carrying.Image, `Core.Maps.Image),
  (`Core.Operations.AtTheLog, `Core.Maps.AtTheLog),
  (`Core.Owed.AtTheLog, `Core.Maps.AtTheLog),
  (`Core.Carrying.Equivocation, `Log.Equivocation),
  (`Core.Carrying.AtTheLog, `Log.Equivocation)]

/-- Where module `m` belongs: its destination, or itself once moved. -/
def destination (m : Name) : Name :=
  match destinations.find? (·.1 == m) with
  | some (_, d) => d
  | none => m

/-- The rank of module `m`, read off its destination's path. -/
def moduleRank (m : Name) : Option Rank := rankOfPath (destination m)

/-- The module `n` is declared in, if it is imported rather than declared
    in the file being elaborated. -/
def moduleOf (env : Environment) (n : Name) : Option Name :=
  env.getModuleIdxFor? n |>.map (env.header.moduleNames[·]!)

/-- Whether `m` is a module of the mathematical development: a project
    library other than `Checks`. -/
def mathModule (m : Name) : Bool :=
  Checks.Roots.projectRoots.contains m.getRoot && m.getRoot != `Checks

/-- Each declaration the move takes out of its module, with the module it
    goes to: BP10's placements, the design-indexed trust owed with its
    bridge, BP8.4's binding, the given's name for cohesion along equality,
    with its two bridges, and BP2's split of the characterization's module,
    whose readings of cohesion at the oracle go to the given. -/
def declDestinations : Array (Name × Name) := #[
  (`Factoring.characterization_cohesive, `Core.Foundation.Characterization),
  (`Factoring.certifiable_iff_det_given_at, `Core.Foundation.Characterization),
  (`Factoring.characterization, `Core.Given.Deployed),
  (`Factoring.characterization_given, `Core.Given.Deployed),
  (`Factoring.record_all_least_owed, `Core.Maps.Design),
  (`Factoring.OwesUnder, `Core.Maps.Design),
  (`Factoring.owesUnder_const_iff, `Core.Maps.Design),
  (`Factoring.Binding, `Core.Given.Cohesion),
  (`Factoring.cohesive_of_binding, `Core.Given.Cohesion),
  (`Factoring.cohesive_discrete_iff_binding, `Core.Given.Cohesion),
  (`Factoring.cohesive_of_uniform_oracle, `Core.Given.Cohesion),
  (`Factoring.oracle_cohesive_iff, `Core.Given.Cohesion),
  (`Factoring.binding_of_uniform_snapshot, `Core.Given.Cohesion),
  (`Factoring.noncohesive_pair_of_failure, `Core.Given.Cohesion),
  (`Factoring.snapshot_kernel_necessity, `Core.Given.Cohesion),
  (`Factoring.snapshot_eq_iff_kernel_eq, `Core.Given.Cohesion)]

/-- The declaration-level destination of `n`: that of the entry naming it
    or the declaration it is auxiliary to. -/
def declDestination? (n : Name) : Option Name :=
  declDestinations.findSome? fun (d, m) =>
    if d.isPrefixOf n then some m else none

/-- The rank of declaration `n`: its own destination's, else its module's.
    `none` for a declaration outside the development, or in a module with
    no rank. -/
def rankOf (env : Environment) (n : Name) : Option Rank :=
  match moduleOf env n with
  | some m =>
    if !mathModule m then none
    else match declDestination? n with
      | some d => rankOfPath d
      | none => moduleRank m
  | none => none

/-- The rank-guard violations among `decls`, ranked by `rank`: each
    declaration of rank `r` using a constant of rank `r' > r`, and each
    declaration `rank` cannot place (`unranked`). Stated over an arbitrary
    ranking so that `Checks.lean`'s negative test can exercise it. -/
def rankViolations (env : Environment) (rank : Name → Option Rank)
    (decls : Array Name) (unranked : Name → Bool) : Array String := Id.run do
  let mut out := #[]
  for d in decls do
    let some ci := env.find? d | continue
    match rank d with
    | none =>
      if unranked d then out := out.push s!"{d} is in a module with no rank"
    | some r =>
      let used := ci.type.getUsedConstants ++
        (ci.value?.map (·.getUsedConstants)).getD #[]
      for c in used.toList.eraseDups do
        if let some r' := rank c then
          unless r' ≤ r do
            out := out.push s!"{d} (rank {r}) uses {c} (rank {r'})"
  return out

/-- `#rank_guard`: no declaration of the development uses a constant of a
    higher rank, as the module documentation states. -/
elab "#rank_guard" : command => do
  let env ← getEnv
  let mods := env.header.moduleNames
  let mut problems : Array String := #[]
  for (old, _) in destinations do
    unless mods.contains old do
      problems := problems.push
        s!"destinations names {old}, which is no longer a module: delete it"
  for (d, target) in declDestinations do
    if let some m := moduleOf env d then
      if destination m == target then
        problems := problems.push
          s!"declDestinations names {d}, already bound for {target}: delete it"
    else
      problems := problems.push
        s!"declDestinations names {d}, which is not declared: delete it"
  let mut decls : Array Name := #[]
  for (m, i) in mods.zipIdx do
    if mathModule m then
      decls := decls ++ env.header.moduleData[i]!.constNames
  -- The root module `Core` maps its modules and declares nothing; a
  -- declaration anywhere unranked is a violation.
  problems := problems ++ rankViolations env (rankOf env) decls
    (fun d => (moduleOf env d).any mathModule)
  unless problems.isEmpty do
    throwError m!"rank_guard: {problems.size} violation(s):\n\
      {MessageData.joinSep (problems.toList.map toMessageData) "\n"}"
  logInfo "no declaration uses a constant of a higher rank"

/-! ## Role -/

/-- The five roles of a flagship, and `lemma` for every other
    declaration. -/
inductive Role where
  | «theorem»
  | corollary
  | realization
  | necessity
  | domain
  | lemma
  deriving DecidableEq, Inhabited, Repr

instance : ToString Role where
  toString
    | .theorem => "theorem"
    | .corollary => "corollary"
    | .realization => "realization"
    | .necessity => "necessity"
    | .domain => "domain"
    | .lemma => "lemma"

/-- The role a `flagship_role` identifier names; `lemma` is never
    declared. -/
def Role.ofString? : String → Option Role
  | "theorem" => some .theorem
  | "corollary" => some .corollary
  | "realization" => some .realization
  | "necessity" => some .necessity
  | "domain" => some .domain
  | _ => none

/-- One flagship's declared role. -/
structure Tag where
  name : Name
  role : Role
  deriving Inhabited

initialize tagExt : SimplePersistentEnvExtension Tag (Array Tag) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun ass => ass.foldl (· ++ ·) #[]
  }

/-- Every role declared so far. -/
def tags (env : Environment) : Array Tag := tagExt.getState env

/-- The role of `n`: its declared one, or `lemma`. -/
def roleOf (env : Environment) (n : Name) : Role :=
  match (tags env).find? (·.name == n) with
  | some t => t.role
  | none => .lemma

/-- `flagship_role <name> <role>`. -/
syntax (name := flagshipRoleCmd) "flagship_role " ident ident : command

/-- `flagship_role`'s own elaborator, a plain `def` (not `elab_rules`) so
    the declaration index records an ordinary name. -/
@[command_elab flagshipRoleCmd]
def elabFlagshipRole : CommandElab := fun stx => do
  match stx with
  | `(flagship_role $n:ident $r:ident) => do
    let name ← resolveGlobalConstNoOverload n
    let some role := Role.ofString? r.getId.toString
      | throwErrorAt r s!"flagship_role: '{r.getId}' is not a role"
    modifyEnv fun env => tagExt.addEntry env { name, role }
  | _ => throwUnsupportedSyntax

/-- `#tag_scan`: every pinned flagship has exactly one role and every role
    names a pinned flagship; prints the rank × role counts. -/
elab "#tag_scan" : command => do
  let env ← getEnv
  let flg := flagships env
  let ts := tags env
  for f in flg do
    let n := (ts.filter (·.name == f)).size
    if n == 0 then throwError s!"#tag_scan: {f} has no flagship_role entry"
    if n > 1 then throwError s!"#tag_scan: {f} has {n} flagship_role entries"
  for t in ts do
    unless flg.contains t.name do
      throwError
        s!"#tag_scan: flagship_role {t.name} does not name a pinned flagship"
  let mut counts : Std.HashMap String Nat := {}
  for t in ts do
    let r := match rankOf env t.name with
      | some r => toString r
      | none => "unranked"
    let k := s!"{r} {t.role}"
    counts := counts.insert k ((counts.getD k 0) + 1)
  let sorted := counts.toList.mergeSort (fun a b => a.1 < b.1)
  logInfo (String.intercalate "\n" (sorted.map fun (k, n) => s!"{k}: {n}"))

end Checks.Tags
