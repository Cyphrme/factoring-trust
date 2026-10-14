import Core
import Log
import Effective
import Evidence
import Checks.Roots
import Checks.Tags
import Lean.Elab.Command
import Lean.Meta.Match.MatcherInfo
import Lean.Elab.App

/-!
# Checks.Laws — the laws, their ranks, and what each rests on

The paper states a system of fourteen laws, each a machine-checked theorem,
at the rank its statement holds fixed (`Checks.Tags`), and says of each
which other laws it is built from and whether it is a corollary of a result
it names. This module makes those three columns checkable: a registry names
each law's rank, the declarations that state it and what it is a corollary
of; `#rests_on` computes, from the proof terms, which laws each law's proof
uses; `#rank_check` fails when a law rests on a higher rank; and
`#corollary_check` fails when a registered corollary is not a reading of
what it names. `Checks.lean` pins their output with `#guard_msgs`.

## The registry

* `laws` lists the laws by rank, each with its rank, the declarations that
  state it, and `corollaryOf`, the results it is a corollary of (empty for a
  law that is independent content).
* `corollaries` lists the corollaries that are not laws, each with what it
  is a corollary of. They are kept apart so that the law count stays at
  fourteen.
* `sufficiency` is the characterization's sufficiency, at the foundation:
  the constructions that build a scheme for a claim meeting the conditions,
  the deployed verifier's anchor construction over a commitment and the
  pullback verifier over a commitment function
  (`Factoring.verifiable_of_pullback`). A law can rest on it, but it is not
  itself a row.
* `halves` lists the biconditionals that state the characterization: the
  model's own over a commitment (`Factoring.characterization`), its
  computable instance (`Effective.characterization`), the list model's forms
  at the oracle (`Log.characterization_oracle`,
  `Log.endurance_iff_monotone`), and the general forms at the oracle with
  the context hidden, two of `non_crossing`'s lines
  (`Factoring.non_crossing_hidden_oracle_G` along the growth,
  `Factoring.non_crossing_hidden_oracle_eq` along equality), the snapshot
  leg (`Factoring.snapshot`), and the other equality lines, which restate
  it at their setting (`Factoring.non_crossing_hidden_S_eq`,
  `Factoring.non_crossing_recorded_S_eq`,
  `Factoring.non_crossing_recorded_oracle_eq`). Each is charged by the half
  a proof uses, and each half charges the nodes its own proof reaches, with
  Determination wherever the statement asserts certifiability, since
  certifiability entails determination (`Factoring.Certifiable.determined`).
  The characterization over a commitment is Write-once moved across the
  commitment, so its necessity half, and that of each reading proved
  through it, charges Write-once; the sufficiency half (`Iff.mpr`) charges
  `sufficiency`. Over a commitment function cohesive along the growth, the
  characterization is `Factoring.characterization_cohesive`, in certifiable
  form `Factoring.verifiable_iff_certifiable_monotone`, proved through the
  collapse, `Factoring.verifiable_iff_pullback`; the oracle line along the
  growth is proved the same way, and so is the snapshot leg, the certifiable
  form at the discrete growth. Their necessity halves read the legs off
  the verifier (`Verifiable.certifiable`, `Verifiable.monotone`, and at the
  oracle `Verifiable.determined`) and charge those laws, not Write-once;
  their sufficiency halves build the pullback verifier and charge
  `sufficiency`. One more biconditional is registered, not a form of the
  characterization: `Factoring.oracle_certifiable_iff`, certifiability at
  the oracle as determination. Its `Iff.mp` reads a certifiable claim as
  determined and charges Determination; its `Iff.mpr` builds a checker for
  a determined one and charges nothing.

Every name is resolved when a gate runs, not when this module elaborates:
the registry is written against the target development, and a name it
holds that is not declared yet is *pending*. Every gate that reads a
pending name fails the build, naming it, so a declaration that is renamed,
removed or not yet stated fails the build all the same.

## Two candidates, not registered

Two results have a law's shape and are recorded here without a row: the
repair theorem, that a failed condition is repaired in two ways or is trust
owed (`Factoring.repair_determination`, `Factoring.repair_monotone`,
`Factoring.repair_certifiable`); and that certifiability has no best repair
from either side at the computable stratum
(`Effective.NoBestRepair.no_least_above`,
`Effective.NoBestRepair.no_greatest_below`).

## What `#rests_on` computes

The dependence it reports is CONTENT dependence: what a proof actually uses,
not every constant its term mentions. Following every constant would charge a
proof that uses one half of a biconditional with the other half as well.

For one law `L`, the command traverses the value of each declaration in
`L.decls`, and at each constant `c` in the term:

1. if `c` is a declaration of another law, or of `sufficiency`, it charges
   that law and is not entered; if `c` is a declaration of `L` itself, it
   charges nothing and is not entered;
2. otherwise, if `c` is registered in `halves`, it is not entered: applied
   through `Iff.mp` it charges the entry's `mp` list, through `Iff.mpr` its
   `mpr` list, and used any other way both lists (a variable a `let` or
   `have` binds to `c`'s application is charged the same way at each use);
3. otherwise, if `c` is declared in a module of this project (a root in
   `Checks.Roots.projectRoots`), its value is traversed in turn, once per law;
4. otherwise (Lean's core library, Mathlib and other dependencies) it charges
   nothing and is not entered.

The arguments of every application are traversed, including those passed to
a registered biconditional.

A declaration may sit in at most one row, `sufficiency` included: the
traversal charges the first row it finds, so a second row would be charged by
nothing. `#rests_on` fails when any declaration is in two.

Its output is one `info` message, one line per law in the order of `laws`:

    <law>: <node>, <node>, …

where the nodes are the laws and `sufficiency` that `<law>` rests on, without
repetition, in the order of `laws` followed by `sufficiency`, and `—` stands
in place of the list when the law rests on nothing.

## What `#rank_check` checks

Two things, each failing the build with the offender named:

* **the rank is the code's**: a law's rank is the least rank
  (`Checks.Tags.rankOf`) among its declarations. A law is stated at its rank
  and may be read again at a higher one (Composition at the log and at the
  computable stratum), never below it;
* **nothing rests on a higher rank**: every node `#rests_on` computes for a
  law has a rank no higher than the law's, `sufficiency` counting as the
  foundation.

`#rank_guard` (`Checks.Tags`) checks the same order declaration by
declaration; `#rank_check` checks it on the registry the paper prints.

## What `#corollary_check` checks

A corollary is a one-line reading of a lower-rank result. For a law, its
corollary declarations are those of its declarations whose proofs name some
entry of its `corollaryOf`; every entry of `corollaries` is one. The check
fails the build, naming the offender, unless:

* **it names what it reads**: each `corollaryOf` entry of a law is named
  directly in the proof of one of its declarations, and each of an entry of
  `corollaries` in the proof of its declaration. "Directly" counts the
  proof term and its own auxiliary declarations (its matchers and
  abstracted proofs), never what those name in turn;
* **it reaches only what it names**: every node `#rests_on` charges to the
  corollary (to a law, all its declarations; to an entry of `corollaries`,
  its declaration) is charged through its `corollaryOf`. A name there that
  states a law charges that law; a registered biconditional charges both
  its halves; any other name charges what `#rests_on` finds in its proof.
  An unregistered helper the corollary also uses, such as a determinacy
  lemma, is entered without charging, so it passes; a law edge it would
  carry in fails the build as `C charges N, which its corollaryOf does not
  reach`. Containment, not equality, is the check: a corollary that reads
  only one half of a registered biconditional charges only that half;
* **it does no induction of its own**: neither the proof term nor its own
  auxiliary declarations names a recursor or case analysis
  (`rec`, `recOn`, `casesOn`, `brecOn`, `binductionOn`, `below`) of a
  recursive inductive type, an eliminator over one (a declaration tagged
  `elab_as_elim` with a motive over a recursive type, as the `induction`
  tactic's `Nat.recAux` and `Nat.strongRecOn` are), or well-founded
  recursion (`WellFounded.fix`). Taking apart a non-recursive type, a
  conjunction, an existential, a disjunction, an equation or a structure,
  is reading, and is allowed: the planned one-line proofs destructure
  their hypotheses;
* **its role says so**: every flagship whose role is `corollary`
  (`Checks.Tags`) is a corollary declaration, and every corollary
  declaration is a flagship whose role is `corollary`.

Its output, when it passes, is one fixed line; the corollaries themselves
are pinned by their `flagship_role` lines in `Checks.lean`.
-/

namespace Checks.Laws

open Lean Checks.Tags

/-- A node of the laws table: its name, as the paper prints it, its rank,
    the declarations that state it, and the results it is a corollary of. -/
structure Law where
  /-- The name the paper gives it. -/
  name : String
  /-- The rank its statement holds fixed. -/
  rank : Rank
  /-- The declarations that state it. -/
  decls : Array Name
  /-- The results it is a corollary of; empty for independent content. -/
  corollaryOf : Array Name := #[]

/-- A corollary that is not a law: the declaration, and what it is a
    corollary of. -/
structure Corollary where
  /-- The declaration. -/
  decl : Name
  /-- The results it reads. -/
  corollaryOf : Array Name

/-- A registered biconditional, charged by the half a proof
    uses: `mp` names the laws its necessity half charges, `mpr` those its
    sufficiency half charges. -/
structure Halves where
  /-- The biconditional. -/
  decl : Name
  /-- Charged when the proof uses `Iff.mp` of it. -/
  mp : Array String
  /-- Charged when the proof uses `Iff.mpr` of it. -/
  mpr : Array String

/-- The characterization's sufficiency: the soundness of the verifier the
    converse builds, which the snapshot leg reuses at the discrete growth, and
    the packaged anchor construction; over a bare commitment function, the
    pullback verifier (`Factoring.verifiable_of_pullback`). -/
def sufficiency : Law where
  name := "the characterization's sufficiency"
  rank := .foundation
  decls := #[`Factoring.enduringVerifier_sound, `Log.endurance_construction,
    `Factoring.verifiable_of_pullback]

/-- The laws, by rank, with the declarations that state each and what each
    is a corollary of. -/
def laws : Array Law := #[
  -- foundation
  { name := "Determination", rank := .foundation
    decls := #[`Factoring.Verifiable.determined,
      `Factoring.Certifiable.determined] },
  { name := "Certifiability", rank := .foundation
    decls := #[`Factoring.Verifiable.certifiable] },
  { name := "Endurance", rank := .foundation
    decls := #[`Factoring.Verifiable.monotone] },
  -- the collapse at the identity commitment function
  { name := "Write-once", rank := .foundation
    decls := #[`Factoring.writeOnce_iff, `Factoring.writeOnce_sorts_admission,
      `Factoring.kept_iff]
    corollaryOf := #[`Factoring.verifiable_iff_pullback] },
  -- the given
  { name := "Incompressibility", rank := .given
    decls := #[`Factoring.binding_of_uniform_snapshot,
      `Factoring.prefix_commitment_binds,
      `Factoring.cohesive_discrete_iff_binding,
      `Factoring.prefix_cohesive_iff_binding]
    corollaryOf := #[`Factoring.snapshot_kernel_necessity] },
  { name := "Erasure", rank := .given
    decls := #[`Factoring.presence_endures_iff_erases_nothing,
      `Factoring.positive_presence_monotone]
    corollaryOf := #[`Factoring.non_crossing_hidden_oracle_G,
      `Factoring.enduring_le_iff_star_le] },
  -- maps
  { name := "Refutation", rank := .maps
    decls := #[`Factoring.refuted_verifiable, `Factoring.asOfStar_verifiable]
    corollaryOf := #[`Factoring.non_crossing_hidden_oracle_G,
      `Factoring.positive_presence_monotone] },
  { name := "Composition", rank := .maps
    decls := #[`Factoring.no_exact_rule, `Factoring.and_det_summary_injective,
      `Factoring.and_mono_summary_injective,
      `Factoring.or_det_summary_injective, `Factoring.exact_not_rule,
      `Effective.Profiles.sound_rules_below,
      `Log.Calculus.no_exact_profile_rule] },
  { name := "Least owed", rank := .maps
    decls := #[`Factoring.record_all_least_owed] },
  { name := "Conservation", rank := .maps
    decls := #[`Factoring.conservation_determined_iff,
      `Factoring.conservation_monotone_iff,
      `Factoring.conservation_certifiable_iff] },
  { name := "Image", rank := .maps
    decls := #[`Factoring.forced_of_readsLift,
      `Factoring.enduringScheme_imageSound_iff] },
  -- structures
  { name := "Grounding", rank := .structures
    decls := #[`Evidence.seed_mem_openSurface, `Evidence.seeds_least,
      `Evidence.attainable_iff] },
  { name := "Boundary", rank := .structures
    decls := #[`Log.Boundary.representation, `Log.BoundaryIff.boundary_iff] },
  { name := "Equivocation", rank := .structures
    decls := #[`Factoring.oneView_agreement_no_scheme,
      `Factoring.divergence_enduring, `Factoring.agreement_snapshot,
      `Factoring.no_enduring_scheme_for_view_consistency]
    corollaryOf := #[`Factoring.determination_face, `Factoring.growth_face,
      `Factoring.non_crossing_hidden_oracle_eq,
      `Factoring.non_crossing_hidden_oracle_G,
      `Factoring.prefix_cohesive_iff_binding] }
]

/-- The corollaries that are not laws, each with what it reads. -/
def corollaries : Array Corollary := #[
  { decl := `Effective.Necessity.parameters_exactly
    corollaryOf := #[`Effective.Profiles.each_parameter_moves,
      `Factoring.verdictAt_commitment_invariant] },
  { decl := `Evidence.closed_fixed_verifiable
    corollaryOf := #[`Factoring.non_crossing_hidden_oracle_G] },
  { decl := `Factoring.monotone_of_local_emission
    corollaryOf := #[`Factoring.Verifiable.monotone] },
  { decl := `Evidence.standsOnSeeds_verifiable
    corollaryOf := #[`Factoring.verifiable_iff_certifiable_monotone,
      `Log.Calculus.full_endures] },
  { decl := `Evidence.standsOnSeeds_enduring
    corollaryOf := #[`Factoring.non_crossing_hidden_oracle_G] },
  { decl := `Effective.verifiable_iff_isOpen
    corollaryOf := #[`Factoring.non_crossing_hidden_oracle_G] },
  { decl := `Evidence.admission_kept
    corollaryOf := #[`Factoring.kept_iff] },
  { decl := `Evidence.bounded_admission_kept
    corollaryOf := #[`Evidence.admission_kept] },
  { decl := `Factoring.enduring_eq_iff_star_eq
    corollaryOf := #[`Factoring.enduring_le_iff_star_le] },
  { decl := `Factoring.verdictAt_forced
    corollaryOf := #[`Factoring.owes_iff_only_fails] },
  { decl := `Effective.Profiles.verdicts_complete
    corollaryOf := #[`Factoring.verdict_laws_iff_image] },
  { decl := `Effective.Profiles.no_exact_profile_rule
    corollaryOf := #[`Log.Calculus.no_exact_profile_rule] },
  { decl := `Factoring.no_uniform_soundness_over_bool
    corollaryOf := #[`Factoring.binding_of_uniform_snapshot] },
  { decl := `Factoring.no_uniform_soundness_finite
    corollaryOf := #[`Factoring.binding_of_uniform_snapshot] },
  { decl := `Factoring.verdictAt_localOn
    corollaryOf := #[`Factoring.verdictAt_iff_each_only] },
  { decl := `Log.determination_gate
    corollaryOf := #[`Factoring.Verifiable.determined] },
  { decl := `Log.Calculus.full_endures
    corollaryOf := #[`Factoring.Term.sound,
      `Factoring.certifiable_iff_det_given_at] },
  { decl := `Effective.NormalForm.log_cert_mono_eq_once
    corollaryOf := #[`Factoring.cert_mono_eq_once] },
  { decl := `Effective.NormalForm.incl_cert_mono_eq_once
    corollaryOf := #[`Factoring.cert_mono_eq_once] },
  { decl := `Factoring.verdictAt_local
    corollaryOf := #[`Factoring.verdictAt_iff_each_only] },
  { decl := `Effective.Language.typing_least_eq
    corollaryOf := #[`Effective.Language.typing_least] }
]

/-- The characterization's biconditionals, at the model and at its instances,
    and certifiability at the oracle, with the laws each half charges. -/
def halves : Array Halves :=
  let admission := #["Determination", "Write-once"]
  let suff := #[sufficiency.name]
  let legs := #["Determination", "Certifiability", "Endurance"]
  #[{ decl := `Factoring.characterization, mp := admission, mpr := suff },
    { decl := `Log.characterization_oracle, mp := admission, mpr := suff },
    { decl := `Log.endurance_iff_monotone, mp := #["Write-once"], mpr := suff },
    -- The characterization over a commitment function, cohesive along
    -- the growth, and the collapse it is proved through.
    -- Necessity reads certifiability and monotonicity off the verifier
    -- (`Verifiable.certifiable`, `Verifiable.monotone`); sufficiency builds
    -- the pullback verifier (`verifiable_of_pullback`).
    { decl := `Factoring.verifiable_iff_pullback,
      mp := #["Determination", "Endurance"], mpr := suff },
    { decl := `Factoring.verifiable_iff_certifiable_monotone,
      mp := legs, mpr := suff },
    { decl := `Factoring.characterization_cohesive, mp := legs, mpr := suff },
    -- The snapshot leg is the certifiable form at the discrete growth, so
    -- its halves charge as that form's do.
    { decl := `Factoring.snapshot, mp := legs, mpr := suff },
    -- At the oracle the necessity half reads determination and
    -- monotonicity off the verifier directly (`Verifiable.determined`,
    -- `Verifiable.monotone`).
    { decl := `Factoring.non_crossing_hidden_oracle_G,
      mp := #["Determination", "Endurance"], mpr := suff },
    { decl := `Factoring.non_crossing_hidden_oracle_eq,
      mp := #["Determination"], mpr := suff },
    -- The other equality lines restate `snapshot` at their setting, so they
    -- charge as it does; at the recorded oracle every claim verifies, so the
    -- necessity half there asserts nothing and charges nothing.
    { decl := `Factoring.non_crossing_hidden_S_eq,
      mp := legs, mpr := suff },
    { decl := `Factoring.non_crossing_recorded_S_eq,
      mp := legs, mpr := suff },
    { decl := `Factoring.non_crossing_recorded_oracle_eq,
      mp := #[], mpr := suff },
    { decl := `Effective.characterization, mp := admission, mpr := suff },
    -- At the oracle certifiability is determination: reading a certifiable
    -- claim as determined uses `Certifiable.determined`, building a checker
    -- for a determined one uses nothing.
    { decl := `Factoring.oracle_certifiable_iff,
      mp := #["Determination"], mpr := #[] }]

/-! ## Pending names -/

/-- The names among `ns` that are not declared: the registry's pending
    entries. -/
def pendingIn (env : Environment) (ns : Array Name) : Array Name :=
  (ns.filter (!env.contains ·)).toList.eraseDups.toArray

/-- Fail, naming every pending entry among `ns`, if there is one. -/
def requireDeclared (gate : String) (ns : Array Name) :
    Elab.Command.CommandElabM Unit := do
  let p := pendingIn (← getEnv) ns
  unless p.isEmpty do
    throwError "{gate}: the registry names {p.size} declaration(s) \
      not declared yet (pending): {p.toList}"

/-- Every declaration a law, `sufficiency` or a biconditional registers. -/
def rowNames : Array Name :=
  (laws.push sufficiency).foldl (fun a l => a ++ l.decls) #[] ++
    halves.map (·.decl)

/-! ## The traversal -/

/-- What a constant is to the traversal of one law's proofs. -/
inductive Role where
  /-- A declaration of the law being traversed: charges nothing. -/
  | own
  /-- A declaration of another node: charges that node. -/
  | node (name : String)
  /-- A registered biconditional: charged by the half used. -/
  | halves (h : Halves)
  /-- A project declaration outside the registry: its value is traversed. -/
  | enter
  /-- Anything else: charges nothing. -/
  | leaf

/-- The role of `c` in the traversal of `law`, by the first rule of the module
    documentation that applies. -/
def role (env : Environment) (law : Law) (c : Name) : Role := Id.run do
  if law.decls.contains c then return .own
  for n in laws.push sufficiency do
    if n.decls.contains c then return .node n.name
  if let some h := halves.find? (·.decl == c) then return .halves h
  match env.getModuleIdxFor? c with
  | some idx =>
    if Checks.Roots.projectRoots.contains env.header.moduleNames[idx]!.getRoot then .enter
    else .leaf
  | none => .leaf

/-- The traversal state: the nodes charged, the project declarations already
    entered, and the closed subterms already visited. -/
structure Walk where
  charged : Array String := #[]
  entered : NameSet := {}
  seen : Std.HashSet Expr := {}

/-- Charge each of `ns`. -/
def charge (ns : Array String) : StateM Walk Unit :=
  modify fun w =>
    { w with charged := ns.foldl (fun a n => if a.contains n then a else a.push n) w.charged }

/-- The registered biconditional `x` is, with the arguments it is applied to:
    a registered constant at the head, or a variable bound to one by a `let`
    or `have` (`ctx` holds, innermost first, what each bound variable is). -/
def halvesAt (env : Environment) (law : Law) (ctx : List (Option Halves)) (x : Expr) :
    Option (Halves × Array Expr) :=
  match x.getAppFn with
  | .const c _ => match role env law c with
    | .halves h => some (h, x.getAppArgs)
    | _ => none
  | .bvar i => ctx[i]?.bind id |>.map (·, x.getAppArgs)
  | _ => none

/-- Traverse `e`, whose loose bound variables `ctx` describes, innermost first:
    `some h` for a variable a `let` or `have` binds to the registered
    biconditional `h`, `none` otherwise. Such a variable applied through
    `Iff.mp` or `Iff.mpr` is charged as the biconditional itself would be. -/
partial def visit (env : Environment) (law : Law) (ctx : List (Option Halves)) (e : Expr) :
    StateM Walk Unit := do
  let closed := !e.hasLooseBVars
  if closed then
    if (← get).seen.contains e then return
    modify fun w => { w with seen := w.seen.insert e }
  let go := visit env law ctx
  -- A value bound by `let` or `have` (both elaborate to `letE`): a registered
  -- biconditional is charged at each use of the variable, so only its
  -- arguments are traversed here.
  let bind (v : Expr) : StateM Walk (Option Halves) := do
    match halvesAt env law ctx v with
    | some (h, args) => args.forM go; pure (some h)
    | none => go v; pure none
  match e with
  | .bvar i => if let some (some h) := ctx[i]? then charge (h.mp ++ h.mpr)
  | .const c _ => visitConst c
  | .app .. =>
    let args := e.getAppArgs
    match e.getAppFn with
    | .const ``Iff.mp _ | .const ``Iff.mpr _ =>
      if h : 2 < args.size then
        match halvesAt env law ctx args[2] with
        | some (hv, inner) =>
          charge (if e.isAppOf ``Iff.mp then hv.mp else hv.mpr)
          inner.forM go
          (args.eraseIdx 2).forM go
        | none => args.forM go
      else args.forM go
    | f => go f; args.forM go
  | .lam _ t b _ | .forallE _ t b _ => go t; visit env law (none :: ctx) b
  | .letE _ t v b _ =>
    go t
    let hv ← bind v
    visit env law (hv :: ctx) b
  | .mdata _ x => go x
  | .proj _ _ x => go x
  | _ => pure ()
where
  /-- A constant used other than through `Iff.mp` or `Iff.mpr`. -/
  visitConst (c : Name) : StateM Walk Unit := do
    match role env law c with
    | .own | .leaf => pure ()
    | .node n => charge #[n]
    | .halves h => charge (h.mp ++ h.mpr)
    | .enter =>
      if (← get).entered.contains c then return
      modify fun w => { w with entered := w.entered.insert c }
      if let some v := (env.find? c).bind (·.value?) then visit env law [] v

/-- The nodes `law`'s proofs rest on, in the order of `laws` then
    `sufficiency`. A declaration of `law` with no value to read is an error,
    never an empty contribution. -/
def restsOn (env : Environment) (law : Law) : Except String (Array String) := do
  let values ← law.decls.mapM fun d =>
    match (env.find? d).bind (·.value?) with
    | some v => pure v
    | none => throw s!"{law.name}: {d} has no proof term to read"
  let charged := ((values.forM (visit env law [])).run {}).2.charged
  pure (((laws.push sufficiency).map (·.name)).filter charged.contains)

open Elab Command in
/-- `#rests_on` prints, for each law in `laws`, the laws it rests on, as the
    module documentation specifies. It first checks the `halves` table against
    the proofs: every node an entry's halves charge, other than Determination,
    must be reached by the traversal of that biconditional's own proof, or the
    command fails. Determination is exempt because it is charged by rule, from
    the statement's Certifiability through `Factoring.Certifiable.determined`,
    not from a use in the proof. -/
elab "#rests_on" : command => do
  requireDeclared "#rests_on" rowNames
  let known := (laws.push sufficiency).map (·.name)
  -- `role` charges the first row a declaration is in, so a declaration in two
  -- rows would charge only one of them, silently.
  let rows := (laws.push sufficiency).toList
  for (row, i) in rows.zipIdx do
    for other in rows.drop (i + 1) do
      for d in row.decls do
        if other.decls.contains d then
          throwError "#rests_on: {d} is registered under both {row.name} and {other.name}"
  for h in halves do
    for n in h.mp ++ h.mpr do
      unless known.contains n do
        throwError "#rests_on: {h.decl} charges {n}, which is not a registered node"
  let env ← getEnv
  -- A declared half is only as good as the proof behind it: each node it
  -- charges must be one the biconditional's own proof reaches. Determination
  -- is exempt, charged by rule wherever Certifiability is
  -- (`Factoring.Certifiable.determined`).
  for h in halves do
    let own : Law :=
      { name := toString h.decl, rank := .foundation, decls := #[h.decl] }
    let reached ← match restsOn env own with
      | .ok nodes => pure nodes
      | .error msg => throwError "#rests_on: {msg}"
    for n in h.mp ++ h.mpr do
      unless n == "Determination" || reached.contains n do
        throwError "#rests_on: {h.decl} is registered to charge {n}, which its proof does not reach"
  let lines ← laws.mapM fun law => do
    let nodes ← match restsOn env law with
      | .ok nodes => pure nodes
      | .error msg => throwError "#rests_on: {msg}"
    let list := if nodes.isEmpty then "—" else ", ".intercalate nodes.toList
    pure s!"{law.name}: {list}"
  logInfo (String.intercalate "\n" lines.toList)

/-! ## The rank check -/

/-- The least rank among `decls`, as `rank` places them; `none` when it
    places none of them. -/
def leastRank (rank : Name → Option Rank) (decls : Array Name) : Option Rank :=
  decls.foldl (fun acc d => match acc, rank d with
    | some a, some b => some (if a ≤ b then a else b)
    | a, none => a
    | none, b => b) none

/-- The rank-check violations of `nodes` (laws, `sufficiency` among them),
    given the edges `restsOn` computes and the ranking `rank`: a law whose
    rank is not the least of its declarations', and a law resting on a node
    of higher rank. Stated over arbitrary inputs so that `Checks.lean`'s
    negative test can exercise it. -/
def rankCheckViolations (nodes : Array Law) (rank : Name → Option Rank)
    (edges : Array (String × Array String)) : Array String := Id.run do
  let mut out := #[]
  for l in nodes do
    match leastRank rank l.decls with
    | some r =>
      unless r == l.rank do
        out := out.push s!"{l.name} is registered at rank {l.rank}, \
          but its declarations' least rank is {r}"
    | none => out := out.push s!"{l.name}: none of its declarations has a rank"
  for (from_, tos) in edges do
    let some l := nodes.find? (·.name == from_) | continue
    for t in tos do
      if let some n := nodes.find? (·.name == t) then
        unless n.rank ≤ l.rank do
          out := out.push
            s!"{l.name} (rank {l.rank}) rests on {n.name} (rank {n.rank})"
  return out

open Elab Command in
/-- `#rank_check`: each law's rank is its declarations' least, and no law
    rests on a node of higher rank, as the module documentation states. -/
elab "#rank_check" : command => do
  requireDeclared "#rank_check" rowNames
  let env ← getEnv
  let edges ← laws.mapM fun law => do
    match restsOn env law with
    | .ok nodes => pure (law.name, nodes)
    | .error msg => throwError "#rank_check: {msg}"
  let problems := rankCheckViolations (laws.push sufficiency) (rankOf env) edges
  unless problems.isEmpty do
    throwError m!"rank_check: {problems.size} violation(s):\n\
      {MessageData.joinSep (problems.toList.map toMessageData) "\n"}"
  logInfo "every law is stated at its rank and rests on nothing higher"

/-! ## The corollary check -/

/-- Whether `c` is one of `d`'s own auxiliary declarations: an abstracted
    proof or other internal name under `d`, or one of its matchers. -/
def ownAux (env : Environment) (d c : Name) : Bool :=
  c != d && d.isPrefixOf c && (c.isInternal || Meta.isMatcherCore env c)

/-- The constants `d`'s proof names directly: its value's, and those of its
    own auxiliary declarations, recursively; never what anything else names
    in turn. -/
partial def directUses (env : Environment) (d : Name) : NameSet :=
  go [d] {} {}
where
  go : List Name → NameSet → NameSet → NameSet
    | [], _, acc => acc
    | n :: rest, done, acc =>
      if done.contains n then go rest done acc else
      let used :=
        ((env.find? n).bind (·.value?)).map (·.getUsedConstants) |>.getD #[]
      let acc := used.foldl (·.insert ·) acc
      let aux := used.toList.filter (ownAux env d ·)
      go (aux ++ rest) (done.insert n) acc

/-- The recursor and case-analysis suffixes of an inductive type. -/
def recursorSuffixes : List String :=
  ["rec", "recOn", "casesOn", "brecOn", "binductionOn", "below"]

/-- Whether `t` names a recursive inductive type. -/
def recursiveType (env : Environment) (t : Name) : Bool :=
  match env.find? t with
  | some (.inductInfo v) => v.isRec
  | _ => false

/-- Whether a Pi type has a binder that is a motive over a recursive
    inductive type: a family `(x : T) → … → Sort u` with `T` recursive. -/
partial def hasRecursiveMotive (env : Environment) : Expr → Bool
  | .forallE _ d b _ => motive d || hasRecursiveMotive env b
  | _ => false
where
  motive : Expr → Bool
    | .forallE _ dom body _ => (match dom.getAppFn with
        | .const t _ => recursiveType env t
        | _ => false) && endsInSort body
    | _ => false
  endsInSort : Expr → Bool
    | .forallE _ _ b _ => endsInSort b
    | .sort _ => true
    | _ => false

/-- Whether `c` is induction: a recursor or case analysis of a recursive
    inductive type, an eliminator over one, or well-founded recursion. -/
def isInduction (env : Environment) (c : Name) : Bool :=
  c == ``WellFounded.fix || c == ``WellFounded.fixF ||
  (Elab.Term.elabAsElim.hasTag env c &&
    ((env.find? c).map (hasRecursiveMotive env ·.type)).getD false) ||
  match c with
  | .str t s =>
    (recursorSuffixes.any fun suf => s == suf || s.startsWith (suf ++ "_")) &&
    recursiveType env t
  | _ => false

/-- The induction `d`'s proof does of its own: the constants among its
    direct uses that `isInduction` accepts. -/
def inductionIn (env : Environment) (d : Name) : Array Name :=
  ((directUses env d).toArray.filter (isInduction env ·)).qsort (·.lt ·)

/-- Every name the corollary check reads: the laws' declarations and
    `corollaryOf`, and the corollaries'. -/
def corollaryNames : Array Name :=
  laws.foldl (fun a l => a ++ l.decls ++ l.corollaryOf) #[] ++
    corollaries.foldl (fun a c => a ++ #[c.decl] ++ c.corollaryOf) #[]

/-- The nodes `n` carries when a corollary reads it: the law it states, both
    halves of the biconditional it is, or what `#rests_on` finds in its
    proof. -/
def reachOf (env : Environment) (n : Name) : Except String (Array String) :=
  match (laws.push sufficiency).find? (·.decls.contains n) with
  | some l => pure #[l.name]
  | none => match halves.find? (·.decl == n) with
    | some h => pure (h.mp ++ h.mpr)
    | none =>
      restsOn env { name := toString n, rank := .foundation, decls := #[n] }

/-- The nodes a corollary charges that its `corollaryOf` does not reach,
    `corollary` being the law, or the one-declaration node, it is. Stated
    over an arbitrary node so that `Checks.lean`'s negative test can
    exercise it. -/
def overcharged (env : Environment) (corollary : Law)
    (corollaryOf : Array Name) :
    Except String (Array String) := do
  let charged ← restsOn env corollary
  let reached ←
    corollaryOf.foldlM (fun a n => return a ++ (← reachOf env n)) #[]
  pure (charged.filter (!reached.contains ·))

open Elab Command in
/-- `#corollary_check`: every registered corollary names what it reads,
    does no induction of its own, and is exactly a flagship of role
    `corollary`, as the module documentation states. -/
elab "#corollary_check" : command => do
  requireDeclared "#corollary_check" corollaryNames
  let env ← getEnv
  let mut problems : Array String := #[]
  let mut coro : Array Name := #[]
  for law in laws do
    if law.corollaryOf.isEmpty then continue
    let uses := law.decls.map fun d => (d, directUses env d)
    for n in law.corollaryOf do
      unless uses.any (·.2.contains n) do
        problems := problems.push
          s!"{law.name} is registered a corollary of {n}, \
            which no proof of its names"
    for (d, u) in uses do
      if law.corollaryOf.any u.contains then coro := coro.push d
  for c in corollaries do
    let u := directUses env c.decl
    for n in c.corollaryOf do
      unless u.contains n do
        problems := problems.push
          s!"{c.decl} is registered a corollary of {n}, \
            which its proof does not name"
    coro := coro.push c.decl
  let nodes : Array (Law × Array Name) :=
    (laws.filter (!·.corollaryOf.isEmpty)).map (fun l => (l, l.corollaryOf)) ++
      corollaries.map fun c =>
        ({ name := toString c.decl, rank := .foundation, decls := #[c.decl] },
          c.corollaryOf)
  for (node, of_) in nodes do
    match overcharged env node of_ with
    | .ok extra =>
      for n in extra do
        problems := problems.push
          s!"{node.name} charges {n}, which its corollaryOf does not reach"
    | .error msg => problems := problems.push msg
  for d in coro do
    let ind := inductionIn env d
    unless ind.isEmpty do
      problems := problems.push
        s!"{d} is a corollary but does induction of its own: {ind.toList}"
  for t in tags env do
    if t.role == .corollary && !coro.contains t.name then
      problems := problems.push
        s!"{t.name} has role corollary but is registered as none"
  for d in coro do
    let r := roleOf env d
    unless r == .corollary do
      problems := problems.push
        s!"{d} is a registered corollary but has role {r}"
  unless problems.isEmpty do
    throwError m!"corollary_check: {problems.size} violation(s):\n\
      {MessageData.joinSep (problems.toList.map toMessageData) "\n"}"
  logInfo "each corollary reads just what it names, inducts on nothing, \
    has its role"

end Checks.Laws
