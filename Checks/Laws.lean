import Core
import Log
import Effective
import Evidence
import Checks.Roots
import Lean.Elab.Command

/-!
# Checks.Laws — the laws, and what each rests on

The paper states a system of laws, each a machine-checked theorem, and says of
each law which other laws it is built from. This module makes that column
checkable: a registry names the declarations that state each law, and the
command `#rests_on` computes, from the proof terms, which laws each law's
proof uses. `Checks.lean` pins its output with `#guard_msgs`, so a proof that
starts or stops using a law fails the build.

## The registry

* `laws` lists the laws in registry order, each with the declarations that state
  it.
* `sufficiency` is the characterization's sufficiency: the constructions that
  build a scheme for a claim meeting the conditions, the deployed verifier's
  anchor construction over a commitment and the pullback verifier over a
  commitment function (`Factoring.verifiable_of_pullback`). A law can rest on
  it, but it is not itself a row.
* `halves` lists the biconditionals that state the characterization: the
  model's own (`Factoring.characterization`, `Factoring.snapshot`), its
  computable instance (`Effective.characterization`), and the list model's
  forms at the oracle (`Log.characterization_oracle`,
  `Log.snapshot_oracle`, `Log.endurance_iff_monotone`), and the
  general forms at the oracle with the context hidden, two of
  `non_crossing`'s lines (`Factoring.non_crossing_hidden_oracle_G` along the
  growth, `Factoring.non_crossing_hidden_oracle_eq` along equality), and the
  other equality lines, which restate `Factoring.snapshot` at their setting
  (`Factoring.non_crossing_hidden_S_eq`,
  `Factoring.non_crossing_recorded_S_eq`,
  `Factoring.non_crossing_recorded_oracle_eq`). Each is
  charged by the half a proof uses, and each half charges the nodes its own
  proof reaches, with Determination wherever the statement asserts
  certifiability, since certifiability entails determination
  (`Factoring.Certifiable.determined`). The characterization is Write-once
  moved across the commitment, so its necessity half, and that of each
  reading proved through it, charges Write-once; the sufficiency half
  (`Iff.mpr`) charges `sufficiency`. The list model's snapshot form
  builds a verifier that needs the commitment injective, which is
  `Factoring.prefix_commitment_binds`, so its sufficiency half charges
  Incompressibility as well. Over a commitment function cohesive along the
  growth, the characterization is `Factoring.characterization_cohesive`, in
  certifiable form `Factoring.verifiable_iff_certifiable_monotone`, proved
  through `Factoring.verifiable_iff_pullback`; the oracle line along the
  growth is proved the same way. Their necessity halves read the legs off the
  verifier (`Verifiable.certifiable`, `Verifiable.monotone`, and at the
  oracle `Verifiable.determined`) and charge those laws, not Write-once; their
  sufficiency halves build the pullback verifier and charge `sufficiency`.
  One more biconditional is registered, not a
  form of the characterization: `Factoring.oracle_certifiable_iff`,
  certifiability at the oracle as determination. Its `Iff.mp` reads a
  certifiable claim as determined and charges Determination; its `Iff.mpr`
  builds a checker for a determined claim and charges nothing.

Every name is a double-backtick literal, so a declaration that is renamed or
removed fails this module's elaboration.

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

## Output

One `info` message, one line per law in the order of `laws`:

    <law>: <node>, <node>, …

where the nodes are the laws and `sufficiency` that `<law>` rests on, without
repetition, in the order of `laws` followed by `sufficiency`, and `—` stands
in place of the list when the law rests on nothing.
-/

namespace Checks.Laws

open Lean

/-- A node of the laws table: its name, as the paper prints it, and the
    declarations that state it. -/
structure Law where
  /-- The name the paper gives it. -/
  name : String
  /-- The declarations that state it. -/
  decls : Array Name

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
  decls := #[``Factoring.enduringVerifier_sound, ``Log.endurance_construction,
    ``Factoring.verifiable_of_pullback]

/-- The laws, in registry order, with the declarations that state each. -/
def laws : Array Law := #[
  { name := "Determination"
    decls := #[``Factoring.Verifiable.determined, ``Factoring.Certifiable.determined] },
  { name := "Certifiability"
    decls := #[``Factoring.Verifiable.certifiable] },
  { name := "Endurance"
    decls := #[``Factoring.Verifiable.monotone] },
  { name := "Incompressibility"
    decls := #[``Factoring.binding_forced_of_uniform_soundness,
      ``Factoring.no_uniform_soundness_over_bool,
      ``Factoring.prefix_commitment_binds,
      ``Factoring.cohesive_discrete_iff_binding] },
  { name := "Erasure"
    decls := #[``Factoring.presence_endures_iff_erases_nothing] },
  { name := "Write-once"
    decls := #[``Factoring.writeOnce_iff, ``Factoring.writeOnce_sorts_admission] },
  { name := "Refutation"
    decls := #[``Factoring.asOfStar_verifiable, ``Factoring.refuted_verifiable] },
  { name := "Equivocation"
    decls := #[``Factoring.oneView_agreement_no_scheme, ``Factoring.divergence_enduring,
      ``Factoring.splitClaim_snapshot, ``Factoring.no_enduring_scheme_for_view_consistency] },
  { name := "Grounding"
    decls := #[``Evidence.no_seed_discharged, ``Evidence.seed_mem_openSurface,
      ``Evidence.seeds_least, ``Evidence.attainable_iff] },
  { name := "Least owed"
    decls := #[``Factoring.record_all_least_owed] },
  { name := "Conservation"
    decls := #[``Factoring.conservation_determined_iff, ``Factoring.conservation_monotone_iff,
      ``Factoring.conservation_certifiable_iff] },
  { name := "Image"
    decls := #[``Factoring.forced_of_readsLift,
      ``Factoring.enduringScheme_imageSound_iff] },
  { name := "Composition"
    decls := #[``Factoring.no_exact_rule, ``Factoring.and_det_summary_injective,
      ``Factoring.and_mono_summary_injective, ``Factoring.or_det_summary_injective,
      ``Factoring.exact_not_rule, ``Effective.Profiles.sound_rules_below,
      ``Log.Calculus.no_exact_profile_rule] },
  { name := "Boundary"
    decls := #[``Log.Boundary.representation, ``Log.BoundaryIff.boundary_iff] }
]

/-- The characterization's biconditionals, at the model and at its instances,
    and certifiability at the oracle, with the laws each half charges. -/
def halves : Array Halves :=
  let admission := #["Determination", "Write-once"]
  let suff := #[sufficiency.name]
  -- The list model's snapshot verifier recomputes a commitment, so it is
  -- sound only because the commitment binds (`prefix_commitment_binds`).
  let bound := #["Incompressibility", sufficiency.name]
  let legs := #["Determination", "Certifiability", "Endurance"]
  #[{ decl := ``Factoring.characterization, mp := admission, mpr := suff },
    { decl := ``Factoring.snapshot, mp := admission, mpr := suff },
    { decl := ``Log.characterization_oracle, mp := admission, mpr := suff },
    { decl := ``Log.snapshot_oracle, mp := #["Determination"], mpr := bound },
    { decl := ``Log.endurance_iff_monotone, mp := #["Write-once"], mpr := suff },
    -- Variant B: the characterization over a commitment function,
    -- cohesive along the growth, and the pullback it is proved through.
    -- Necessity reads certifiability and monotonicity off the verifier
    -- (`Verifiable.certifiable`, `Verifiable.monotone`); sufficiency builds
    -- the pullback verifier (`verifiable_of_pullback`).
    { decl := ``Factoring.verifiable_iff_pullback,
      mp := #["Determination", "Endurance"], mpr := suff },
    { decl := ``Factoring.verifiable_iff_certifiable_monotone, mp := legs, mpr := suff },
    { decl := ``Factoring.characterization_cohesive, mp := legs, mpr := suff },
    -- At the oracle the necessity half reads determination and
    -- monotonicity off the verifier directly (`Verifiable.determined`,
    -- `Verifiable.monotone`).
    { decl := ``Factoring.non_crossing_hidden_oracle_G, mp := #["Determination", "Endurance"],
      mpr := suff },
    { decl := ``Factoring.non_crossing_hidden_oracle_eq, mp := #["Determination"], mpr := suff },
    -- The other equality lines restate `snapshot` at their setting, so they
    -- charge as it does; at the recorded oracle every claim verifies, so the
    -- necessity half there asserts nothing and charges nothing.
    { decl := ``Factoring.non_crossing_hidden_S_eq,
      mp := admission, mpr := suff },
    { decl := ``Factoring.non_crossing_recorded_S_eq,
      mp := admission, mpr := suff },
    { decl := ``Factoring.non_crossing_recorded_oracle_eq,
      mp := #[], mpr := suff },
    { decl := ``Effective.characterization, mp := admission, mpr := suff },
    -- At the oracle certifiability is determination: reading a certifiable
    -- claim as determined uses `Certifiable.determined`, building a checker
    -- for a determined one uses nothing.
    { decl := ``Factoring.oracle_certifiable_iff, mp := #["Determination"], mpr := #[] }]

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
    let reached ← match restsOn env { name := toString h.decl, decls := #[h.decl] } with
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

end Checks.Laws
