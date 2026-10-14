import Checks.AxiomScan
import Checks.Tags
import Lean.Elab.Command

/-!
# Checks.Hypotheses — the hypothesis registry the build enforces

Every flagship's own statement is machine-checked; what is not checked is
*why* each of its binders is assumed at all — a grant, a standard
convention, an argued design choice, or a necessity theorem's own
hypothesis. This module makes that accounting itself a build gate, modelled
on `Checks.AxiomScan`'s `#flagship`/`#axiom_scan` pair and `Checks.Laws`'
registry-plus-traversal shape.

## The registry

`register_hypothesis <head> <class> [<arg>]` names one hypothesis by its
head constant (or a name introduced for an otherwise-anonymous shape, see
below) and its class:

* `grant` — a model grant: not derived, stated as a premise the paper owns.
* `necessary <decl>` — shown necessary by the named flagship (a necessity
  theorem: dropping the hypothesis breaks the law it guards).
* `standard <citation>` — a convention the field already assumes; the
  string is the citation.
* `argued <text>` — defended in prose, not by a cited source or a necessity
  theorem; the string is the argument.
* `definitional` — names the class a theorem is about; no justification is
  owed beyond the definition itself (`Checks.Laws`-style bookkeeping).
* `discharged <decl>` — proved to hold at every stratum the development
  instantiates, by the named flagship, so it costs nothing there even
  though it is not necessary in the abstract.

## The pairing

A premise is paid for in one of three ways, and the registry names the
payment: a `grant` the paper owns; a necessity witness, the flagship a
`necessary` entry names, showing the premise cannot be dropped; or a
realization, the flagship a `discharged` entry names, showing the premise is
met where the development instantiates it. The pairing is checked against
the roles `Checks.Tags` declares: a `necessary` entry's flagship must have
role `necessity`, and a `discharged` entry's role `realization`, or
`#hypothesis_scan` fails naming the entry. Conversely, a flagship has role
`necessity` only when some entry pairs it with a premise, so the role
cannot outrun the registry. A `definitional`, `standard` or
`argued` entry carries its justification in its own text or in the
definition it names.

Some premises cannot be keyed by their head: the head is one the scan
exempts as a statement's own antecedent (`Certifiable`, read as ◆'s
hypothesis that growth's graph is certifiable), so registering the head
would pair every use of it. `register_premise <flagship> <binder> <class>
<decl>` pairs one binder of one flagship instead, with `necessary` or
`discharged` as above; the scan fails unless the flagship is pinned and
the binder is one of its Prop hypotheses.

## The scan

`#hypothesis_scan` walks every flagship `Checks.AxiomScan.flagships` has
recorded (so it needs no second list of what to check) and, for each
Pi-binder of its type, in order:

* an instance-implicit binder, or a Prop-sorted binder, is a hypothesis: its
  head constant must be registered, or the build fails naming the flagship
  and the unregistered head;
* a binder whose type's head is one of the seven *grant-carrying
  structures* (`Factoring.Commitment`, `Factoring.Growth`, `Log.FoldMonoid`,
  `Factoring.Host`, `Log.Calculus.Lang`, `Factoring.Stratum`,
  `Log.Window.Decomposition`) is not itself a
  Prop, but its own Prop-valued fields are hypotheses smuggled in by its
  mere presence — `grantFields` names them, and each must be registered
  too, the same as a binder's own head;
* every other binder (a plain data type, or a headless Prop with no
  applied constant at all — `∀ a b, …` with no name to register) is exempt:
  it is the statement's own claim or a case-local antecedent (`Certifiable
  φ`, `Monotone φ`, `Sound …`, and the like), not a standing hypothesis
  about the model. `exemptHeads` names the named ones so the exemption is
  visible, not merely silent.

The scan's own output — one line per registered head, the flagships that
carry it, in flagship-pin order, then one line per registered premise and
what pays for it — is pinned by `Checks.lean`'s
`#guard_msgs`, exactly as `#rests_on`'s is: a hypothesis moved onto or off a
flagship changes that line and fails the build, the way `#rests_on` catches
a moved dependency.

## What the scan cannot see

A binder's head names *which* grant-carrying structure or named predicate is
assumed, never *which argument* a polymorphic field like `Stratum.Dec` or
`Stratum.Fn` is applied to. `Stratum.Dec`, for one head, covers both the
extension check's decidability and a context's decided equality — two
different hypotheses in the paper's accounting, one row here. The registry's
justification string says so where it matters; splitting the scan to the
argument level is future work, not attempted here.

## Non-vacuity

A registered bundle a flagship family actually carries is reported with an
example declaration, if one is pinned (`examples`): a flagship showing the
hypothesis is satisfiable, not merely assumed. "Witness" is reserved for
the trusted party (`Factoring.Owes`'s witness); this is a satisfying
instance, so it is an example. Absence of an example is reported, never
gated — the scan still passes.
-/

namespace Checks.Hypotheses

open Lean Elab Command Meta Checks.AxiomScan Checks.Tags

/-! ## The registry -/

/-- A hypothesis's class: see the module documentation. -/
inductive Class where
  | grant
  | necessary (decl : Name)
  | standard (citation : String)
  | argued (text : String)
  | definitional
  | discharged (decl : Name)
  deriving Inhabited

/-- One registered hypothesis: its head, and its class. -/
structure Entry where
  head : Name
  cls : Class
  deriving Inhabited

/-- The registry, built by `register_hypothesis` as the file elaborates. -/
initialize registryExt : SimplePersistentEnvExtension Entry (Array Entry) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun ass => ass.foldl (· ++ ·) #[]
  }

/-- The registry's entries so far. -/
def registry (env : Environment) : Array Entry := registryExt.getState env

/-- `register_hypothesis <head> <class> [<arg>]`: see the module
    documentation for the six classes and what each one's argument is. -/
syntax (name := registerHypothesisCmd)
  "register_hypothesis " ident ident (str <|> ident)? : command

/-- `register_hypothesis`'s own elaborator, a plain `def` (not `elab_rules`)
    so the declaration index records an ordinary name, not a synthesized
    one the paper's appendix tool cannot place in the source. -/
@[command_elab registerHypothesisCmd] def elabRegisterHypothesis : CommandElab := fun stx => do
  match stx with
  | `(register_hypothesis $h:ident $k:ident) => do
    let head ← resolveGlobalConstNoOverload h
    let cls ← match k.getId.toString with
      | "grant" => pure Class.grant
      | "definitional" => pure Class.definitional
      | other => throwErrorAt k
          s!"register_hypothesis: '{other}' needs an argument (a declaration or a string)"
    modifyEnv fun env => registryExt.addEntry env { head, cls }
  | `(register_hypothesis $h:ident $k:ident $arg:str) => do
    let head ← resolveGlobalConstNoOverload h
    let text := arg.getString
    let cls ← match k.getId.toString with
      | "standard" => pure (Class.standard text)
      | "argued" => pure (Class.argued text)
      | other => throwErrorAt k s!"register_hypothesis: '{other}' does not take a string"
    modifyEnv fun env => registryExt.addEntry env { head, cls }
  | `(register_hypothesis $h:ident $k:ident $arg:ident) => do
    let head ← resolveGlobalConstNoOverload h
    let decl ← resolveGlobalConstNoOverload arg
    let cls ← match k.getId.toString with
      | "necessary" => pure (Class.necessary decl)
      | "discharged" => pure (Class.discharged decl)
      | other => throwErrorAt k s!"register_hypothesis: '{other}' does not take a declaration"
    modifyEnv fun env => registryExt.addEntry env { head, cls }
  | _ => throwUnsupportedSyntax

/-- `register_example <head> <decl>`: `decl` is a pinned flagship exhibiting
    an instance of the bundle `head` names — non-vacuity, reported by
    `#hypothesis_scan`, never gated. -/
syntax (name := registerExampleCmd) "register_example " ident ident : command

/-- The example registry. -/
initialize exampleExt : SimplePersistentEnvExtension (Name × Name) (Array (Name × Name)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun ass => ass.foldl (· ++ ·) #[]
  }

def examples (env : Environment) : Array (Name × Name) := exampleExt.getState env

/-- `register_example`'s own elaborator, a plain `def` for the same reason
    as `elabRegisterHypothesis`. -/
@[command_elab registerExampleCmd] def elabRegisterExample : CommandElab := fun stx => do
  match stx with
  | `(register_example $h:ident $d:ident) => do
    let head ← resolveGlobalConstNoOverload h
    let decl ← resolveGlobalConstNoOverload d
    unless flagships (← getEnv) |>.contains decl do
      throwErrorAt d s!"register_example: {decl} is not a pinned flagship"
    modifyEnv fun env => exampleExt.addEntry env (head, decl)
  | _ => throwUnsupportedSyntax

/-- One binder of one flagship, paired: `necessary` or `discharged`, with
    the flagship that pays for it. -/
structure Premise where
  flagship : Name
  binder : Name
  cls : Class
  deriving Inhabited

/-- The premise registry, built by `register_premise`. -/
initialize premiseExt : SimplePersistentEnvExtension Premise (Array Premise) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun ass => ass.foldl (· ++ ·) #[]
  }

def premises (env : Environment) : Array Premise := premiseExt.getState env

/-- `register_premise <flagship> <binder> <necessary|discharged> <decl>`. -/
syntax (name := registerPremiseCmd)
  "register_premise " ident ident ident ident : command

/-- `register_premise`'s own elaborator, a plain `def` for the same reason
    as `elabRegisterHypothesis`. -/
@[command_elab registerPremiseCmd]
def elabRegisterPremise : CommandElab := fun stx => do
  match stx with
  | `(register_premise $f:ident $b:ident $k:ident $d:ident) => do
    let flagship ← resolveGlobalConstNoOverload f
    let decl ← resolveGlobalConstNoOverload d
    let cls ← match k.getId.toString with
      | "necessary" => pure (Class.necessary decl)
      | "discharged" => pure (Class.discharged decl)
      | other => throwErrorAt k
          s!"register_premise: '{other}' is not necessary or discharged"
    modifyEnv fun env =>
      premiseExt.addEntry env { flagship, binder := b.getId, cls }
  | _ => throwUnsupportedSyntax

/-- The pairing violation of class `c`, registered for `subject`, if any: a
    necessity witness without role `necessity`, a realization without role
    `realization`, or either not a pinned flagship. -/
def pairingProblem (env : Environment) (subject : String) (c : Class) :
    Option String :=
  let check (d : Name) (want : Role) : Option String :=
    if !(flagships env).contains d then
      some s!"{subject} names {d}, which is not a pinned flagship"
    else if roleOf env d != want then
      some s!"{subject} is paired with {d}, whose role is {roleOf env d}, \
        not {want}"
    else none
  match c with
  | .necessary d => check d .necessity
  | .discharged d => check d .realization
  | _ => none

/-- The necessity converse's violations: each flagship of role
    `necessity`, among `tags`, that no `necessary` class among `classes`
    names. Stated over arbitrary inputs so that `Checks.lean`'s negative
    test can exercise it. -/
def unpairedNecessity (classes : Array Class) (tags : Array Tag) :
    Array String :=
  let witnesses := classes.filterMap fun | .necessary d => some d | _ => none
  (tags.filter fun t => t.role == .necessity && !witnesses.contains t.name).map
    fun t =>
      s!"{t.name} has role necessity but no entry pairs it with a premise"

/-- The Prop hypotheses of `f`'s statement, by binder name. -/
def propBinders (f : Name) : MetaM (Array Name) := do
  let some ci := (← getEnv).find? f | return #[]
  forallTelescope ci.type fun xs _ => do
    let mut out := #[]
    for x in xs do
      if ← isProp (← inferType x) then
        out := out.push (← x.fvarId!.getDecl).userName
    return out

/-! ## Grant-carrying structures, and their hidden fields -/

/-- A binder of one of these types is not itself a Prop, but its mere
    presence smuggles in whatever Prop-valued fields the structure carries
    (`grantFields`): a `Commitment` binder assumes `Commitment.sound` and
    `Commitment.complete` with no premise naming either. -/
def grantStructures : List Name :=
  [``Factoring.Commitment, ``Factoring.Growth, ``Log.FoldMonoid,
   ``Factoring.Host, ``Log.Calculus.Lang, ``Factoring.Stratum,
   ``Log.Window.Decomposition]

/-- Each grant-carrying structure's own Prop-valued fields, which a binder
    of that type assumes without a separate premise. -/
def grantFields : Name → Array Name
  | n => if n == ``Factoring.Commitment then
      #[``Factoring.Commitment.sound, ``Factoring.Commitment.complete]
    else if n == ``Factoring.Growth then #[``Factoring.Growth.refl]
    else if n == ``Log.FoldMonoid then
      #[``Log.FoldMonoid.assoc, ``Log.FoldMonoid.id_left, ``Log.FoldMonoid.id_right]
    else if n == ``Factoring.Host then
      #[``Factoring.Host.det_sound, ``Factoring.Host.given_sound, ``Factoring.Host.mono_sound]
    else if n == ``Log.Calculus.Lang then
      #[``Log.Calculus.Lang.fold_fn, ``Log.Calculus.Lang.test_dec,
        ``Log.Calculus.Lang.take_fn, ``Log.Calculus.Lang.len_dec]
    else if n == ``Log.Window.Decomposition then
      #[``Log.Window.Decomposition.consecutive,
        ``Log.Window.Decomposition.pinsEnd, ``Log.Window.Decomposition.count]
    else #[]

/-! ## Exempt heads: the statement's own claim, not a standing hypothesis

Each of these is either a pure logical connective, or one of this
project's own conditions/relations read as a HYPOTHESIS of some theorem
about instances meeting it (`Certifiable φ`, `Monotone φ`, `Verifiable …`,
`Sound …`, and so on) — case-local to that theorem's own claim, the
exemption the paper's accounting draws too (a statement's antecedents are
not hypotheses about the model). A headless Prop (`∀ a b, …` applying no
named constant) is exempt the same way, with nothing to register at all. -/

def exemptHeads : List Name :=
  [-- pure logic
   ``Eq, ``Not, ``Exists, ``Or, ``And, ``Ne, ``LE.le, ``LT.lt,
   ``Membership.mem, ``HasSubset.Subset,
   -- the model's own conditions, read as a hypothesis of a theorem about
   -- claims meeting them, not a standing assumption
   ``Factoring.Certifiable, ``Factoring.CertifiableGiven, ``Factoring.CertifiableUnder,
   ``Factoring.Monotone, ``Factoring.Determined, ``Factoring.DeterminedUnder,
   ``Factoring.Verifiable, ``Factoring.Scheme.V, ``Factoring.Profile.Holds,
   ``Factoring.Owes, ``Factoring.OwesUnder, ``Factoring.Local,
   ``Factoring.LocalOn, ``Factoring.once,
   ``Factoring.enduringVerifier, ``Factoring.agreeClaim, ``Factoring.divergeClaim,
   ``Factoring.Consistent, ``Factoring.verdictAt,
   ``Log.Boundary.Complete, ``Log.Boundary.NonOverRevealing,
   ``Log.Boundary.Realized, ``Log.Window.FoldBounded, ``Log.Calculus.FAtom.den,
   ``Evidence.StandsOnSeeds, ``Evidence.ProvenanceThreshold, ``Evidence.Struck,
   ``Evidence.sealedPart, ``Evidence.AllParts, ``Evidence.Identified, ``Evidence.Bounded,
   ``Evidence.closedClaim, ``Evidence.from₀,
   ``Computable, ``ComputablePred,
   -- `G.grow`/`reach` applied to specific records inside a theorem's own
   -- conclusion (an implication's antecedent nested in a ∀-chain the
   -- telescope cannot tell apart from a leading hypothesis) — the actual
   -- hypothesis is the leading `{G : Growth R}` binder, already caught via
   -- `grantStructures`/`grantFields`.
   ``Factoring.Growth.grow]

/-! ## The traversal -/

/-- The head constant of `t`, if it is a plain application of one. -/
def binderHead (t : Expr) : Option Name :=
  match t.getAppFn with
  | .const c _ => some c
  | _ => none

/-- Every hypothesis head `n`'s own signature carries: an instance binder or
    Prop binder's head (`none` for a headless Prop), and a grant-carrying
    structure binder's own head together with its hidden fields'. -/
def collectHeads (n : Name) : MetaM (Array (Option Name)) := do
  let some ci := (← getEnv).find? n | return #[]
  forallTelescope ci.type fun xs _ => do
    let mut heads : Array (Option Name) := #[]
    for x in xs do
      let d ← inferType x
      let decl ← x.fvarId!.getDecl
      if decl.binderInfo.isInstImplicit || (← isProp d) then
        heads := heads.push (binderHead d)
      else
        match binderHead d with
        | some c =>
          if grantStructures.contains c then
            let fields := grantFields c
            heads := (if fields.isEmpty then heads else heads.push (some c)) ++ fields.map some
        | none => pure ()
    return heads

/-- `#hypothesis_scan`: every Prop, instance, or grant-carrying-structure
    binder of every pinned flagship has a registered head, or the build
    fails naming the flagship and the head; prints, for each registered
    head, the flagships that carry it, and for each exemplified head, its
    example. -/
elab "#hypothesis_scan" : command => do
  let env ← getEnv
  let regs := registry env
  let known := regs.map (·.head)
  let flg := flagships env
  -- a necessary/discharged entry names a pinned flagship of the paired role
  for e in regs do
    let subject := s!"register_hypothesis {e.head}"
    if let some p := pairingProblem env subject e.cls then
      throwError p
  for p in premises env do
    unless flg.contains p.flagship do
      throwError s!"register_premise: {p.flagship} is not a pinned flagship"
    unless (← liftTermElabM (propBinders p.flagship)).contains p.binder do
      throwError s!"register_premise: {p.binder} is not a Prop hypothesis \
        of {p.flagship}"
    let subject := s!"register_premise {p.flagship} {p.binder}"
    if let some q := pairingProblem env subject p.cls then
      throwError q
  -- a necessity witness is one some entry pairs with a premise
  if let some m := (unpairedNecessity (regs.map (·.cls) ++
      (premises env).map (·.cls)) (Checks.Tags.tags env))[0]? then
    throwError s!"#hypothesis_scan: {m}"
  -- the scan itself
  let mut carriers : Std.HashMap Name (Array Name) := {}
  for f in flg do
    let hs ← liftTermElabM (collectHeads f)
    for h? in hs do
      match h? with
      | none => pure ()
      | some h =>
        if exemptHeads.contains h then
          pure ()
        else if known.contains h then
          carriers := carriers.insert h ((carriers.getD h #[]).push f)
        else
          throwError s!"#hypothesis_scan: {f} carries the unregistered hypothesis {h}"
  let exs := examples env
  let lines := regs.toList.map fun e =>
    let fs := carriers.getD e.head #[]
    let w := match exs.find? (·.1 == e.head) with
      | some (_, d) => s!"; example {d}"
      | none => ""
    s!"{e.head}: {fs.size} — {String.intercalate ", " (fs.toList.map toString)}{w}"
  let plines := (premises env).toList.map fun p =>
    let w := match p.cls with
      | .necessary d => s!"necessary {d}"
      | .discharged d => s!"discharged {d}"
      | _ => ""
    s!"{p.flagship} ({p.binder}): {w}"
  logInfo (String.intercalate "\n" (lines ++ plines))

end Checks.Hypotheses
