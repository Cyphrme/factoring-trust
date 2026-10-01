import Core
import Log
import Effective
import Evidence
import Evidence

/-!
# Checks.Strength — no statement lost strength

When a declaration's statement changes for any reason other than a rename,
this module states the old statement again and proves it from the new
declaration. A generalization that quietly weakened then fails the build.

The rule, with `docs/paper/tools/lean-renames.tsv` as its data:

* a row of kind `generalized` or `replaced` whose old name is a theorem
  gets a theorem here, named `Checks.Strength.<old name>`;
* its statement is the old statement, with the map's `rename` rows applied
  to the names it mentions, and every frozen name sent to its copy (below);
* its proof uses the row's new declaration.

`Checks/moves.py` checks all three against the declarations at the node's
start: the theorem exists, its statement is the old one up to that mapping,
and its proof names the new declaration. The build checks the proof.

A theorem rather than an `example`, because an `example` never enters the
environment, so no tool could find it by the row it answers. Inside
`Checks.Strength.Factoring.x`, the name `Factoring.x` resolves to that
theorem itself, so its proof names the new declaration from the root,
`_root_.Factoring.x`.

## Re-typed definitions

When a node changes the type or value of a definition, structure or
inductive whose name it keeps, or removes one, every statement that
mentions it changes too, and could not be restated over the new one. So the
base declaration is frozen: a verbatim copy is declared as
`Checks.Strength.Base.<ck>.<old>`, with a `frozen` row in the map, where
`<ck>` is the checkpoint as an identifier (`ck1_0`, `ck1`, …, `ck6a`, …).
A frozen copy's type and value are the base's, with every constant the
checkpoint freezes mapped to its copy, and every other constant mapped
through the map's `rename` rows. Each frozen definition carries one bridge,
`<copy>.bridge`, relating it to its successor:

* a `↔` for a proposition-valued definition;
* for a type, maps both ways that preserve the predicates the statements
  use.

A bridge that is a round trip by eta names, in its docstring, the bridges
that carry the transfers.

A name re-typed at two checkpoints has a copy under each. The earlier copy
is an ordinary declaration at the later checkpoint and stays as it was, so
the evidence composes along the chain without restating anything.

A declaration whose statement changes only because a definition it
mentions was frozen owes a theorem `Checks.Strength.<old>` when it is
registered, guarded, generalized by the plan, or cited by the paper. That
theorem states its base statement over the frozen copies and proves it from
the declaration at the tip, through the bridges. Every other such
declaration takes a `retyped` row, and the reviewer reads its statement
before and after.

## Lifetime

The frozen copies and the strength theorems are evidence for the pass, not
part of the artifact: a frozen copy of the old model is a second model.
`Checks/moves.py` checks them at every checkpoint through the last
mathematical one; then every `ck` namespace is deleted, in one commit citing
the last checkpoint at which `moves.py` exited 0. Until then nothing here is weakened
or removed without the maintainer's consent.
-/

/-! ## Frozen copies, checkpoint 4

The trust owed is indexed by the three conditions (`Factor`) where it had its
own three-party type, and the log's as-of restriction is the general one at
prefix growth. -/

section

open Factoring Log

namespace Checks.Strength.Base.ck4.Factoring

universe u

/-- Frozen: the three kinds of trust, as their own type. -/
inductive Owed where
  | witness
  | voucher
  | watcher

/-- The party owed, as the condition whose failure owes it. -/
def Owed.toFactor : Owed → Factor
  | .witness => .determination
  | .voucher => .certifiability
  | .watcher => .monotonicity

/-- The condition, as the party its failure owes. -/
def Owed.ofFactor : Factor → Owed
  | .determination => .witness
  | .certifiability => .voucher
  | .monotonicity => .watcher

/-- The two maps are inverse. The transfer of `Owes` along them is
    `Owes.bridge`. -/
theorem Owed.bridge :
    (∀ k : Owed, Owed.ofFactor (Owed.toFactor k) = k) ∧
      ∀ f : _root_.Factoring.Factor, Owed.toFactor (Owed.ofFactor f) = f :=
  ⟨fun k => by cases k <;> rfl, fun f => by cases f <;> rfl⟩

variable {R X D : Type}

/-- Frozen: the trust a claim owes, over the three-party type. -/
def Owes (S : Stratum.{u}) (eR : S.Enc R) (eX : S.Enc X) (G : Growth R) (o : R → X → D)
    (φ : R → X → Prop) : Owed → Prop
  | .witness => ¬ DeterminedUnder o φ
  | .voucher => ¬ CertifiableGiven S eR eX φ
  | .watcher => ¬ Monotone G φ

theorem Owes.bridge (S : Stratum.{u}) (eR : S.Enc R) (eX : S.Enc X) (G : Growth R)
    (o : R → X → D) (φ : R → X → Prop) (k : Owed) :
    Owes S eR eX G o φ k ↔ _root_.Factoring.Owes S eR eX G o φ k.toFactor := by
  cases k <;> exact Iff.rfl

variable {Entry Context : Type}

/-- Frozen: the as-of restriction at the log. -/
def asOf (w_t : Record Entry) (φ : Claim Entry Context) : Claim Entry Context :=
  fun w ξ => w_t ⊑ w ∧ φ w_t ξ

/-- The log's as-of restriction is the general one at the log's growth. -/
theorem asOf.bridge (w_t : Record Entry) (φ : Claim Entry Context) (w : Record Entry)
    (ξ : Context) : asOf w_t φ w ξ ↔ asOfAlong (prefixGrowth Entry) w_t φ w ξ :=
  Iff.rfl

end Checks.Strength.Base.ck4.Factoring

end

/-! ## Frozen copies, checkpoint 6b

The window scheme's local fold was a second copy of the log's window fold,
kept apart only by an import order the log's gathering removes.

The positional grammar gains two kinds, the checked world reads, so a term's
kind ranges over all eight profiles. The six-kind term type, its
denotation, its profile and its honest terms are frozen here; a six-kind
term is the eight-kind term of the same kind and fields
(`PositionalTerm.toNew`), with the same denotation and profile. The
eight-kind terms of the two new kinds have no six-kind preimage, so the
maps run one way: what the bridges carry is every statement about a
six-kind term, read at its image. -/

section

open Factoring Effective Log.QueryProof Log Log.Positional
open Log.PositionalWindow (positionalWindowClaim)
open Log.PositionalGrammar (positionalMovingClaim)

namespace Checks.Strength.Base.ck6b.Instance.Window

variable {Entry : Type}

/-- Frozen: `[a, b)` of `w`, via `μ`, local to the window scheme. -/
def windowFold {M : Type} (Γm : FoldMonoid M) (μ : Entry → M) (w : Record Entry) (a b : Nat) :
    M :=
  foldAll Γm μ ((w.take b).drop a)

/-- The window scheme's fold is the log's window fold, by definition. -/
theorem windowFold.bridge {M : Type} (Γm : FoldMonoid M) (μ : Entry → M) (w : Record Entry)
    (a b : Nat) : windowFold Γm μ w a b = _root_.Log.rangeFold Γm μ w a b :=
  rfl

end Checks.Strength.Base.ck6b.Instance.Window

namespace Checks.Strength.Base.ck6b.Monimic.PositionalGrammar

variable {Entry Context : Type}

/-- Frozen: the six-kind positional term. -/
inductive PositionalTerm {M : Nat → Nat → Type} (Γm : PositionalMonoid M) {V : Type} : Type where
  /-- Checked record read, fixed window `[a, b)`. -/
  | checkedFixed (μ : PositionalMeasure M Entry) (finalize : ∀ {a b : Nat}, M a b → V)
      (a b : Nat) (v : V) : PositionalTerm Γm
  /-- Checked record read, moving window `[a, now)`. -/
  | checkedMoving (μ : PositionalMeasure M Entry) (finalize : ∀ {a b : Nat}, M a b → V)
      (a : Nat) (v : V) : PositionalTerm Γm
  /-- Unchecked record read, fixed window. -/
  | uncheckedFixed (μ : PositionalMeasure M Entry) (finalize : ∀ {a b : Nat}, M a b → V)
      (a b : Nat) (v : V) : PositionalTerm Γm
  /-- Unchecked record read, moving window. -/
  | uncheckedMoving (μ : PositionalMeasure M Entry) (finalize : ∀ {a b : Nat}, M a b → V)
      (a : Nat) (v : V) : PositionalTerm Γm
  /-- World read, fixed window `[a, b)`. -/
  | worldFixed (μ : (i : Nat) → Entry → Context → M i (i + 1))
      (finalize : ∀ {a b : Nat}, M a b → V) (a b : Nat) (v : V) : PositionalTerm Γm
  /-- World read, moving window `[a, now)`. -/
  | worldMoving (μ : (i : Nat) → Entry → Context → M i (i + 1))
      (finalize : ∀ {a b : Nat}, M a b → V) (a : Nat) (v : V) : PositionalTerm Γm

/-- Frozen: a six-kind term's denotation. -/
def denote {M : Nat → Nat → Type} {V : Type} {Γm : PositionalMonoid M} (Context : Type) :
    @PositionalTerm Entry Context M Γm V → Claim Entry Context
  | .checkedFixed μ finalize a b v => positionalWindowClaim Γm Context μ finalize a b v
  | .uncheckedFixed μ finalize a b v => positionalWindowClaim Γm Context μ finalize a b v
  | .checkedMoving μ finalize a v => positionalMovingClaim Γm Context μ finalize a v
  | .uncheckedMoving μ finalize a v => positionalMovingClaim Γm Context μ finalize a v
  | .worldFixed μ finalize a b v =>
      fun w ξ => positionalWindowClaim Γm Context (fun i e => μ i e ξ) finalize a b v w ξ
  | .worldMoving μ finalize a v =>
      fun w ξ => positionalMovingClaim Γm Context (fun i e => μ i e ξ) finalize a v w ξ

/-- Frozen: the profile a six-kind term's kind declares. -/
def PositionalTerm.profile {M : Nat → Nat → Type} {V : Type} {Γm : PositionalMonoid M} :
    @PositionalTerm Entry Context M Γm V → Profile
  | .checkedFixed .. => ⟨true, true, true⟩
  | .uncheckedFixed .. => ⟨true, false, true⟩
  | .checkedMoving .. => ⟨true, true, false⟩
  | .uncheckedMoving .. => ⟨true, false, false⟩
  | .worldFixed .. => ⟨false, false, true⟩
  | .worldMoving .. => ⟨false, false, false⟩

/-- A six-kind term as the eight-kind term of the same kind and fields. -/
def PositionalTerm.toNew {M : Nat → Nat → Type} {V : Type} {Γm : PositionalMonoid M} :
    @PositionalTerm Entry Context M Γm V → @_root_.Log.PositionalGrammar.PositionalTerm Entry Context M Γm V
  | .checkedFixed μ finalize a b v => .checkedFixed μ finalize a b v
  | .uncheckedFixed μ finalize a b v => .uncheckedFixed μ finalize a b v
  | .checkedMoving μ finalize a v => .checkedMoving μ finalize a v
  | .uncheckedMoving μ finalize a v => .uncheckedMoving μ finalize a v
  | .worldFixed μ finalize a b v => .worldFixed μ finalize a b v
  | .worldMoving μ finalize a v => .worldMoving μ finalize a v

/-- A six-kind term and its image have one profile, and the image is
    injective: the six kinds sit among the eight unchanged. The two checked
    world reads are not images. -/
theorem PositionalTerm.bridge {M : Nat → Nat → Type} {V : Type} {Γm : PositionalMonoid M} :
    (∀ t : @PositionalTerm Entry Context M Γm V, (PositionalTerm.toNew t).profile = t.profile) ∧
      ∀ t t' : @PositionalTerm Entry Context M Γm V,
        PositionalTerm.toNew t = PositionalTerm.toNew t' → t = t' := by
  refine ⟨fun t => by cases t <;> rfl, fun t t' h => ?_⟩
  cases t <;> cases t' <;> simp_all [PositionalTerm.toNew]

/-- A six-kind term denotes what its image does. -/
theorem denote.bridge {M : Nat → Nat → Type} {V : Type} {Γm : PositionalMonoid M}
    (t : @PositionalTerm Entry Context M Γm V) :
    denote Context t = _root_.Log.PositionalGrammar.denote Context (PositionalTerm.toNew t) := by
  cases t <;> rfl

end Checks.Strength.Base.ck6b.Monimic.PositionalGrammar

namespace Checks.Strength.Base.ck6b.Effective.PositionalHonest

open Checks.Strength.Base.ck6b.Monimic.PositionalGrammar
open _root_.Effective.PositionalHonest (checkSignature)

variable {Entry Context : Type} [Primcodable Entry]

/-- Frozen: an honest six-kind term. -/
structure HonestPositionalTerm {M : Nat → Nat → Type} (Γm : PositionalMonoid M) (V : Type) : Type where
  /-- The underlying positional term. -/
  term : @PositionalTerm Entry Context M Γm V
  /-- Its checker, where its kind declares one. -/
  honest : checkSignature term.profile (denote Context term)

/-- An honest six-kind term as an honest term: its image keeps its profile
    and its denotation, so its checker carries over. -/
def HonestPositionalTerm.toNew {M : Nat → Nat → Type} {Γm : PositionalMonoid M} {V : Type}
    (t : HonestPositionalTerm (Entry := Entry) (Context := Context) Γm V) :
    _root_.Effective.PositionalHonest.HonestPositionalTerm (Entry := Entry) (Context := Context) Γm V :=
  ⟨PositionalTerm.toNew t.term, by
    rw [PositionalTerm.bridge.1 t.term, ← denote.bridge t.term]; exact t.honest⟩

/-- The map keeps the term up to `PositionalTerm.toNew`, so every statement
    about an honest term's denotation and profile transfers through
    `PositionalTerm.bridge` and `denote.bridge`. It runs one way: an honest
    term of a checked world kind has no six-kind preimage. -/
theorem HonestPositionalTerm.bridge {M : Nat → Nat → Type} {Γm : PositionalMonoid M} {V : Type}
    (t : HonestPositionalTerm (Entry := Entry) (Context := Context) Γm V) :
    (HonestPositionalTerm.toNew t).term = PositionalTerm.toNew t.term :=
  rfl

/-- Frozen: compound tags over honest six-kind terms. -/
inductive TaggedG : Profile → Claim Entry Context → Prop where
  | atom {M : Nat → Nat → Type} {Γm : PositionalMonoid M} {V : Type}
      (t : HonestPositionalTerm (Entry := Entry) (Context := Context) Γm V) :
      TaggedG t.term.profile (denote Context t.term)
  | and {a b : Profile} {φ ψ : Claim Entry Context} :
      TaggedG a φ → TaggedG b ψ → TaggedG (a.meet b) (Claim.and φ ψ)
  | or {a b : Profile} {φ ψ : Claim Entry Context} :
      TaggedG a φ → TaggedG b ψ → TaggedG (a.meet b) (Claim.or φ ψ)
  | not {a : Profile} {φ : Claim Entry Context} : TaggedG a φ → TaggedG a.neg (Claim.not φ)

/-- A tag over six-kind terms is a tag over their images, at an encoded
    context: an honest six-kind term is honest given the context
    (`HonestPositionalTerm.toG`). It runs one way: the tags now also take
    the checked world reads. -/
theorem TaggedG.bridge [Primcodable Context] {p : Profile} {φ : Claim Entry Context}
    (h : TaggedG p φ) : _root_.Effective.PositionalHonest.TaggedG p φ := by
  induction h with
  | atom t =>
      have h := _root_.Effective.PositionalHonest.TaggedG.atom (HonestPositionalTerm.toNew t).toG
      rwa [show (HonestPositionalTerm.toNew t).toG.term = PositionalTerm.toNew t.term from rfl,
        PositionalTerm.bridge.1 t.term, ← denote.bridge t.term] at h
  | and _ _ ha hb => exact .and ha hb
  | or _ _ ha hb => exact .or ha hb
  | not _ ha => exact .not ha

end Checks.Strength.Base.ck6b.Effective.PositionalHonest

end

/-! ## Frozen copies, checkpoint 6a

The six cells retire for the cube of profiles over determination,
certifiability given the context and monotonicity, and the flat query
grammar is cut. A cell is three bits whose certifiability bit, over the
record alone, implies its determination bit; the cube's middle bit is
certifiability given the context, and at a closed stratum certifiability is
determination and certifiability given the context
(`Effective.Profiles.cert_iff_det_given`), so a cell is read as a profile
(`Cell.toProfile`) and a profile as a cell (`Cell.ofProfile`). -/

section

open Factoring Effective Log.QueryProof Log

namespace Checks.Strength.Base.ck6a.Monimic.Grammar

variable {Entry Context : Type}

/-- Frozen: the six inhabited cells. -/
inductive Cell where
  | row1 | row2 | row3 | row4 | row5 | row6
  deriving DecidableEq

/-- Frozen: the determination bit. -/
def Cell.det : Cell → Bool
  | .row1 | .row3 | .row4 | .row6 => true
  | .row2 | .row5 => false

/-- Frozen: the certifiability bit, over the record alone. -/
def Cell.cert : Cell → Bool
  | .row1 | .row3 => true
  | .row2 | .row4 | .row5 | .row6 => false

/-- Frozen: the monotonicity bit. -/
def Cell.mono : Cell → Bool
  | .row1 | .row2 | .row4 => true
  | .row3 | .row5 | .row6 => false

/-- Frozen: the cell with the given bits. -/
def Cell.ofBits : Bool → Bool → Bool → Cell
  | true, true, true => .row1
  | false, _, true => .row2
  | true, true, false => .row3
  | true, false, true => .row4
  | false, _, false => .row5
  | true, false, false => .row6

/-- Frozen: the rule for `∧` and `∨`. -/
def Cell.meet (a b : Cell) : Cell :=
  Cell.ofBits (a.det && b.det) (a.cert && b.cert) (a.mono && b.mono)

/-- Frozen: the rule for `¬`. -/
def Cell.neg (a : Cell) : Cell := Cell.ofBits a.det false false

/-- Frozen: the order on cells. -/
def Cell.le (a b : Cell) : Prop :=
  (a.det = true → b.det = true) ∧ (a.cert = true → b.cert = true) ∧
    (a.mono = true → b.mono = true)

/-- Frozen: what a cell guarantees of determination and monotonicity. -/
def Cell.positiveSignature : Cell → Claim Entry Context → Prop
  | .row1 => fun φ => Factoring.Determined φ ∧ Factoring.Monotone (prefixGrowth Entry) φ
  | .row2 => fun φ => Factoring.Monotone (prefixGrowth Entry) φ
  | .row3 => fun φ => Factoring.Determined φ
  | .row4 => fun φ => Factoring.Determined φ ∧ Factoring.Monotone (prefixGrowth Entry) φ
  | .row5 => fun _ => True
  | .row6 => fun φ => Factoring.Determined φ

/-- A cell's bits as a profile, its certifiability bit in the middle. -/
def Cell.toProfile (x : Cell) : Profile := ⟨x.det, x.cert, x.mono⟩

/-- A profile as a cell: certifiability over the record is determination and
    certifiability given the context. -/
def Cell.ofProfile (p : Profile) : Cell := Cell.ofBits p.det (p.det && p.given) p.mono

/-- A cell is its profile read back, and its certifiability bit implies its
    determination bit: the cells are the image of the cube under
    `(d, g, m) ↦ (d, d ∧ g, m)`. The predicates over cells transfer through
    `Cell.det.bridge`, `Cell.cert.bridge`, `Cell.mono.bridge`,
    `Cell.ofBits.bridge`, `Cell.meet.bridge`, `Cell.neg.bridge`,
    `Cell.le.bridge`, `Cell.positiveSignature.bridge` and, at the computable
    stratum, the bridges of `Holds`, `Exact` and `ExactC`. -/
theorem Cell.bridge :
    (∀ x : Cell, Cell.ofProfile (Cell.toProfile x) = x) ∧
      ∀ x : Cell, x.cert = true → x.det = true :=
  ⟨fun x => by cases x <;> rfl, fun x => by cases x <;> decide⟩

theorem Cell.det.bridge (x : Cell) : x.det = (Cell.toProfile x).det := rfl

theorem Cell.cert.bridge (x : Cell) : x.cert = (Cell.toProfile x).given := rfl

theorem Cell.mono.bridge (x : Cell) : x.mono = (Cell.toProfile x).mono := rfl

/-- Where certifiability implies determination, the cell with the given bits
    has exactly those bits. -/
theorem Cell.ofBits.bridge {d c m : Bool} (h : c = true → d = true) :
    Cell.toProfile (Cell.ofBits d c m) = ⟨d, c, m⟩ := by
  cases d <;> cases c <;> cases m <;> simp_all [Cell.ofBits, Cell.toProfile, Cell.det, Cell.cert,
    Cell.mono]

theorem Cell.meet.bridge (a b : Cell) :
    Cell.toProfile (a.meet b) = (Cell.toProfile a).meet (Cell.toProfile b) := by
  cases a <;> cases b <;> rfl

theorem Cell.neg.bridge (a : Cell) : Cell.toProfile a.neg = (Cell.toProfile a).neg := by
  cases a <;> rfl

theorem Cell.le.bridge (a b : Cell) : a.le b ↔ (Cell.toProfile a).le (Cell.toProfile b) :=
  Iff.rfl

theorem Cell.positiveSignature.bridge (c : Cell) (φ : Claim Entry Context) :
    Cell.positiveSignature c φ ↔
      _root_.Effective.PositionalHonest.positiveSignature (Cell.toProfile c) φ := by
  cases c <;> simp [Cell.positiveSignature, Cell.toProfile, Cell.det, Cell.mono,
    _root_.Effective.PositionalHonest.positiveSignature]

/-- Frozen: a flat query term. -/
inductive Term {M : Type} (Γm : FoldMonoid M) {V : Type} : Type where
  | checkedFixed (μ : Entry → M) (finalize : M → V) (a b : Nat) (v : V) : Term Γm
  | checkedMoving (μ : Entry → M) (finalize : M → V) (a : Nat) (v : V) : Term Γm
  | uncheckedFixed (μ : Entry → M) (finalize : M → V) (a b : Nat) (v : V) : Term Γm
  | uncheckedMoving (μ : Entry → M) (finalize : M → V) (a : Nat) (v : V) : Term Γm
  | worldFixed (μ : Entry → Context → M) (finalize : M → V) (a b : Nat) (v : V) : Term Γm
  | worldMoving (μ : Entry → Context → M) (finalize : M → V) (a : Nat) (v : V) : Term Γm

/-- Frozen: a flat term's denotation. -/
def denote {M V : Type} {Γm : FoldMonoid M} (Context : Type) : @Term Entry Context M Γm V → Claim Entry Context
  | .checkedFixed μ finalize a b v => _root_.Log.rangeClaim Γm Context μ finalize a b v
  | .uncheckedFixed μ finalize a b v => _root_.Log.rangeClaim Γm Context μ finalize a b v
  | .checkedMoving μ finalize a v => fun w _ => finalize (foldAll Γm μ (w.drop a)) = v
  | .uncheckedMoving μ finalize a v => fun w _ => finalize (foldAll Γm μ (w.drop a)) = v
  | .worldFixed μ finalize a b v =>
      fun w ξ => b ≤ w.length ∧ finalize (_root_.Log.rangeFold Γm (fun e => μ e ξ) w a b) = v
  | .worldMoving μ finalize a v =>
      fun w ξ => finalize (foldAll Γm (fun e => μ e ξ) (w.drop a)) = v

/-- A flat term's successor is the positional term over the flat monoid with
    the same fields. They agree where the flat window is a window: a moving
    record read from `0` is the positional one. -/
theorem Term.bridge {M V : Type} (Γm : FoldMonoid M) (μ : Entry → M) (f : M → V) (v : V)
    (w : Record Entry) (ξ : Context) :
    denote Context (Term.checkedMoving (Γm := Γm) μ f 0 v) w ξ ↔
      Base.ck6b.Monimic.PositionalGrammar.denote Context
        (Base.ck6b.Monimic.PositionalGrammar.PositionalTerm.checkedMoving
          (Γm := _root_.Log.Positional.flat Γm) (fun _ e => μ e) (fun {_ _} x => f x) 0 v) w ξ :=
  ((_root_.Log.PositionalGrammar.positionalMovingClaim_flat_iff Γm μ f 0 v w ξ).trans
    ⟨fun h => h.2, fun h => ⟨Nat.zero_le _, h⟩⟩).symm

/-- A flat fixed record read over a window is the positional one. -/
theorem denote.bridge {M V : Type} (Γm : FoldMonoid M) (μ : Entry → M) (f : M → V) {a b : Nat}
    (hab : a ≤ b) (v : V) (w : Record Entry) (ξ : Context) :
    denote Context (Term.checkedFixed (Γm := Γm) μ f a b v) w ξ ↔
      Base.ck6b.Monimic.PositionalGrammar.denote Context
        (Base.ck6b.Monimic.PositionalGrammar.PositionalTerm.checkedFixed
          (Γm := _root_.Log.Positional.flat Γm) (fun _ e => μ e) (fun {_ _} x => f x) a b v) w ξ :=
  (_root_.Log.PositionalWindow.positionalWindowClaim_flat_iff Γm μ f hab v w ξ).symm

end Checks.Strength.Base.ck6a.Monimic.Grammar

namespace Checks.Strength.Base.ck6a.Monimic.Connectives

open Checks.Strength.Base.ck6a.Monimic.Grammar

universe u

variable {Entry Context : Type}

section Semantics

variable (S : Stratum.{u}) (eR : S.Enc (Record Entry))

/-- Frozen: every bit `c` sets holds of `φ`. -/
def Holds (c : Cell) (φ : Claim Entry Context) : Prop :=
  (c.det = true → Factoring.Determined φ) ∧
    (c.cert = true → Factoring.Certifiable S eR φ) ∧
    (c.mono = true → Factoring.Monotone (prefixGrowth Entry) φ)

/-- Frozen: `c` is `φ`'s cell. -/
def Exact (c : Cell) (φ : Claim Entry Context) : Prop :=
  (Factoring.Determined φ ↔ c.det = true) ∧
    (Factoring.Certifiable S eR φ ↔ c.cert = true) ∧
    (Factoring.Monotone (prefixGrowth Entry) φ ↔ c.mono = true)

end Semantics

/-- At the computable stratum, a cell holds of a claim exactly when its
    profile does: certifiability is determination and certifiability given
    the context, and a cell sets its certifiability bit only with its
    determination bit. -/
theorem Holds.bridge [Primcodable Entry] [Primcodable Context] (c : Cell)
    (φ : Claim Entry Context) :
    Holds computable (inferInstance : Primcodable (Record Entry)) c φ ↔
      _root_.Effective.Profiles.Holds (Cell.toProfile c) φ := by
  have hcd := Cell.bridge.2 c
  constructor
  · rintro ⟨hd, hc, hm⟩
    exact ⟨hd, fun h => (_root_.Effective.Profiles.cert_iff_det_given.mp (hc h)).2, hm⟩
  · rintro ⟨hd, hg, hm⟩
    exact ⟨hd, fun h => _root_.Effective.Profiles.cert_iff_det_given.mpr ⟨hd (hcd h), hg h⟩, hm⟩

/-- At the computable stratum, a claim's exact profile gives its exact cell,
    the profile read as a cell. The converse fails: on an undetermined claim
    the cell forgets certifiability given the context. -/
theorem Exact.bridge [Primcodable Entry] [Primcodable Context] (p : Profile)
    (φ : Claim Entry Context) (h : _root_.Effective.Profiles.Exact p φ) :
    Exact computable (inferInstance : Primcodable (Record Entry)) (Cell.ofProfile p) φ := by
  obtain ⟨hd, hg, hm⟩ := h
  rw [show Cell.ofProfile p = Cell.ofBits p.det (p.det && p.given) p.mono from rfl]
  have hb := Cell.ofBits.bridge (d := p.det) (c := p.det && p.given) (m := p.mono)
    (fun h => (Bool.and_eq_true _ _ ▸ h).1)
  have hdet : (Cell.ofBits p.det (p.det && p.given) p.mono).det = p.det := congrArg Profile.det hb
  have hcert : (Cell.ofBits p.det (p.det && p.given) p.mono).cert = (p.det && p.given) :=
    congrArg Profile.given hb
  have hmono : (Cell.ofBits p.det (p.det && p.given) p.mono).mono = p.mono := congrArg Profile.mono hb
  refine ⟨by rw [hdet]; exact hd, ?_, by rw [hmono]; exact hm⟩
  rw [hcert, _root_.Effective.Profiles.cert_iff_det_given, hd, hg, Bool.and_eq_true]

end Checks.Strength.Base.ck6a.Monimic.Connectives

namespace Checks.Strength.Base.ck6a.Effective.Connectives

open Checks.Strength.Base.ck6a.Monimic.Grammar Checks.Strength.Base.ck6a.Monimic.Connectives
open Effective.NonCertifiable Nat.Partrec

/-- Frozen: exactness at the computable stratum. -/
abbrev ExactC {E C : Type} [Primcodable E] (c : Cell) (φ : Claim E C) : Prop :=
  Exact computable (inferInstance : Primcodable (Record E)) c φ

theorem ExactC.bridge {E C : Type} [Primcodable E] [Primcodable C] (p : Profile) (φ : Claim E C)
    (h : _root_.Effective.Profiles.Exact p φ) : ExactC (Cell.ofProfile p) φ :=
  Exact.bridge p φ h

/-- Frozen: some entry of the record names a program that halts on input `0`. -/
def haltClaim : Claim ℕ Bool := fun w _ => ∃ e ∈ w, (Code.eval (entryCode e) 0).Dom

theorem haltClaim.bridge (w : Record ℕ) (ξ : Bool) :
    haltClaim w ξ ↔ _root_.Effective.Profiles.haltClaim (Entry := ℕ) Bool w ξ :=
  Iff.rfl

end Checks.Strength.Base.ck6a.Effective.Connectives

namespace Checks.Strength.Base.ck6a.Monimic.PositionalGrammar

open Checks.Strength.Base.ck6a.Monimic.Grammar Log.Positional
open Checks.Strength.Base.ck6b.Monimic.PositionalGrammar (PositionalTerm)

variable {Entry Context : Type}

/-- Frozen: the row a positional term carries. -/
def PositionalTerm.cell {M : Nat → Nat → Type} {V : Type} {Γm : PositionalMonoid M} :
    @PositionalTerm Entry Context M Γm V → Cell
  | .checkedFixed .. => .row1
  | .worldFixed .. => .row2
  | .checkedMoving .. => .row3
  | .uncheckedFixed .. => .row4
  | .worldMoving .. => .row5
  | .uncheckedMoving .. => .row6

/-- A term's row, read as a profile, is the profile its kind declares. -/
theorem PositionalTerm.cell.bridge {M : Nat → Nat → Type} {V : Type} {Γm : PositionalMonoid M}
    (t : @PositionalTerm Entry Context M Γm V) : Cell.toProfile (PositionalTerm.cell t) = t.profile := by
  cases t <;> rfl

end Checks.Strength.Base.ck6a.Monimic.PositionalGrammar

namespace Checks.Strength.Base.ck6a.Effective.HonestGrammar

open Checks.Strength.Base.ck6a.Monimic.Grammar

variable {Entry Context : Type} [Primcodable Entry]

/-- Frozen: the certifiability half of each row's signature. -/
def certSignature : Cell → Claim Entry Context → Prop
  | .row1 => Factoring.Certifiable computable (inferInstance : Primcodable (Record Entry))
  | .row2 => fun _ => True
  | .row3 => Factoring.Certifiable computable (inferInstance : Primcodable (Record Entry))
  | .row4 => fun _ => True
  | .row5 => fun _ => True
  | .row6 => fun _ => True

theorem certSignature.bridge (c : Cell) (φ : Claim Entry Context) :
    certSignature c φ ↔ _root_.Effective.PositionalHonest.checkSignature (Cell.toProfile c) φ := by
  cases c <;> simp [certSignature, Cell.toProfile, Cell.cert,
    _root_.Effective.PositionalHonest.checkSignature]

end Checks.Strength.Base.ck6a.Effective.HonestGrammar

namespace Checks.Strength.Base.ck6a.Effective.PositionalHonest

open Checks.Strength.Base.ck6a.Monimic.Grammar Checks.Strength.Base.ck6a.Effective.HonestGrammar
open Checks.Strength.Base.ck6a.Monimic.PositionalGrammar Log.Positional
open Checks.Strength.Base.ck6b.Monimic.PositionalGrammar (PositionalTerm denote)

variable {Entry Context : Type} [Primcodable Entry]

/-- Frozen: a positional term whose cell meets `certSignature`. -/
structure HonestPositionalTerm {M : Nat → Nat → Type} (Γm : PositionalMonoid M) (V : Type) : Type where
  /-- The underlying positional term. -/
  term : @PositionalTerm Entry Context M Γm V
  /-- A computable certifiability proof on Rows 1 and 3, none on the others. -/
  honest : certSignature (Checks.Strength.Base.ck6a.Monimic.PositionalGrammar.PositionalTerm.cell term)
    (denote Context term)

/-- The frozen honest term as an honest term over its profile. -/
def HonestPositionalTerm.toNew {M : Nat → Nat → Type} {Γm : PositionalMonoid M} {V : Type}
    (t : HonestPositionalTerm (Entry := Entry) (Context := Context) Γm V) :
    Checks.Strength.Base.ck6b.Effective.PositionalHonest.HonestPositionalTerm (Entry := Entry) (Context := Context) Γm V :=
  ⟨t.term, PositionalTerm.cell.bridge t.term ▸ (certSignature.bridge _ _).mp t.honest⟩

/-- An honest term over its profile as a frozen honest term. -/
def HonestPositionalTerm.ofNew {M : Nat → Nat → Type} {Γm : PositionalMonoid M} {V : Type}
    (t : Checks.Strength.Base.ck6b.Effective.PositionalHonest.HonestPositionalTerm (Entry := Entry) (Context := Context) Γm V) :
    HonestPositionalTerm (Entry := Entry) (Context := Context) Γm V :=
  ⟨t.term, (certSignature.bridge _ _).mpr ((PositionalTerm.cell.bridge t.term).symm ▸ t.honest)⟩

/-- The two maps keep the term, so every statement about a term's denotation
    transfers; the obligation moves through `certSignature.bridge` and
    `PositionalTerm.cell.bridge`. -/
theorem HonestPositionalTerm.bridge {M : Nat → Nat → Type} {Γm : PositionalMonoid M} {V : Type} :
    (∀ t : HonestPositionalTerm (Entry := Entry) (Context := Context) Γm V, t.toNew.term = t.term) ∧
      ∀ t : Checks.Strength.Base.ck6b.Effective.PositionalHonest.HonestPositionalTerm (Entry := Entry) (Context := Context) Γm V,
        (HonestPositionalTerm.ofNew t).term = t.term :=
  ⟨fun _ => rfl, fun _ => rfl⟩

end Checks.Strength.Base.ck6a.Effective.PositionalHonest

end

/-! ## Frozen copies, checkpoint 3

The connectives, the point claim, closure under `∨` and the determined
projection were stated over records of entries; they are now stated over any
record type, and up-closure along any growth. Their definitions change type
with them. -/

section

open Factoring Log

namespace Checks.Strength.Base.ck3.Monimic.Composition

variable {Entry Context : Type}

/-- Frozen: conjunction of claims about records of entries. -/
def Claim.and (φ ψ : Claim Entry Context) : Claim Entry Context := fun w ξ => φ w ξ ∧ ψ w ξ

/-- Frozen: disjunction of claims about records of entries. -/
def Claim.or (φ ψ : Claim Entry Context) : Claim Entry Context := fun w ξ => φ w ξ ∨ ψ w ξ

/-- Frozen: negation of a claim about records of entries. -/
def Claim.not (φ : Claim Entry Context) : Claim Entry Context := fun w ξ => ¬ φ w ξ

theorem Claim.and.bridge (φ ψ : Claim Entry Context) (w : Record Entry) (ξ : Context) :
    Claim.and φ ψ w ξ ↔ _root_.Factoring.Claim.and φ ψ w ξ :=
  Iff.rfl

theorem Claim.or.bridge (φ ψ : Claim Entry Context) (w : Record Entry) (ξ : Context) :
    Claim.or φ ψ w ξ ↔ _root_.Factoring.Claim.or φ ψ w ξ :=
  Iff.rfl

theorem Claim.not.bridge (φ : Claim Entry Context) (w : Record Entry) (ξ : Context) :
    Claim.not φ w ξ ↔ _root_.Factoring.Claim.not φ w ξ :=
  Iff.rfl

end Checks.Strength.Base.ck3.Monimic.Composition

namespace Checks.Strength.Base.ck3.Monimic.Connectives

universe u

variable {Entry Context : Type}

section Certifiability

variable {S : Stratum.{u}} {eR : S.Enc (Record Entry)}

variable (S eR) in
/-- Frozen: closure under `∨` over records of entries. -/
def CertifiableOr : Prop :=
  ∀ (X : Type) (φ ψ : Record Entry → X → Prop), Factoring.Certifiable S eR φ →
    Factoring.Certifiable S eR ψ → Factoring.Certifiable S eR (fun w ξ => φ w ξ ∨ ψ w ξ)

theorem CertifiableOr.bridge (S : Stratum.{u}) (eR : S.Enc (Record Entry)) :
    CertifiableOr S eR ↔ _root_.Factoring.CertifiableOr S eR :=
  Iff.rfl

end Certifiability

/-- Frozen: the point claim about records of entries. -/
def pointClaim (w₀ : Record Entry) (ξ₀ : Context) : Claim Entry Context :=
  fun w ξ => w = w₀ ∧ ξ = ξ₀

theorem pointClaim.bridge (w₀ : Record Entry) (ξ₀ : Context) (w : Record Entry) (ξ : Context) :
    pointClaim w₀ ξ₀ w ξ ↔ _root_.Factoring.pointClaim w₀ ξ₀ w ξ :=
  Iff.rfl

end Checks.Strength.Base.ck3.Monimic.Connectives

namespace Checks.Strength.Base.ck3.Factoring

variable {Entry Context : Type}

section DeterminedProj

variable [Nonempty Context]

/-- Frozen: the record-only projection of a determined claim, at records of
    entries. -/
noncomputable def determinedProj (φ : Claim Entry Context) (_hd : Determined φ) :
    Record Entry → Prop :=
  fun w => φ w Classical.ofNonempty

/-- Frozen: up-closure along the prefix order. -/
def UpClosed (ψ : Record Entry → Prop) : Prop := ∀ w w', w ⊑ w' → ψ w → ψ w'

theorem determinedProj.bridge (φ : Claim Entry Context) (hd : Determined φ) (w : Record Entry) :
    determinedProj φ hd w ↔ _root_.Factoring.determinedProj φ hd w :=
  Iff.rfl

end DeterminedProj

/-- The log's up-closure is the general one at the log's growth. -/
theorem UpClosed.bridge (ψ : Record Entry → Prop) :
    UpClosed ψ ↔ _root_.Factoring.UpClosed (prefixGrowth Entry) ψ :=
  Iff.rfl

end Checks.Strength.Base.ck3.Factoring

/-! ## Frozen copies, checkpoint 5

The lift's schemes are stated over a commitment to any growth of the record
that carries it, and image-soundness of the extension proof over any growth;
the scheme verifier was the projection `Scheme.V` under another name, and the
snapshot construction is the enduring construction at equality. -/

section

open Factoring Log

namespace Checks.Strength.Base.ck5.Factoring

universe u

variable {R X : Type} {S : Stratum.{u}} {φ : R → X → Prop}

section Constructions

variable {G : Growth R} {Comm : Type}

/-- Frozen: the snapshot construction with its own verifier. -/
def snapshotScheme (Γ : Commitment G Comm) (φ : R → X → Prop) (Cert : Type)
    (Chk : R → Cert → Prop) (hChk : ∀ w ξ, φ w ξ ↔ ∃ t, Chk w t) :
    Scheme oracle () Γ.C φ where
  Proof := R × Cert
  eP := ()
  V := fun h c => Γ.C c.1 = h ∧ Chk c.1 c.2
  dec := trivial
  complete := fun w ξ hφ =>
    let ⟨t, ht⟩ := (hChk w ξ).mp hφ
    ⟨(w, t), rfl, ht⟩

/-- The frozen snapshot construction accepts at a committed value exactly when
    the enduring construction at equality does, over a binding commitment
    function. -/
theorem snapshotScheme.bridge (Γ : Commitment G Comm) (hbind : ∀ w w', Γ.C w = Γ.C w' → w = w')
    (φ : R → X → Prop) (Cert : Type) (Chk : R → Cert → Prop)
    (hChk : ∀ w ξ, φ w ξ ↔ ∃ t, Chk w t) (h : Comm) :
    (∃ c, (snapshotScheme Γ φ Cert Chk hChk).V h c) ↔
      ∃ c, (enduringScheme (eqCommitment Γ.C hbind) φ Cert Chk hChk).V h c :=
  ⟨fun ⟨(w, t), hC, ht⟩ => ⟨(w, t, h), ht, hC⟩, fun ⟨(w, t, _), ht, hC⟩ => ⟨(w, t), hC, ht⟩⟩

end Constructions

end Checks.Strength.Base.ck5.Factoring

namespace Checks.Strength.Base.ck5.Transport

variable {Context : Type} [Nonempty Context]

section CorePart

variable {EA EB CommA CommB : Type}

/-- Frozen: the lift as an enduring scheme over a commitment to the log. -/
def liftingScheme (embed : CommA → EB) (CA : Record EA → CommA)
    {ψ : Record EA → Prop} {P : Type} (V : CommA → P → Prop)
    (hcomplete : ∀ wA, ψ wA → ∃ c, V (CA wA) c)
    (himageSound : ∀ h c, V h c → ∃ wA, CA wA = h ∧ ψ wA)
    (Γ : Factoring.Commitment (Factoring.prefixGrowth EB) CommB) :
    Factoring.Scheme oracle () Γ.C (_root_.Factoring.liftedClaim (Context := Context) embed CA ψ) :=
  Factoring.enduringScheme Γ (_root_.Factoring.liftedClaim embed CA ψ)
    (CommA × P) (fun w t => embed t.1 ∈ w ∧ V t.1 t.2)
    (_root_.Factoring.liftedClaim_checker embed CA V hcomplete himageSound)

/-- Frozen: the lift conjoined with a native claim, over a commitment to the
    log. -/
def liftingChainScheme (embed : CommA → EB) (CA : Record EA → CommA)
    {ψ : Record EA → Prop} {P : Type} (V : CommA → P → Prop)
    (hcomplete : ∀ wA, ψ wA → ∃ c, V (CA wA) c)
    (himageSound : ∀ h c, V h c → ∃ wA, CA wA = h ∧ ψ wA)
    {φ : Factoring.Claim EB Context} (W : Type) (Chk : Factoring.Record EB → W → Prop)
    (hChkφ : ∀ w ξ, φ w ξ ↔ ∃ t, Chk w t)
    (Γ : Factoring.Commitment (Factoring.prefixGrowth EB) CommB) :
    Factoring.Scheme oracle () Γ.C
      (_root_.Factoring.Claim.and (_root_.Factoring.liftedClaim embed CA ψ) φ) :=
  Factoring.enduringScheme Γ
    (_root_.Factoring.Claim.and (_root_.Factoring.liftedClaim embed CA ψ) φ)
    ((CommA × P) × W) (fun w t => (embed t.1.1 ∈ w ∧ V t.1.1 t.1.2) ∧ Chk w t.2)
    (_root_.Factoring.liftingChain_checker embed CA V hcomplete himageSound W Chk hChkφ)

/-- Frozen: a chain's claim at its last record, conjoined there, over a
    commitment to the log. -/
def LiftChain.andScheme {EA CommA EB CommB : Type} {CA : Record EA → CommA}
    {ψ : Record EA → Prop} (prev : _root_.Factoring.LiftChain EA CommA CA ψ) (embed : CommA → EB)
    {φ : Claim EB Context} (W : Type) (Chk : Record EB → W → Prop)
    (hChkφ : ∀ w ξ, φ w ξ ↔ ∃ t, Chk w t) (Γ : Factoring.Commitment (prefixGrowth EB) CommB) :
    Scheme oracle () Γ.C
      (_root_.Factoring.Claim.and (_root_.Factoring.liftedClaim embed CA ψ) φ) :=
  liftingChainScheme embed CA prev.verifierOf.V (fun wA => prev.verifierOf.complete wA ())
    (fun h c hv => let ⟨w, hw, hψ⟩ := prev.verifierOf_spec h c hv; ⟨w, hw, hψ ()⟩)
    W Chk hChkφ Γ

variable {Comm : Type}

/-- Frozen: a scheme's verifier, as a bare predicate. -/
def schemeVerifier {Γ : Factoring.Commitment (Factoring.prefixGrowth EB) Comm}
    {φ : Factoring.Claim EB Context} (s : Factoring.Scheme oracle () Γ.C φ) :
    Comm → s.Proof → Prop :=
  s.V

/-- Frozen: the snapshot construction is complete for a determined claim. -/
theorem snapshotScheme_complete (Γ : Factoring.Commitment (Factoring.prefixGrowth EB) Comm)
    (φ : Factoring.Claim EB Context) (hd : Factoring.Determined φ) (W : Type)
    (Chk : Factoring.Record EB → W → Prop) (hChk : ∀ w ξ, φ w ξ ↔ ∃ t, Chk w t) :
    ∀ w, _root_.Factoring.determinedProj φ hd w →
      ∃ c, (schemeVerifier (Base.ck5.Factoring.snapshotScheme Γ φ W Chk hChk)) (Γ.C w) c := by
  intro w hw
  obtain ⟨t, ht⟩ := (hChk w _).mp hw
  exact ⟨(w, t), rfl, ht⟩

/-- Frozen: the snapshot construction is image-sound for a determined claim. -/
theorem snapshotScheme_imageSound (Γ : Factoring.Commitment (Factoring.prefixGrowth EB) Comm)
    (φ : Factoring.Claim EB Context) (hd : Factoring.Determined φ) (W : Type)
    (Chk : Factoring.Record EB → W → Prop) (hChk : ∀ w ξ, φ w ξ ↔ ∃ t, Chk w t) :
    ∀ h c, (schemeVerifier (Base.ck5.Factoring.snapshotScheme Γ φ W Chk hChk)) h c →
      ∃ w, Γ.C w = h ∧ _root_.Factoring.determinedProj φ hd w := by
  rintro h ⟨w, t⟩ ⟨hC, ht⟩
  exact ⟨w, hC, (hChk w _).mpr ⟨t, ht⟩⟩

/-- The frozen completeness is the successor's, at the enduring construction
    at equality over the binding prefix growth forces, through the snapshot
    construction's bridge. -/
theorem snapshotScheme_complete.bridge (Γ : Factoring.Commitment (Factoring.prefixGrowth EB) Comm)
    (φ : Factoring.Claim EB Context) (hd : Factoring.Determined φ) (W : Type)
    (Chk : Factoring.Record EB → W → Prop) (hChk : ∀ w ξ, φ w ξ ↔ ∃ t, Chk w t) :
    snapshotScheme_complete Γ φ hd W Chk hChk = fun w hw =>
      (Base.ck5.Factoring.snapshotScheme.bridge Γ (prefix_commitment_binds Γ) φ W Chk hChk
        (Γ.C w)).mpr
        (_root_.Factoring.snapshotScheme_complete Γ.C (prefix_commitment_binds Γ) φ hd W Chk hChk w hw) :=
  rfl

/-- The frozen image-soundness is the successor's, the same way. -/
theorem snapshotScheme_imageSound.bridge
    (Γ : Factoring.Commitment (Factoring.prefixGrowth EB) Comm)
    (φ : Factoring.Claim EB Context) (hd : Factoring.Determined φ) (W : Type)
    (Chk : Factoring.Record EB → W → Prop) (hChk : ∀ w ξ, φ w ξ ↔ ∃ t, Chk w t) :
    snapshotScheme_imageSound Γ φ hd W Chk hChk = fun h c hv =>
      let ⟨c', hc'⟩ := (Base.ck5.Factoring.snapshotScheme.bridge Γ (prefix_commitment_binds Γ) φ W
        Chk hChk h).mp ⟨c, hv⟩
      _root_.Factoring.snapshotScheme_imageSound Γ.C (prefix_commitment_binds Γ) φ hd W Chk hChk
        h c' hc' :=
  rfl

/-- Frozen: the extension proof is image-sound in its target, at the log. -/
def VCImageSound {E Comm : Type} (Γ : Factoring.Commitment (Factoring.prefixGrowth E) Comm) : Prop :=
  ∀ w₀ h π, Γ.VC (Γ.C w₀) h π → ∃ w, Γ.C w = h

omit [Nonempty Context] in
theorem liftingScheme.bridge (embed : CommA → EB) (CA : Record EA → CommA)
    {ψ : Record EA → Prop} {P : Type} (V : CommA → P → Prop)
    (hcomplete : ∀ wA, ψ wA → ∃ c, V (CA wA) c)
    (himageSound : ∀ h c, V h c → ∃ wA, CA wA = h ∧ ψ wA)
    (Γ : Factoring.Commitment (Factoring.prefixGrowth EB) CommB) :
    liftingScheme (Context := Context) embed CA V hcomplete himageSound Γ =
      _root_.Factoring.liftingScheme embed CA V hcomplete himageSound Γ :=
  rfl

omit [Nonempty Context] in
theorem liftingChainScheme.bridge (embed : CommA → EB) (CA : Record EA → CommA)
    {ψ : Record EA → Prop} {P : Type} (V : CommA → P → Prop)
    (hcomplete : ∀ wA, ψ wA → ∃ c, V (CA wA) c)
    (himageSound : ∀ h c, V h c → ∃ wA, CA wA = h ∧ ψ wA)
    {φ : Factoring.Claim EB Context} (W : Type) (Chk : Factoring.Record EB → W → Prop)
    (hChkφ : ∀ w ξ, φ w ξ ↔ ∃ t, Chk w t)
    (Γ : Factoring.Commitment (Factoring.prefixGrowth EB) CommB) :
    liftingChainScheme embed CA V hcomplete himageSound W Chk hChkφ Γ =
      _root_.Factoring.liftingChainScheme embed CA V hcomplete himageSound W Chk hChkφ Γ :=
  rfl

omit [Nonempty Context] in
theorem LiftChain.andScheme.bridge {CA : Record EA → CommA} {ψ : Record EA → Prop}
    (prev : _root_.Factoring.LiftChain EA CommA CA ψ) (embed : CommA → EB)
    {φ : Claim EB Context} (W : Type) (Chk : Record EB → W → Prop)
    (hChkφ : ∀ w ξ, φ w ξ ↔ ∃ t, Chk w t) (Γ : Factoring.Commitment (prefixGrowth EB) CommB) :
    LiftChain.andScheme prev embed W Chk hChkφ Γ =
      _root_.Factoring.LiftChain.andScheme prev embed W Chk hChkφ Γ :=
  rfl

omit [Nonempty Context] in
/-- The frozen bare predicate is the scheme's projection. -/
theorem schemeVerifier.bridge {Γ : Factoring.Commitment (Factoring.prefixGrowth EB) Comm}
    {φ : Factoring.Claim EB Context} (s : Factoring.Scheme oracle () Γ.C φ) :
    schemeVerifier s = s.V :=
  rfl

theorem VCImageSound.bridge {E Comm : Type} (Γ : Factoring.Commitment (Factoring.prefixGrowth E) Comm) :
    VCImageSound Γ ↔ _root_.Factoring.VCImageSound Γ :=
  Iff.rfl

end CorePart

end Checks.Strength.Base.ck5.Transport

end

/-! The lift conjoined with a native claim is a scheme for a conjunction, so
its two scheme definitions change type with `Claim.and`; the earlier node's
bridges reach the tip through these copies. -/

namespace Checks.Strength.Base.ck3.Transport

variable {Context : Type} [Nonempty Context]

section CorePart

variable {EA EB CommA CommB : Type}

/-- Frozen: the lift conjoined with a native claim, at scheme level. -/
def liftingChainScheme (embed : CommA → EB) (CA : Record EA → CommA)
    {ψ : Record EA → Prop} {P : Type} (V : CommA → P → Prop)
    (hcomplete : ∀ wA, ψ wA → ∃ c, V (CA wA) c)
    (himageSound : ∀ h c, V h c → ∃ wA, CA wA = h ∧ ψ wA)
    {φ : Factoring.Claim EB Context} (W : Type) (Chk : Factoring.Record EB → W → Prop)
    (hChkφ : ∀ w ξ, φ w ξ ↔ ∃ t, Chk w t)
    (Γ : Factoring.Commitment (Factoring.prefixGrowth EB) CommB) :
    Factoring.Scheme oracle () Γ.C
      (Base.ck3.Monimic.Composition.Claim.and (_root_.Factoring.liftedClaim embed CA ψ) φ) :=
  Factoring.enduringScheme Γ
    (Base.ck3.Monimic.Composition.Claim.and (_root_.Factoring.liftedClaim embed CA ψ) φ)
    ((CommA × P) × W) (fun w t => (embed t.1.1 ∈ w ∧ V t.1.1 t.1.2) ∧ Chk w t.2)
    (_root_.Factoring.liftingChain_checker embed CA V hcomplete himageSound W Chk hChkφ)

/-- Frozen: a chain's claim at its last record, conjoined there. -/
def LiftChain.andScheme {EA CommA EB CommB : Type} {CA : Record EA → CommA}
    {ψ : Record EA → Prop} (prev : _root_.Factoring.LiftChain EA CommA CA ψ) (embed : CommA → EB)
    {φ : Claim EB Context} (W : Type) (Chk : Record EB → W → Prop)
    (hChkφ : ∀ w ξ, φ w ξ ↔ ∃ t, Chk w t) (Γ : Factoring.Commitment (prefixGrowth EB) CommB) :
    Scheme oracle () Γ.C
      (Base.ck3.Monimic.Composition.Claim.and (_root_.Factoring.liftedClaim embed CA ψ) φ) :=
  liftingChainScheme embed CA prev.verifierOf.V (fun wA => prev.verifierOf.complete wA ())
    (fun h c hv => let ⟨w, hw, hψ⟩ := prev.verifierOf_spec h c hv; ⟨w, hw, hψ ()⟩)
    W Chk hChkφ Γ

omit [Nonempty Context] in
theorem liftingChainScheme.bridge (embed : CommA → EB) (CA : Record EA → CommA)
    {ψ : Record EA → Prop} {P : Type} (V : CommA → P → Prop)
    (hcomplete : ∀ wA, ψ wA → ∃ c, V (CA wA) c)
    (himageSound : ∀ h c, V h c → ∃ wA, CA wA = h ∧ ψ wA)
    {φ : Factoring.Claim EB Context} (W : Type) (Chk : Factoring.Record EB → W → Prop)
    (hChkφ : ∀ w ξ, φ w ξ ↔ ∃ t, Chk w t)
    (Γ : Factoring.Commitment (Factoring.prefixGrowth EB) CommB) :
    liftingChainScheme embed CA V hcomplete himageSound W Chk hChkφ Γ =
      _root_.Checks.Strength.Base.ck5.Transport.liftingChainScheme embed CA V hcomplete himageSound W Chk hChkφ Γ :=
  rfl

omit [Nonempty Context] in
theorem LiftChain.andScheme.bridge {CA : Record EA → CommA} {ψ : Record EA → Prop}
    (prev : _root_.Factoring.LiftChain EA CommA CA ψ) (embed : CommA → EB)
    {φ : Claim EB Context} (W : Type) (Chk : Record EB → W → Prop)
    (hChkφ : ∀ w ξ, φ w ξ ↔ ∃ t, Chk w t) (Γ : Factoring.Commitment (prefixGrowth EB) CommB) :
    LiftChain.andScheme prev embed W Chk hChkφ Γ =
      _root_.Checks.Strength.Base.ck5.Transport.LiftChain.andScheme prev embed W Chk hChkφ Γ :=
  rfl

end CorePart

end Checks.Strength.Base.ck3.Transport

end

/-! ## Frozen copies, checkpoint 2

The collision family was stated over records of entries growing by prefix;
it is now stated over any record type and growth. Two of its definitions
change type with it. -/

section

open Factoring Log

namespace Checks.Strength.Base.ck2.Factoring

variable {Entry : Type}

/-- Frozen: no collision, over records of entries. -/
def NoCollision {Comm : Type} (Cw : Record Entry → Comm) : Prop := ∀ w w', Cw w = Cw w' → w = w'

/-- Frozen: the preimage-carrying extension certificate, at the log. -/
def preimageVC {Comm : Type} (Cw : Record Entry → Comm) :
    Comm → Comm → Record Entry × Record Entry → Prop :=
  fun h₀ h π => Cw π.1 = h₀ ∧ Cw π.2 = h ∧ π.1 ⊑ π.2

theorem NoCollision.bridge {Comm : Type} (Cw : Record Entry → Comm) :
    NoCollision Cw ↔ _root_.Factoring.NoCollision Cw :=
  Iff.rfl

/-- The log's certificate is the general one at the log's growth. -/
theorem preimageVC.bridge {Comm : Type} (Cw : Record Entry → Comm) (h₀ h : Comm)
    (π : Record Entry × Record Entry) :
    preimageVC Cw h₀ h π ↔ _root_.Factoring.preimageVC (prefixGrowth Entry) Cw h₀ h π :=
  Iff.rfl

end Checks.Strength.Base.ck2.Factoring

end

/-! ## Frozen copies, checkpoint 1

The snapshot leg became the characterization at the discrete growth, and its
own verifier went with it. The checkpoint 1.0 copy of the snapshot
construction names that verifier, so it is frozen here, before it. -/

namespace Checks.Strength.Base.ck1.Factoring

variable {R : Type}

section Verifiers

variable {Comm W : Type}

/-- Frozen: the snapshot verifier. -/
def snapshotVerifier (C : R → Comm) (Chk : R → W → Prop) : Comm → R × W → Prop :=
  fun h c => C c.1 = h ∧ Chk c.1 c.2

/-- The snapshot verifier is the enduring verifier at the discrete growth, over
    an injective commitment: the certificate's extension proof is any committed
    value, and the extension check is equality. -/
theorem snapshotVerifier.bridge (C : R → Comm) (hbind : ∀ w w', C w = C w' → w = w')
    (Chk : R → W → Prop) (h : Comm) (c : R × W) (π : Comm) :
    snapshotVerifier C Chk h c ↔
      _root_.Factoring.enduringVerifier (_root_.Factoring.eqCommitment C hbind) Chk h
        (c.1, c.2, π) :=
  And.comm

end Verifiers

end Checks.Strength.Base.ck1.Factoring

/-! ## Frozen copies, checkpoint 1.0

The scheme was a structure at the list model, with its soundness flavors and
its two constructions; `Transport` had a bare `Verifier` of its own. Both
become the one `Factoring.Scheme`. The copies below are the base
declarations, verbatim, so that the strength theorems further down can state
what the base stated. -/

namespace Checks.Strength.Base.ck1_0.Factoring

variable {Entry Context : Type}

/-- Frozen: the list model's scheme. -/
structure Scheme {Comm : Type}
    (Γ : _root_.Factoring.Commitment (_root_.Factoring.prefixGrowth Entry) Comm)
    (φ : _root_.Factoring.Claim Entry Context) where
  Proof : Type
  V : Comm → Proof → Prop
  completeness : ∀ w ξ, φ w ξ → ∃ c, V (Γ.C w) c

/-- Frozen: snapshot soundness. -/
def SnapshotSound {Comm : Type}
    {Γ : _root_.Factoring.Commitment (_root_.Factoring.prefixGrowth Entry) Comm}
    {φ : _root_.Factoring.Claim Entry Context} (S : Scheme Γ φ) : Prop :=
  ∀ w c, S.V (Γ.C w) c → ∀ ξ, φ w ξ

/-- Frozen: enduring soundness. -/
def EnduringSound {Comm : Type}
    {Γ : _root_.Factoring.Commitment (_root_.Factoring.prefixGrowth Entry) Comm}
    {φ : _root_.Factoring.Claim Entry Context} (S : Scheme Γ φ) : Prop :=
  ∀ w c, S.V (Γ.C w) c → ∀ w' ξ, _root_.Factoring.Ext w w' → φ w' ξ

/-- Frozen: the snapshot construction. -/
def snapshotScheme {Comm : Type}
    (Γ : _root_.Factoring.Commitment (_root_.Factoring.prefixGrowth Entry) Comm)
    (φ : _root_.Factoring.Claim Entry Context) (Cert : Type)
    (Chk : _root_.Factoring.Record Entry → Cert → Prop)
    (hChk : ∀ w ξ, φ w ξ ↔ ∃ t, Chk w t) : Scheme Γ φ where
  Proof := _root_.Factoring.Record Entry × Cert
  V := Checks.Strength.Base.ck1.Factoring.snapshotVerifier Γ.C Chk
  completeness := fun w ξ hφ =>
    let ⟨t, ht⟩ := (hChk w ξ).mp hφ
    ⟨(w, t), rfl, ht⟩

/-- Frozen: the enduring construction. -/
def enduringScheme {Comm : Type}
    (Γ : _root_.Factoring.Commitment (_root_.Factoring.prefixGrowth Entry) Comm)
    (φ : _root_.Factoring.Claim Entry Context) (Cert : Type)
    (Chk : _root_.Factoring.Record Entry → Cert → Prop)
    (hChk : ∀ w ξ, φ w ξ ↔ ∃ t, Chk w t) : Scheme Γ φ where
  Proof := _root_.Factoring.Record Entry × Cert × Γ.VCProof
  V := _root_.Factoring.enduringVerifier Γ Chk
  completeness := fun w ξ hφ =>
    let ⟨t, ht⟩ := (hChk w ξ).mp hφ
    let ⟨π, hπ⟩ := Γ.complete w w (_root_.Factoring.ext_refl w)
    ⟨(w, t, π), ht, hπ⟩

end Checks.Strength.Base.ck1_0.Factoring

namespace Checks.Strength.Base.ck1_0.Transport

variable {Context : Type} [Nonempty Context]

section Generic

variable {EA EB CommA : Type}

/-- Frozen: the bare verifier over A's commitments. -/
structure Verifier (CommA : Type) where
  Proof : Type
  V : CommA → Proof → Prop

/-- Frozen: B reads the lift through A's verifier. -/
def ReadsLift (embed : CommA → EB) (CA : _root_.Factoring.Record EA → CommA)
    (ψ : _root_.Factoring.Record EA → Prop) (S : Verifier CommA) : Prop :=
  ∀ wB, _root_.Factoring.lift embed CA ψ wB ↔ ∃ h c, embed h ∈ wB ∧ S.V h c

variable {CommB : Type}

/-- Frozen: the verifier for a further-lifted claim. -/
def liftedVerifier (embed : CommA → EB) (CB : _root_.Factoring.Record EB → CommB)
    (S : Verifier CommA) : Verifier CommB where
  Proof := _root_.Factoring.Record EB × CommA × S.Proof
  V := fun hB c => CB c.1 = hB ∧ embed c.2.1 ∈ c.1 ∧ S.V c.2.1 c.2.2

/-- Frozen: the verifier for a further lift conjoined with a native claim. -/
def liftedAndVerifier (embed : CommA → EB) (CB : _root_.Factoring.Record EB → CommB)
    (S : Verifier CommA) (W : Type) (Chk : _root_.Factoring.Record EB → W → Prop) :
    Verifier CommB where
  Proof := _root_.Factoring.Record EB × CommA × S.Proof × W
  V := fun hB c => CB c.1 = hB ∧ embed c.2.1 ∈ c.1 ∧ S.V c.2.1 c.2.2.1 ∧ Chk c.1 c.2.2.2

/-- Frozen: a chain of lifts from a complete, image-sound verifier. -/
inductive LiftChain : (E : Type) → (Comm : Type) → (_root_.Factoring.Record E → Comm) →
    (_root_.Factoring.Record E → Prop) → Type 1
  | base {E Comm : Type} (C : _root_.Factoring.Record E → Comm)
      (ψ : _root_.Factoring.Record E → Prop) (S : Verifier Comm)
      (complete : ∀ w, ψ w → ∃ c, S.V (C w) c)
      (imageSound : ∀ h c, S.V h c → ∃ w, C w = h ∧ ψ w) : LiftChain E Comm C ψ
  | step {EA CommA EB CommB : Type} {CA : _root_.Factoring.Record EA → CommA}
      {ψ : _root_.Factoring.Record EA → Prop}
      (prev : LiftChain EA CommA CA ψ) (embed : CommA → EB)
      (CB : _root_.Factoring.Record EB → CommB) :
      LiftChain EB CommB CB (_root_.Factoring.lift embed CA ψ)
  | stepAnd {EA CommA EB CommB : Type} {CA : _root_.Factoring.Record EA → CommA}
      {ψ : _root_.Factoring.Record EA → Prop}
      (prev : LiftChain EA CommA CA ψ) (embed : CommA → EB)
      (CB : _root_.Factoring.Record EB → CommB)
      (φ : _root_.Factoring.Record EB → Prop) (W : Type)
      (Chk : _root_.Factoring.Record EB → W → Prop)
      (hφ : ∀ w, φ w ↔ ∃ t, Chk w t) :
      LiftChain EB CommB CB (fun w => _root_.Factoring.lift embed CA ψ w ∧ φ w)

/-- Frozen: the verifier at any depth. -/
def LiftChain.verifierOf : ∀ {E Comm : Type} {C : _root_.Factoring.Record E → Comm}
    {ψ : _root_.Factoring.Record E → Prop}, LiftChain E Comm C ψ → Verifier Comm
  | _, _, _, _, .base _ _ S _ _ => S
  | _, _, _, _, .step prev embed CB => liftedVerifier embed CB prev.verifierOf
  | _, _, _, _, .stepAnd prev embed CB _ W Chk _ => liftedAndVerifier embed CB prev.verifierOf W Chk

end Generic

section CorePart

variable {EA EB CommA CommB : Type}

omit [Nonempty Context] in
/-- Frozen: the lift's explicit checker. -/
theorem liftedClaim_checker (embed : CommA → EB) (CA : _root_.Factoring.Record EA → CommA)
    {ψ : _root_.Factoring.Record EA → Prop} (S : Verifier CommA)
    (hcomplete : ∀ wA, ψ wA → ∃ c, S.V (CA wA) c)
    (himageSound : ∀ h c, S.V h c → ∃ wA, CA wA = h ∧ ψ wA) (w : _root_.Factoring.Record EB)
    (ξ : Context) :
    _root_.Factoring.liftedClaim (Context := Context) embed CA ψ w ξ ↔
      ∃ t : CommA × S.Proof, embed t.1 ∈ w ∧ S.V t.1 t.2 :=
  _root_.Factoring.liftedClaim_checker embed CA S.V hcomplete himageSound w ξ

omit [Nonempty Context] in
/-- Frozen: the lift as an enduring scheme. -/
def liftingScheme (embed : CommA → EB) (CA : _root_.Factoring.Record EA → CommA)
    {ψ : _root_.Factoring.Record EA → Prop} (S : Verifier CommA)
    (hcomplete : ∀ wA, ψ wA → ∃ c, S.V (CA wA) c)
    (himageSound : ∀ h c, S.V h c → ∃ wA, CA wA = h ∧ ψ wA)
    (Γ : _root_.Factoring.Commitment (_root_.Factoring.prefixGrowth EB) CommB) :
    Base.ck1_0.Factoring.Scheme Γ (_root_.Factoring.liftedClaim (Context := Context) embed CA ψ) :=
  Base.ck1_0.Factoring.enduringScheme Γ (_root_.Factoring.liftedClaim embed CA ψ)
    (CommA × S.Proof) (fun w t => embed t.1 ∈ w ∧ S.V t.1 t.2)
    (liftedClaim_checker embed CA S hcomplete himageSound)

omit [Nonempty Context] in
/-- Frozen: the lift and a native claim's explicit paired checker. -/
theorem liftingChain_checker (embed : CommA → EB) (CA : _root_.Factoring.Record EA → CommA)
    {ψ : _root_.Factoring.Record EA → Prop} (S : Verifier CommA)
    (hcomplete : ∀ wA, ψ wA → ∃ c, S.V (CA wA) c)
    (himageSound : ∀ h c, S.V h c → ∃ wA, CA wA = h ∧ ψ wA)
    {φ : _root_.Factoring.Claim EB Context} (W : Type)
    (Chk : _root_.Factoring.Record EB → W → Prop)
    (hChkφ : ∀ w ξ, φ w ξ ↔ ∃ t, Chk w t) (w : _root_.Factoring.Record EB) (ξ : Context) :
    _root_.Checks.Strength.Base.ck3.Monimic.Composition.Claim.and (_root_.Factoring.liftedClaim embed CA ψ) φ w ξ ↔
      ∃ t : (CommA × S.Proof) × W, (embed t.1.1 ∈ w ∧ S.V t.1.1 t.1.2) ∧ Chk w t.2 :=
  _root_.Factoring.liftingChain_checker embed CA S.V hcomplete himageSound W Chk hChkφ w ξ

/-- Frozen: the lift conjoined with a native claim, at scheme level. -/
def liftingChainScheme (embed : CommA → EB) (CA : _root_.Factoring.Record EA → CommA)
    {ψ : _root_.Factoring.Record EA → Prop} (S : Verifier CommA)
    (hcomplete : ∀ wA, ψ wA → ∃ c, S.V (CA wA) c)
    (himageSound : ∀ h c, S.V h c → ∃ wA, CA wA = h ∧ ψ wA)
    {φ : _root_.Factoring.Claim EB Context} (W : Type)
    (Chk : _root_.Factoring.Record EB → W → Prop)
    (hChkφ : ∀ w ξ, φ w ξ ↔ ∃ t, Chk w t)
    (Γ : _root_.Factoring.Commitment (_root_.Factoring.prefixGrowth EB) CommB) :
    Base.ck1_0.Factoring.Scheme Γ
      (_root_.Checks.Strength.Base.ck3.Monimic.Composition.Claim.and (_root_.Factoring.liftedClaim embed CA ψ) φ) :=
  Base.ck1_0.Factoring.enduringScheme Γ
    (_root_.Checks.Strength.Base.ck3.Monimic.Composition.Claim.and (_root_.Factoring.liftedClaim embed CA ψ) φ)
    ((CommA × S.Proof) × W) (fun w t => (embed t.1.1 ∈ w ∧ S.V t.1.1 t.1.2) ∧ Chk w t.2)
    (liftingChain_checker embed CA S hcomplete himageSound W Chk hChkφ)

end CorePart

end Checks.Strength.Base.ck1_0.Transport

/-! ### Bridges: the frozen scheme and its successor -/

namespace Checks.Strength.Base.ck1_0.Factoring

variable {Entry Context Comm : Type}
  {Γ : _root_.Factoring.Commitment (_root_.Factoring.prefixGrowth Entry) Comm}
  {φ : _root_.Factoring.Claim Entry Context}

/-- A frozen scheme read as the one structure at the oracle: the same
    certificates and verifier. -/
def Scheme.toNew (S : Scheme Γ φ) : _root_.Factoring.Scheme _root_.Factoring.oracle () Γ.C φ :=
  ⟨S.Proof, (), S.V, trivial, S.completeness⟩

/-- A scheme at the oracle read as a frozen one: it forgets the encoding. -/
def Scheme.ofNew (t : _root_.Factoring.Scheme _root_.Factoring.oracle () Γ.C φ) : Scheme Γ φ :=
  ⟨t.Proof, t.V, t.complete⟩

/-- The two maps are inverse, keep the verifier, and so keep completeness,
    soundness along every relation and image soundness. -/
theorem Scheme.bridge :
    (∀ S : Scheme Γ φ, Scheme.ofNew S.toNew = S ∧ S.toNew.V = S.V ∧
      (∀ reach, S.toNew.Sound reach ↔ ∀ w c, S.V (Γ.C w) c → ∀ w' ξ, reach w w' → φ w' ξ) ∧
      (S.toNew.ImageSound ↔ ∀ h c, S.V h c → ∃ w, Γ.C w = h ∧ ∀ ξ, φ w ξ)) ∧
    ∀ t : _root_.Factoring.Scheme _root_.Factoring.oracle () Γ.C φ,
      (Scheme.ofNew t).toNew = t ∧ (Scheme.ofNew t).V = t.V :=
  ⟨fun _ => ⟨rfl, rfl, fun _ => Iff.rfl, Iff.rfl⟩, fun _ => ⟨rfl, rfl⟩⟩

theorem SnapshotSound.bridge (S : Scheme Γ φ) :
    SnapshotSound S ↔ _root_.Factoring.SnapshotSound S.toNew :=
  ⟨fun h w c hc _ ξ hw => hw ▸ h w c hc ξ, fun h w c hc ξ => h w c hc w ξ rfl⟩

theorem EnduringSound.bridge (S : Scheme Γ φ) :
    EnduringSound S ↔ _root_.Factoring.EnduringSound (_root_.Factoring.prefixGrowth Entry) S.toNew :=
  Iff.rfl

theorem snapshotScheme.bridge (Cert : Type) (Chk : _root_.Factoring.Record Entry → Cert → Prop)
    (hChk : ∀ w ξ, φ w ξ ↔ ∃ t, Chk w t) :
    (snapshotScheme Γ φ Cert Chk hChk).toNew = _root_.Checks.Strength.Base.ck5.Factoring.snapshotScheme Γ φ Cert Chk hChk :=
  rfl

theorem enduringScheme.bridge (Cert : Type) (Chk : _root_.Factoring.Record Entry → Cert → Prop)
    (hChk : ∀ w ξ, φ w ξ ↔ ∃ t, Chk w t) :
    (enduringScheme Γ φ Cert Chk hChk).toNew = _root_.Factoring.enduringScheme Γ φ Cert Chk hChk :=
  rfl

/-- The existence of a frozen enduring-sound scheme is enduring verification. -/
theorem exists_enduring :
    (∃ S : Scheme Γ φ, EnduringSound S) ↔
      _root_.Factoring.Verifiable _root_.Factoring.oracle () Γ.C
        (_root_.Factoring.prefixGrowth Entry).grow φ :=
  ⟨fun ⟨S, h⟩ => ⟨S.toNew, h⟩, fun ⟨t, h⟩ => ⟨Scheme.ofNew t, h⟩⟩

/-- The existence of a frozen snapshot-sound scheme is snapshot verification. -/
theorem exists_snapshot :
    (∃ S : Scheme Γ φ, SnapshotSound S) ↔
      _root_.Factoring.Verifiable _root_.Factoring.oracle () Γ.C Eq φ :=
  ⟨fun ⟨S, h⟩ => ⟨S.toNew, (SnapshotSound.bridge S).mp h⟩,
    fun ⟨t, h⟩ => ⟨Scheme.ofNew t, (SnapshotSound.bridge (Scheme.ofNew t)).mpr h⟩⟩

end Checks.Strength.Base.ck1_0.Factoring

namespace Checks.Strength.Base.ck1_0.Transport

variable {Context : Type} [Nonempty Context] {EA EB CommA CommB : Type}

/-- `Transport.Verifier`'s successor is its two fields, a certificate type and
    a bare predicate; the maps both ways are its projection and its
    constructor, and this round trip is eta. The statements that used it
    transfer through `ReadsLift.bridge` and the lifted verifiers' bridges
    (`liftedVerifier.bridge`, `liftedAndVerifier.bridge`). -/
theorem Verifier.bridge (S : Verifier CommA) : S = ⟨S.Proof, S.V⟩ := rfl

theorem ReadsLift.bridge (embed : CommA → EB) (CA : _root_.Factoring.Record EA → CommA)
    (ψ : _root_.Factoring.Record EA → Prop) (S : Verifier CommA) :
    ReadsLift embed CA ψ S ↔ _root_.Factoring.ReadsLift embed CA ψ S.V :=
  Iff.rfl

theorem liftedVerifier.bridge (embed : CommA → EB) (CB : _root_.Factoring.Record EB → CommB)
    (S : Verifier CommA) :
    (liftedVerifier embed CB S).V = _root_.Factoring.liftedVerifier embed CB S.V :=
  rfl

theorem liftedAndVerifier.bridge (embed : CommA → EB) (CB : _root_.Factoring.Record EB → CommB)
    (S : Verifier CommA) (W : Type) (Chk : _root_.Factoring.Record EB → W → Prop) :
    (liftedAndVerifier embed CB S W Chk).V = _root_.Factoring.liftedAndVerifier embed CB S.V W Chk :=
  rfl

/-- A frozen chain read as a chain of schemes. -/
def LiftChain.toNew : ∀ {E Comm : Type} {C : _root_.Factoring.Record E → Comm}
    {ψ : _root_.Factoring.Record E → Prop}, LiftChain E Comm C ψ → _root_.Factoring.LiftChain E Comm C ψ
  | _, _, _, _, .base C ψ S hc hi =>
    .base C ψ ⟨S.Proof, (), S.V, trivial, fun w _ h => hc w h⟩
      (fun h c hv => let ⟨w, hw, hψ⟩ := hi h c hv; ⟨w, hw, fun _ => hψ⟩)
  | _, _, _, _, .step prev embed CB => .step prev.toNew embed CB
  | _, _, _, _, .stepAnd prev embed CB φ W Chk hφ => .stepAnd prev.toNew embed CB φ W Chk hφ

/-- A chain of schemes read as a frozen chain. -/
def LiftChain.ofNew : ∀ {E Comm : Type} {C : _root_.Factoring.Record E → Comm}
    {ψ : _root_.Factoring.Record E → Prop}, _root_.Factoring.LiftChain E Comm C ψ → LiftChain E Comm C ψ
  | _, _, _, _, .base C ψ s hs =>
    .base C ψ ⟨s.Proof, s.V⟩ (fun w h => s.complete w () h)
      (fun h c hv => let ⟨w, hw, hψ⟩ := hs h c hv; ⟨w, hw, hψ ()⟩)
  | _, _, _, _, .step prev embed CB => .step (ofNew prev) embed CB
  | _, _, _, _, .stepAnd prev embed CB φ W Chk hφ => .stepAnd (ofNew prev) embed CB φ W Chk hφ

/-- Each chain's verifier accepts at a committed value exactly when its
    counterpart's does, in both directions. -/
theorem LiftChain.bridge :
    (∀ {E Comm : Type} {C : _root_.Factoring.Record E → Comm} {ψ : _root_.Factoring.Record E → Prop}
      (ch : LiftChain E Comm C ψ) (h : Comm),
        (∃ c, ch.verifierOf.V h c) ↔ ∃ c, ch.toNew.verifierOf.V h c) ∧
    (∀ {E Comm : Type} {C : _root_.Factoring.Record E → Comm} {ψ : _root_.Factoring.Record E → Prop}
      (ch : _root_.Factoring.LiftChain E Comm C ψ) (h : Comm),
        (∃ c, ch.verifierOf.V h c) ↔ ∃ c, (LiftChain.ofNew ch).verifierOf.V h c) := by
  constructor
  · intro E Comm C ψ ch
    induction ch with
    | base => exact fun _ => Iff.rfl
    | step prev embed CB ih =>
      intro hB
      constructor
      · rintro ⟨⟨wB, h, c⟩, hc, hm, hv⟩
        obtain ⟨c', hv'⟩ := (ih h).mp ⟨c, hv⟩
        exact ⟨(wB, h, c'), hc, hm, hv'⟩
      · rintro ⟨⟨wB, h, c⟩, hc, hm, hv⟩
        obtain ⟨c', hv'⟩ := (ih h).mpr ⟨c, hv⟩
        exact ⟨(wB, h, c'), hc, hm, hv'⟩
    | stepAnd prev embed CB φ W Chk hφ ih =>
      intro hB
      constructor
      · rintro ⟨⟨wB, h, c, t⟩, hc, hm, hv, ht⟩
        obtain ⟨c', hv'⟩ := (ih h).mp ⟨c, hv⟩
        exact ⟨(wB, h, c', t), hc, hm, hv', ht⟩
      · rintro ⟨⟨wB, h, c, t⟩, hc, hm, hv, ht⟩
        obtain ⟨c', hv'⟩ := (ih h).mpr ⟨c, hv⟩
        exact ⟨(wB, h, c', t), hc, hm, hv', ht⟩
  · intro E Comm C ψ ch
    induction ch with
    | base => exact fun _ => Iff.rfl
    | step prev embed CB ih =>
      intro hB
      constructor
      · rintro ⟨⟨wB, h, c⟩, hc, hm, hv⟩
        obtain ⟨c', hv'⟩ := (ih h).mp ⟨c, hv⟩
        exact ⟨(wB, h, c'), hc, hm, hv'⟩
      · rintro ⟨⟨wB, h, c⟩, hc, hm, hv⟩
        obtain ⟨c', hv'⟩ := (ih h).mpr ⟨c, hv⟩
        exact ⟨(wB, h, c'), hc, hm, hv'⟩
    | stepAnd prev embed CB φ W Chk hφ ih =>
      intro hB
      constructor
      · rintro ⟨⟨wB, h, c, t⟩, hc, hm, hv, ht⟩
        obtain ⟨c', hv'⟩ := (ih h).mp ⟨c, hv⟩
        exact ⟨(wB, h, c', t), hc, hm, hv', ht⟩
      · rintro ⟨⟨wB, h, c, t⟩, hc, hm, hv, ht⟩
        obtain ⟨c', hv'⟩ := (ih h).mpr ⟨c, hv⟩
        exact ⟨(wB, h, c', t), hc, hm, hv', ht⟩

/-- The frozen chain's verifier accepts where its counterpart's scheme does. -/
theorem LiftChain.verifierOf.bridge {E Comm : Type} {C : _root_.Factoring.Record E → Comm}
    {ψ : _root_.Factoring.Record E → Prop} (ch : LiftChain E Comm C ψ) (h : Comm) :
    (∃ c, (LiftChain.verifierOf ch).V h c) ↔
      ∃ c, (_root_.Factoring.LiftChain.verifierOf (LiftChain.toNew ch)).V h c :=
  LiftChain.bridge.1 ch h

end Checks.Strength.Base.ck1_0.Transport

namespace Checks.Strength.Transport

/-- Strength: every frozen chain's verifier is complete and image-sound, from
    the chain of schemes it is (`Transport.LiftChain.verifierOf_spec`). -/
theorem LiftChain.verifierOf_spec :
    ∀ {E Comm : Type} {C : Factoring.Record E → Comm} {ψ : Factoring.Record E → Prop}
      (ch : Checks.Strength.Base.ck1_0.Transport.LiftChain E Comm C ψ),
      (∀ w, ψ w → ∃ c, ch.verifierOf.V (C w) c) ∧
        (∀ h c, ch.verifierOf.V h c → ∃ w, C w = h ∧ ψ w) := by
  intro E Comm C ψ ch
  have hb := Checks.Strength.Base.ck1_0.Transport.LiftChain.verifierOf.bridge ch
  refine ⟨fun w hψ => (hb _).mpr (ch.toNew.verifierOf.complete w () hψ), fun h c hv => ?_⟩
  obtain ⟨c', hv'⟩ := (hb h).mp ⟨c, hv⟩
  obtain ⟨w, hw, hψ⟩ := _root_.Factoring.LiftChain.verifierOf_spec ch.toNew h c' hv'
  exact ⟨w, hw, hψ ()⟩

end Checks.Strength.Transport

namespace Checks.Strength.Base.ck1_0.Transport

variable {Context : Type} [Nonempty Context]

section CorePart

variable {EA EB CommA CommB : Type}

/-- Frozen: a chain's claim at its last record, conjoined there. -/
def LiftChain.andScheme {EA CommA EB CommB : Type} {CA : _root_.Factoring.Record EA → CommA}
    {ψ : _root_.Factoring.Record EA → Prop} (prev : LiftChain EA CommA CA ψ) (embed : CommA → EB)
    {φ : _root_.Factoring.Claim EB Context} (W : Type) (Chk : _root_.Factoring.Record EB → W → Prop)
    (hChkφ : ∀ w ξ, φ w ξ ↔ ∃ t, Chk w t)
    (Γ : _root_.Factoring.Commitment (_root_.Factoring.prefixGrowth EB) CommB) :
    Base.ck1_0.Factoring.Scheme Γ
      (_root_.Checks.Strength.Base.ck3.Monimic.Composition.Claim.and (_root_.Factoring.liftedClaim embed CA ψ) φ) :=
  liftingChainScheme embed CA prev.verifierOf
    (Checks.Strength.Transport.LiftChain.verifierOf_spec prev).1
    (Checks.Strength.Transport.LiftChain.verifierOf_spec prev).2 W Chk hChkφ Γ

variable {Comm : Type}

/-- Frozen: a scheme packaged as a bare verifier. -/
def schemeVerifier {Γ : _root_.Factoring.Commitment (_root_.Factoring.prefixGrowth EB) Comm}
    {φ : _root_.Factoring.Claim EB Context} (S : Base.ck1_0.Factoring.Scheme Γ φ) : Verifier Comm :=
  ⟨S.Proof, S.V⟩

end CorePart

/-! ### Bridges: the frozen lifting constructions and their successors -/

section Bridges

variable {EA EB CommA CommB : Type}

omit [Nonempty Context] in
theorem liftedClaim_checker.bridge (embed : CommA → EB) (CA : _root_.Factoring.Record EA → CommA)
    {ψ : _root_.Factoring.Record EA → Prop} (S : Verifier CommA)
    (hcomplete : ∀ wA, ψ wA → ∃ c, S.V (CA wA) c)
    (himageSound : ∀ h c, S.V h c → ∃ wA, CA wA = h ∧ ψ wA) (w : _root_.Factoring.Record EB)
    (ξ : Context) :
    liftedClaim_checker embed CA S hcomplete himageSound w ξ =
      _root_.Factoring.liftedClaim_checker embed CA S.V hcomplete himageSound w ξ :=
  rfl

omit [Nonempty Context] in
theorem liftingScheme.bridge (embed : CommA → EB) (CA : _root_.Factoring.Record EA → CommA)
    {ψ : _root_.Factoring.Record EA → Prop} (S : Verifier CommA)
    (hcomplete : ∀ wA, ψ wA → ∃ c, S.V (CA wA) c)
    (himageSound : ∀ h c, S.V h c → ∃ wA, CA wA = h ∧ ψ wA)
    (Γ : _root_.Factoring.Commitment (_root_.Factoring.prefixGrowth EB) CommB) :
    (liftingScheme (Context := Context) embed CA S hcomplete himageSound Γ).toNew =
      _root_.Checks.Strength.Base.ck5.Transport.liftingScheme (Context := Context) embed CA S.V hcomplete himageSound Γ :=
  rfl

omit [Nonempty Context] in
theorem liftingChain_checker.bridge (embed : CommA → EB) (CA : _root_.Factoring.Record EA → CommA)
    {ψ : _root_.Factoring.Record EA → Prop} (S : Verifier CommA)
    (hcomplete : ∀ wA, ψ wA → ∃ c, S.V (CA wA) c)
    (himageSound : ∀ h c, S.V h c → ∃ wA, CA wA = h ∧ ψ wA)
    {φ : _root_.Factoring.Claim EB Context} (W : Type)
    (Chk : _root_.Factoring.Record EB → W → Prop)
    (hChkφ : ∀ w ξ, φ w ξ ↔ ∃ t, Chk w t) (w : _root_.Factoring.Record EB) (ξ : Context) :
    liftingChain_checker embed CA S hcomplete himageSound W Chk hChkφ w ξ =
      _root_.Factoring.liftingChain_checker embed CA S.V hcomplete himageSound W Chk hChkφ w ξ :=
  rfl

omit [Nonempty Context] in
theorem liftingChainScheme.bridge (embed : CommA → EB) (CA : _root_.Factoring.Record EA → CommA)
    {ψ : _root_.Factoring.Record EA → Prop} (S : Verifier CommA)
    (hcomplete : ∀ wA, ψ wA → ∃ c, S.V (CA wA) c)
    (himageSound : ∀ h c, S.V h c → ∃ wA, CA wA = h ∧ ψ wA)
    {φ : _root_.Factoring.Claim EB Context} (W : Type)
    (Chk : _root_.Factoring.Record EB → W → Prop)
    (hChkφ : ∀ w ξ, φ w ξ ↔ ∃ t, Chk w t)
    (Γ : _root_.Factoring.Commitment (_root_.Factoring.prefixGrowth EB) CommB) :
    (liftingChainScheme embed CA S hcomplete himageSound W Chk hChkφ Γ).toNew =
      _root_.Checks.Strength.Base.ck3.Transport.liftingChainScheme embed CA S.V hcomplete himageSound W Chk hChkφ Γ :=
  rfl

omit [Nonempty Context] in
/-- The frozen conjoined chain scheme accepts at a committed value exactly
    when its successor does. -/
theorem LiftChain.andScheme.bridge {CA : _root_.Factoring.Record EA → CommA}
    {ψ : _root_.Factoring.Record EA → Prop} (prev : LiftChain EA CommA CA ψ) (embed : CommA → EB)
    {φ : _root_.Factoring.Claim EB Context} (W : Type) (Chk : _root_.Factoring.Record EB → W → Prop)
    (hChkφ : ∀ w ξ, φ w ξ ↔ ∃ t, Chk w t)
    (Γ : _root_.Factoring.Commitment (_root_.Factoring.prefixGrowth EB) CommB) (h : CommB) :
    (∃ c, (LiftChain.andScheme prev embed W Chk hChkφ Γ).V h c) ↔
      ∃ c, (_root_.Checks.Strength.Base.ck3.Transport.LiftChain.andScheme (LiftChain.toNew prev) embed W Chk hChkφ Γ).V h c := by
  have hb := LiftChain.verifierOf.bridge prev
  constructor
  · rintro ⟨⟨w, ⟨⟨h', cS⟩, t⟩, π⟩, ⟨⟨hm, hv⟩, ht⟩, hπ⟩
    obtain ⟨cS', hv'⟩ := (hb h').mp ⟨cS, hv⟩
    exact ⟨⟨w, ⟨⟨h', cS'⟩, t⟩, π⟩, ⟨⟨hm, hv'⟩, ht⟩, hπ⟩
  · rintro ⟨⟨w, ⟨⟨h', cS⟩, t⟩, π⟩, ⟨⟨hm, hv⟩, ht⟩, hπ⟩
    obtain ⟨cS', hv'⟩ := (hb h').mpr ⟨cS, hv⟩
    exact ⟨⟨w, ⟨⟨h', cS'⟩, t⟩, π⟩, ⟨⟨hm, hv'⟩, ht⟩, hπ⟩

variable {Comm : Type}

omit [Nonempty Context] in
theorem schemeVerifier.bridge {Γ : _root_.Factoring.Commitment (_root_.Factoring.prefixGrowth EB) Comm}
    {φ : _root_.Factoring.Claim EB Context} (S : Base.ck1_0.Factoring.Scheme Γ φ) :
    (schemeVerifier S).V = _root_.Checks.Strength.Base.ck5.Transport.schemeVerifier S.toNew :=
  rfl

end Bridges

end Checks.Strength.Base.ck1_0.Transport

section

open Factoring Log
open Log.QueryProof
open Log.Window

namespace Checks.Strength.Base.ck1_0.Instance.Window

variable {Entry Context : Type}

variable {M : Type} (Γm : FoldMonoid M) {V : Type}

variable {Comm : Type} (Γ : Factoring.Commitment (prefixGrowth Entry) Comm)

variable (Op : BlockOpener Comm M)

/-- Frozen: the window-summary scheme. -/
def windowScheme (D : Decomposition) (Context : Type) (μ : Entry → M) (finalize : M → V)
    (a b : Nat) (v : V) (P : Block → Prop) (hc : OpeningCompleteOn Γm Γ Op μ P)
    (hP : ∀ a b, ∀ blk ∈ D.cover a b, P blk) :
    Checks.Strength.Base.ck1_0.Factoring.Scheme Γ (windowClaim Γm Context μ finalize a b v) where
  Proof := List (Block × M)
  V := fun h c =>
    c.map Prod.fst = D.cover a b ∧
      (∀ p ∈ c, Op.openBlock h p.1 p.2) ∧
      finalize (c.foldl (fun acc p => Γm.op acc p.2) Γm.e) = v
  completeness := by
    intro w ξ hφ
    obtain ⟨hble, heq⟩ := hφ
    refine ⟨(D.cover a b).map (fun blk => (blk, blockFold Γm μ w blk)), ?_, ?_, ?_⟩
    · have hid : ∀ l : List Block,
          (l.map (fun blk => (blk, blockFold Γm μ w blk))).map Prod.fst = l := by
        intro l
        induction l with
        | nil => rfl
        | cons x xs ih => simp [ih]
      exact hid (D.cover a b)
    · intro p hp
      rw [List.mem_map] at hp
      obtain ⟨blk, hblk, hpblk⟩ := hp
      subst hpblk
      have hpresent : blk.1 + blk.2 ≤ w.length :=
        Nat.le_trans ((D.pinsEnd a b).1 blk hblk) hble
      exact hc w blk (hP a b blk hblk) hpresent
    · rw [List.foldl_map]
      show finalize ((D.cover a b).foldl (fun acc blk => Γm.op acc (blockFold Γm μ w blk)) Γm.e) = v
      rw [cover_fold_eq_rangeFold Γm μ D w a b]
      exact heq

/-- Frozen: the prefix scheme. -/
def prefixScheme (Context : Type) (μ : Entry → M) (finalize : M → V) (b : Nat) (v : V)
    (hc : OpeningCompleteOn Γm Γ Op μ Aligned) :
    Checks.Strength.Base.ck1_0.Factoring.Scheme Γ (queryClaim Γm μ finalize Context b v) :=
  Checks.Strength.Base.ck1_0.Instance.Window.windowScheme Γm Γ Op binaryCover Context μ finalize 0 b v Aligned hc binaryCover_aligned

end Checks.Strength.Base.ck1_0.Instance.Window

end

section

open Factoring Log
open Log.QueryProof
open Log.Window
open Log.Positional
open Log.PositionalWindow

namespace Checks.Strength.Base.ck1_0.Instance.PositionalWindow

variable {Entry Context : Type}

variable {M : Nat → Nat → Type} (Γm : PositionalMonoid M) {V : Type}

variable {Comm : Type} (Γ : Factoring.Commitment (Factoring.prefixGrowth Entry) Comm)

variable (Op : BlockOpener Comm M)

/-- Frozen: the positional window-summary scheme. -/
def positionalWindowScheme (D : Decomposition) (Context : Type) (μ : PositionalMeasure M Entry)
    (finalize : ∀ {a b : Nat}, M a b → V) (a b : Nat) (v : V) (P : Block → Prop)
    (hc : OpeningCompleteOn Γm Γ Op μ P) (hP : ∀ a b, ∀ blk ∈ D.cover a b, P blk) :
    Checks.Strength.Base.ck1_0.Factoring.Scheme Γ (positionalWindowClaim Γm Context μ finalize a b v) where
  Proof := List (Σ blk : Block, M blk.1 (blk.1 + blk.2))
  V := fun h c =>
    c.map Sigma.fst = D.cover a b ∧
      (∀ p ∈ c, Op.openBlock h p.1 p.2) ∧
      ∃ (hcons : Consecutive ((c.filter (fun p => 0 < p.1.2)).map Sigma.fst) a)
        -- The base elaborated this sum's `Zero` without Mathlib in scope.
        (heq : a + @List.sum Nat _ Zero.ofOfNat0
          ((c.filter (fun p => 0 < p.1.2)).map (fun p => p.1.2)) = b),
        finalize (castEnd heq (recombine Γm (c.filter (fun p => 0 < p.1.2)) a hcons)) = v
  completeness := by
    intro w ξ hφ
    obtain ⟨hab, hble, heqv⟩ := hφ
    have hpresent : ∀ blk ∈ D.cover a b, blk.1 + blk.2 ≤ w.length :=
      fun blk hblk => Nat.le_trans ((D.pinsEnd a b).1 blk hblk) hble
    refine ⟨buildCert Γm μ w (D.cover a b) hpresent, buildCert_map_fst Γm μ w (D.cover a b) hpresent,
      buildCert_open Γm Γ Op μ w P hc (D.cover a b) hpresent (hP a b), ?_⟩
    obtain ⟨hcons, heq, hrec⟩ := recombine_cover_eq Γm D μ w a b hab hble
      (buildCert Γm μ w (D.cover a b) hpresent) (buildCert_map_fst Γm μ w (D.cover a b) hpresent)
      (buildCert_honest Γm μ w (D.cover a b) hpresent)
    exact ⟨hcons, heq, by rw [hrec]; exact heqv⟩

end Checks.Strength.Base.ck1_0.Instance.PositionalWindow

end

section

open Factoring Log
open Log.QueryProof
open Log.Window (Block Aligned Consecutive Decomposition binaryCover binaryCover_aligned
  binaryCover_prefix_bound)
open Log.PositionalWindow
open Log.Positional
open Log.PositionalBoundary (CompactRange compactMonoid compactMeasure compactRange_prefix_le)
open Log.Consistency

namespace Checks.Strength.Base.ck1_0.Instance.Consistency

variable {Entry Comm Dg : Type}

variable (Γ : Factoring.Commitment (prefixGrowth Entry) Comm)
  (Op : Log.PositionalWindow.BlockOpener Comm (CompactRange Dg))

/-- Frozen: the compact-range prefix scheme. -/
def compactPrefixScheme (Context : Type) (comb : Dg → Dg → Dg) (leafOf : Entry → Dg) (n : Nat)
    (v : List (Block × Dg))
    (hc : Log.PositionalWindow.OpeningCompleteOn (compactMonoid comb) Γ Op
      (compactMeasure leafOf) Aligned) :
    Checks.Strength.Base.ck1_0.Factoring.Scheme Γ (compactPrefixClaim Context comb leafOf n v) :=
  Checks.Strength.Base.ck1_0.Instance.PositionalWindow.positionalWindowScheme (compactMonoid comb) Γ Op binaryCover Context (compactMeasure leafOf)
    compactFinalize 0 n v Aligned hc binaryCover_aligned

end Checks.Strength.Base.ck1_0.Instance.Consistency

end

section

open Factoring Log
open Evidence

namespace Checks.Strength.Base.ck1_0.Docimastic

variable {Payload Entry Context : Type}

/-- Frozen: a scheme discharges a part's binding claim at its own log. -/
def Discharges {Comm : Type} {a : Node Payload}
    (Γ : Factoring.Commitment (prefixGrowth Entry) Comm) (φ_bind : Claim Entry Context)
    (ρ : RecordRealization Payload Entry a) (S : Checks.Strength.Base.ck1_0.Factoring.Scheme Γ φ_bind)
    (m : Node Payload) : Prop :=
  Checks.Strength.Base.ck1_0.Factoring.SnapshotSound S ∧ ∃ c, S.V (Γ.C (ρ.recordOf m)) c

end Checks.Strength.Base.ck1_0.Docimastic

end

/-! ### Bridges: the frozen bounded schemes and their successors -/

section

open Factoring Log.QueryProof Log.Window Log

namespace Checks.Strength.Base.ck1_0.Instance.Window

variable {Entry : Type} {M : Type} (Γm : FoldMonoid M) {V : Type} {Comm : Type}
  (Γ : Factoring.Commitment (prefixGrowth Entry) Comm) (Op : BlockOpener Comm M)

theorem windowScheme.bridge (D : Decomposition) (Context : Type) (μ : Entry → M) (finalize : M → V)
    (a b : Nat) (v : V) (P : Block → Prop) (hc : OpeningCompleteOn Γm Γ Op μ P)
    (hP : ∀ a b, ∀ blk ∈ D.cover a b, P blk) :
    (windowScheme Γm Γ Op D Context μ finalize a b v P hc hP).toNew =
      _root_.Log.Window.windowScheme Γm Γ Op D Context μ finalize a b v P hc hP :=
  rfl

theorem prefixScheme.bridge (Context : Type) (μ : Entry → M) (finalize : M → V) (b : Nat) (v : V)
    (hc : OpeningCompleteOn Γm Γ Op μ Aligned) :
    (prefixScheme Γm Γ Op Context μ finalize b v hc).toNew =
      _root_.Log.Window.prefixScheme Γm Γ Op Context μ finalize b v hc :=
  rfl

end Checks.Strength.Base.ck1_0.Instance.Window

end

section

open Factoring Log.QueryProof Log.Window Log.Positional Log.PositionalWindow Log

namespace Checks.Strength.Base.ck1_0.Instance.PositionalWindow

variable {Entry : Type} {M : Nat → Nat → Type} (Γm : PositionalMonoid M) {V : Type} {Comm : Type}
  (Γ : Factoring.Commitment (Factoring.prefixGrowth Entry) Comm) (Op : BlockOpener Comm M)

theorem positionalWindowScheme.bridge (D : Decomposition) (Context : Type)
    (μ : PositionalMeasure M Entry) (finalize : ∀ {a b : Nat}, M a b → V) (a b : Nat) (v : V)
    (P : Block → Prop) (hc : OpeningCompleteOn Γm Γ Op μ P)
    (hP : ∀ a b, ∀ blk ∈ D.cover a b, P blk) :
    (positionalWindowScheme Γm Γ Op D Context μ finalize a b v P hc hP).toNew =
      _root_.Log.PositionalWindow.positionalWindowScheme Γm Γ Op D Context μ finalize a b v P
        hc hP :=
  rfl

end Checks.Strength.Base.ck1_0.Instance.PositionalWindow

end

section

open Factoring Log.Window Log.PositionalWindow Log.PositionalBoundary Log.Consistency Log

namespace Checks.Strength.Base.ck1_0.Instance.Consistency

variable {Entry Comm Dg : Type} (Γ : Factoring.Commitment (prefixGrowth Entry) Comm)
  (Op : Log.PositionalWindow.BlockOpener Comm (CompactRange Dg))

theorem compactPrefixScheme.bridge (Context : Type) (comb : Dg → Dg → Dg) (leafOf : Entry → Dg)
    (n : Nat) (v : List (Block × Dg))
    (hc : Log.PositionalWindow.OpeningCompleteOn (compactMonoid comb) Γ Op
      (compactMeasure leafOf) Aligned) :
    (compactPrefixScheme Γ Op Context comb leafOf n v hc).toNew =
      _root_.Log.Consistency.compactPrefixScheme Γ Op Context comb leafOf n v hc :=
  rfl

end Checks.Strength.Base.ck1_0.Instance.Consistency

end

section

open Factoring Evidence Log

namespace Checks.Strength.Base.ck1_0.Docimastic

variable {Payload Entry Context : Type}

theorem Discharges.bridge {Comm : Type} {a : Node Payload}
    (Γ : Factoring.Commitment (prefixGrowth Entry) Comm) (φ_bind : Claim Entry Context)
    (ρ : RecordRealization Payload Entry a) (S : Checks.Strength.Base.ck1_0.Factoring.Scheme Γ φ_bind)
    (m : Node Payload) :
    Discharges Γ φ_bind ρ S m ↔ _root_.Evidence.Discharges Γ φ_bind ρ S.toNew m :=
  and_congr_left' (Checks.Strength.Base.ck1_0.Factoring.SnapshotSound.bridge S)

end Checks.Strength.Base.ck1_0.Docimastic

end

/-! ## Strength, checkpoint 1.0: the base statements over the frozen copies

Each theorem below states a registered, guarded or cited base statement over
the frozen copies, verbatim, and proves it from the declaration at the tip
through the bridges. -/

section

open Factoring Log

namespace Checks.Strength

variable {Entry Context : Type}

theorem Factoring.characterization_oracle {Comm : Type} (Γ : Commitment (prefixGrowth Entry) Comm)
    (φ : Claim Entry Context) :
    (∃ S : Base.ck1_0.Factoring.Scheme Γ φ, Base.ck1_0.Factoring.EnduringSound S) ↔
      Determined φ ∧ Monotone (prefixGrowth Entry) φ :=
  Base.ck1_0.Factoring.exists_enduring.trans (_root_.Log.characterization_oracle Γ φ)

theorem Factoring.snapshot_oracle {Comm : Type} (Γ : Commitment (prefixGrowth Entry) Comm)
    (φ : Claim Entry Context) :
    (∃ S : Base.ck1_0.Factoring.Scheme Γ φ, Base.ck1_0.Factoring.SnapshotSound S) ↔ Determined φ :=
  Base.ck1_0.Factoring.exists_snapshot.trans (_root_.Log.snapshot_oracle Γ φ)

theorem Factoring.endurance_construction {Comm : Type} (Γ : Commitment (prefixGrowth Entry) Comm)
    (φ : Claim Entry Context) (hd : Determined φ)
    (hm : Monotone (prefixGrowth Entry) φ) :
    ∃ S : Base.ck1_0.Factoring.Scheme Γ φ, Base.ck1_0.Factoring.EnduringSound S :=
  Base.ck1_0.Factoring.exists_enduring.mpr (_root_.Log.endurance_construction Γ φ hd hm)

theorem Factoring.endurance_iff_monotone {Comm : Type} (Γ : Commitment (prefixGrowth Entry) Comm)
    (φ : Claim Entry Context) (hd : Determined φ) :
    (∃ S : Base.ck1_0.Factoring.Scheme Γ φ, Base.ck1_0.Factoring.EnduringSound S) ↔
      Monotone (prefixGrowth Entry) φ :=
  Base.ck1_0.Factoring.exists_enduring.trans (_root_.Log.endurance_iff_monotone Γ φ hd)

theorem Factoring.determination_gate {Comm : Type} {Γ : Commitment (prefixGrowth Entry) Comm}
    {φ : Claim Entry Context} (hnd : ¬ Determined φ) :
    ¬ ∃ S : Base.ck1_0.Factoring.Scheme Γ φ, Base.ck1_0.Factoring.SnapshotSound S :=
  fun h => _root_.Log.determination_gate hnd (Base.ck1_0.Factoring.exists_snapshot.mp h)

theorem Factoring.eon_trilemma_impossibility {Comm : Type}
    (Γ : Commitment (prefixGrowth Entry) Comm) (φ : Claim Entry Context)
    (hnm : ¬ Monotone (prefixGrowth Entry) φ) :
    ¬ ∃ S : Base.ck1_0.Factoring.Scheme Γ φ, Base.ck1_0.Factoring.EnduringSound S :=
  fun h => _root_.Log.eon_trilemma_impossibility Γ φ hnm (Base.ck1_0.Factoring.exists_enduring.mp h)

theorem Factoring.asOf_enduring {Comm : Type} (Γ : Commitment (prefixGrowth Entry) Comm)
    (φ : Claim Entry Context) (hd : Determined φ) (w_t : Record Entry) :
    ∃ S : Base.ck1_0.Factoring.Scheme Γ (Base.ck4.Factoring.asOf w_t φ),
      Base.ck1_0.Factoring.EnduringSound S :=
  Base.ck1_0.Factoring.exists_enduring.mpr (_root_.Log.asOf_enduring Γ φ hd w_t)

theorem Factoring.enduringSound_snapshotSound {Comm : Type}
    {Γ : Commitment (prefixGrowth Entry) Comm} {φ : Claim Entry Context}
    {S : Base.ck1_0.Factoring.Scheme Γ φ} (h : Base.ck1_0.Factoring.EnduringSound S) :
    Base.ck1_0.Factoring.SnapshotSound S :=
  (Base.ck1_0.Factoring.SnapshotSound.bridge S).mpr
    (_root_.Factoring.enduringSound_snapshotSound ((Base.ck1_0.Factoring.EnduringSound.bridge S).mp h))

end Checks.Strength

end

section

open Factoring Log

namespace Checks.Strength

variable {Entry Context : Type}

theorem Monimic.Cells.undetermined_cell_empty {Comm : Type}
    (Γ : Factoring.Commitment (prefixGrowth Entry) Comm) (φ : Claim Entry Context)
    (hnd : ¬ Factoring.Determined φ) :
    ¬ ∃ S : Base.ck1_0.Factoring.Scheme Γ φ, Base.ck1_0.Factoring.SnapshotSound S :=
  fun h => _root_.Factoring.determination_face hnd Γ.C (reach := Eq) (fun _ => rfl)
    (Base.ck1_0.Factoring.exists_snapshot.mp h)

theorem Monimic.Cells.undetermined_cell_empty_nonmonotone {Comm : Type}
    (Γ : Factoring.Commitment (prefixGrowth Entry) Comm) (φ : Claim Entry Context)
    (hnd : ¬ Factoring.Determined φ) (_hnm : ¬ Factoring.Monotone (prefixGrowth Entry) φ) :
    ¬ ∃ S : Base.ck1_0.Factoring.Scheme Γ φ, Base.ck1_0.Factoring.SnapshotSound S :=
  fun h => _root_.Factoring.determination_face hnd Γ.C (reach := Eq) (fun _ => rfl)
    (Base.ck1_0.Factoring.exists_snapshot.mp h)

end Checks.Strength

end

section

open Factoring Log

namespace Checks.Strength

variable {Entry Context : Type}

theorem Instance.Identity.no_enduring_scheme_for_view_consistency {Comm : Type}
    (Γ : Factoring.Commitment (prefixGrowth Entry) Comm)
    (tag : Entry → Bool) (e1 e2 : Entry) (h1 : tag e1 = true) (h2 : tag e2 = false)
    (hne : e1 ≠ e2) (ξ : Context) :
    ¬ ∃ S : Base.ck1_0.Factoring.Scheme Γ (splitClaim (Context := Context) tag),
      Base.ck1_0.Factoring.EnduringSound S :=
  fun h => _root_.Factoring.no_enduring_scheme_for_view_consistency Γ tag e1 e2 h1 h2 hne ξ
    (Base.ck1_0.Factoring.exists_enduring.mp h)

theorem Instance.Identity.oneView_agreement_no_scheme {e1 e2 : Entry} (hne : e1 ≠ e2) {Comm : Type}
    (Γ : Factoring.Commitment (prefixGrowth Entry) Comm) :
    ¬ ∃ S : Base.ck1_0.Factoring.Scheme Γ (Context := Record Entry) (fun w ξ => viewsConsistent w ξ),
      Base.ck1_0.Factoring.SnapshotSound S :=
  fun h => _root_.Factoring.oneView_agreement_no_scheme hne Γ
    (Base.ck1_0.Factoring.exists_snapshot.mp h)

theorem Instance.Identity.divergence_enduring {Comm : Type}
    (Γ : Factoring.Commitment (prefixGrowth Entry) Comm) (tag : Entry → Bool) :
    ∃ S : Base.ck1_0.Factoring.Scheme Γ (splitDiverge (Context := Context) tag),
      Base.ck1_0.Factoring.EnduringSound S :=
  Base.ck1_0.Factoring.exists_enduring.mpr (_root_.Factoring.divergence_enduring Γ tag)

theorem Instance.Identity.splitClaim_snapshot {Comm : Type}
    (Γ : Factoring.Commitment (prefixGrowth Entry) Comm) (tag : Entry → Bool) :
    ∃ S : Base.ck1_0.Factoring.Scheme Γ (splitClaim (Context := Context) tag),
      Base.ck1_0.Factoring.SnapshotSound S :=
  Base.ck1_0.Factoring.exists_snapshot.mpr (_root_.Factoring.splitClaim_snapshot Γ tag)

end Checks.Strength

end

section

open Factoring Log.QueryProof Log

namespace Checks.Strength

variable {Entry Context : Type}

theorem Instance.QueryProof.queryClaim_enduring_exists {M : Type} (Γm : FoldMonoid M)
    (μ : Entry → M) {V : Type} (finalize : M → V) {Comm : Type}
    (Γ : Factoring.Commitment (prefixGrowth Entry) Comm) (b : Nat) (v : V) :
    ∃ S : Base.ck1_0.Factoring.Scheme Γ (queryClaim Γm μ finalize Context b v),
      Base.ck1_0.Factoring.EnduringSound S :=
  Base.ck1_0.Factoring.exists_enduring.mpr
    (_root_.Log.QueryProof.queryClaim_enduring_exists Γm μ finalize Γ b v)

theorem Instance.QueryProof.refutationAbsence_enduring_exists [Nonempty Context]
    (refutes : Entry → Bool) {Comm : Type} (Γ : Factoring.Commitment (prefixGrowth Entry) Comm)
    (b : Nat) :
    ∃ S : Base.ck1_0.Factoring.Scheme Γ (refutationAbsenceClaim (Context := Context) refutes b),
      Base.ck1_0.Factoring.EnduringSound S :=
  Base.ck1_0.Factoring.exists_enduring.mpr
    (_root_.Log.QueryProof.refutationAbsence_enduring_exists refutes Γ b)

theorem Instance.QueryProof.isTip_no_enduring_scheme {Comm : Type}
    (Γ : Factoring.Commitment (prefixGrowth Entry) Comm) (w₀ : Record Entry) (e : Entry)
    (ξ : Context) :
    ¬ ∃ S : Base.ck1_0.Factoring.Scheme Γ (isTip (Context := Context) w₀), Base.ck1_0.Factoring.EnduringSound S :=
  fun h => _root_.Log.QueryProof.isTip_no_enduring_scheme Γ w₀ e ξ
    (Base.ck1_0.Factoring.exists_enduring.mp h)

end Checks.Strength

end

section

open Factoring Effective Log

namespace Checks.Strength

theorem Effective.Necessity.drop_permanence {Entry Context : Type} [Primcodable Entry]
    (e : Entry) (ξ : Context) :
    ∃ φ : Claim Entry Context,
      Factoring.Verifiable computable (inferInstance : Primcodable (Record Entry))
        (idCommitment (Entry := Entry)).C Eq φ ∧
      ¬ ∃ S : Base.ck1_0.Factoring.Scheme (idCommitment (Entry := Entry)) φ,
        Base.ck1_0.Factoring.EnduringSound S :=
  let ⟨φ, h1, h2⟩ := _root_.Effective.Necessity.drop_permanence (Context := Context) e ξ
  ⟨φ, h1, fun h => h2 (Base.ck1_0.Factoring.exists_enduring.mp h)⟩

theorem Effective.Necessity.drop_checkability {Entry Context : Type} [Denumerable Entry]
    [Nonempty Context] :
    ∃ φ : Claim Entry Context,
      (∃ S : Base.ck1_0.Factoring.Scheme (idCommitment (Entry := Entry)) φ,
        Base.ck1_0.Factoring.EnduringSound S) ∧
      ¬ Factoring.Verifiable computable (inferInstance : Primcodable (Record Entry))
        (idCommitment (Entry := Entry)).C (prefixGrowth Entry).grow φ :=
  let ⟨φ, h1, h2⟩ := _root_.Effective.Necessity.drop_checkability (Entry := Entry) (Context := Context)
  ⟨φ, Base.ck1_0.Factoring.exists_enduring.mpr h1, h2⟩

theorem Effective.Necessity.context_factor_live {Entry Context : Type} {Comm : Type}
    (Γ : Factoring.Commitment (prefixGrowth Entry) Comm) (hnt : ∃ ξ ξ' : Context, ξ ≠ ξ') :
    ∃ φ : Claim Entry Context, Factoring.Monotone (prefixGrowth Entry) φ ∧
      ¬ ∃ S : Base.ck1_0.Factoring.Scheme Γ φ, Base.ck1_0.Factoring.SnapshotSound S :=
  let ⟨φ, h1, h2⟩ := _root_.Effective.Necessity.context_factor_live Γ hnt
  ⟨φ, h1, fun h => h2 (Base.ck1_0.Factoring.exists_snapshot.mp h)⟩

theorem Effective.Necessity.drop_context_unsound {Entry Context : Type} [Primcodable Entry]
    (hnt : ∃ ξ ξ' : Context, ξ ≠ ξ') :
    ∃ (φ : Claim Entry Context) (ξ₀ : Context),
      Factoring.Verifiable computable (inferInstance : Primcodable (Record Entry))
        (idCommitment (Entry := Entry)).C (prefixGrowth Entry).grow
        (fun w (_ : Context) => φ w ξ₀) ∧
      ¬ ∃ S : Base.ck1_0.Factoring.Scheme (idCommitment (Entry := Entry)) φ,
        Base.ck1_0.Factoring.SnapshotSound S :=
  let ⟨φ, ξ₀, h1, h2⟩ := _root_.Effective.Necessity.drop_context_unsound (Entry := Entry) hnt
  ⟨φ, ξ₀, h1, fun h => h2 (Base.ck1_0.Factoring.exists_snapshot.mp h)⟩

end Checks.Strength

end

section

open Factoring Log.QueryProof Log.Window Log.Positional Log
  Log.PositionalGrammar

namespace Checks.Strength

variable {Entry Context : Type} {M : Nat → Nat → Type} (Γm : PositionalMonoid M) {V : Type}

theorem Monimic.PositionalGrammar.checkedFixed_sound {Comm : Type}
    (Γ : Factoring.Commitment (prefixGrowth Entry) Comm)
    (μ : PositionalMeasure M Entry) (finalize : ∀ {a b : Nat}, M a b → V) (a b : Nat) (v : V) :
    Factoring.Determined (Base.ck6b.Monimic.PositionalGrammar.denote Context
        (Base.ck6b.Monimic.PositionalGrammar.PositionalTerm.checkedFixed (Γm := Γm) μ finalize a b v)) ∧
      Factoring.Monotone (prefixGrowth Entry)
        (Base.ck6b.Monimic.PositionalGrammar.denote Context
          (Base.ck6b.Monimic.PositionalGrammar.PositionalTerm.checkedFixed (Γm := Γm) μ finalize a b v)) ∧
      ∃ S : Base.ck1_0.Factoring.Scheme Γ
          (Base.ck6b.Monimic.PositionalGrammar.denote Context
            (Base.ck6b.Monimic.PositionalGrammar.PositionalTerm.checkedFixed (Γm := Γm) μ finalize a b v)),
        Base.ck1_0.Factoring.EnduringSound S :=
  let ⟨hd, hm⟩ := _root_.Effective.PositionalHonest.term_positive_sound
    (_root_.Log.PositionalGrammar.PositionalTerm.checkedFixed (Context := Context) (Γm := Γm)
      μ finalize a b v)
  ⟨hd rfl, hm rfl, Base.ck1_0.Factoring.exists_enduring.mpr
    ((_root_.Factoring.non_crossing_hidden_oracle_G Γ _).mpr ⟨hd rfl, hm rfl⟩)⟩

end Checks.Strength

end

section

open Factoring Log.QueryProof Log.Window Log

namespace Checks.Strength

variable {Entry : Type} {M : Type} (Γm : FoldMonoid M) {V : Type} {Comm : Type}
  (Γ : Factoring.Commitment (prefixGrowth Entry) Comm) (Op : BlockOpener Comm M)

theorem Instance.Window.windowScheme_certLen (D : Decomposition) (Context : Type) (μ : Entry → M)
    (finalize : M → V) (a b : Nat) (v : V) (P : Block → Prop)
    (hc : OpeningCompleteOn Γm Γ Op μ P) (hP : ∀ a b, ∀ blk ∈ D.cover a b, P blk) (h : Comm)
    (c : List (Block × M))
    (hacc : (Base.ck1_0.Instance.Window.windowScheme Γm Γ Op D Context μ finalize a b v P hc hP).V h c) :
    c.length ≤ D.bound a b :=
  _root_.Log.Window.windowScheme_certLen Γm Γ Op D Context μ finalize a b v P hc hP h c hacc

theorem Instance.Window.prefixScheme_certLen (Context : Type) (μ : Entry → M) (finalize : M → V)
    (b : Nat) (v : V) (hc : OpeningCompleteOn Γm Γ Op μ Aligned) (h : Comm) (c : List (Block × M))
    (hacc : (Base.ck1_0.Instance.Window.prefixScheme Γm Γ Op Context μ finalize b v hc).V h c) :
    c.length ≤ Nat.log2 b + 1 :=
  _root_.Log.Window.prefixScheme_certLen Γm Γ Op Context μ finalize b v hc h c hacc

omit Γm Γ Op in
theorem Instance.Window.refutationAbsence_certLen (Context : Type) (refutes : Entry → Bool) (b : Nat)
    {Comm : Type} (Γ : Factoring.Commitment (prefixGrowth Entry) Comm)
    (Op : BlockOpener Comm (List Entry))
    (hc : OpeningCompleteOn (listMonoid Entry) Γ Op (refuteMeasure refutes) Aligned)
    (h : Comm) (c : List (Block × List Entry))
    (hacc : (Base.ck1_0.Instance.Window.prefixScheme (listMonoid Entry) Γ Op Context (refuteMeasure refutes)
      List.isEmpty b true hc).V h c) :
    c.length ≤ Nat.log2 b + 1 :=
  _root_.Log.Window.refutationAbsence_certLen Context refutes b Γ Op hc h c hacc

end Checks.Strength

end

section

open Factoring Log.QueryProof Log.Window Log.Positional Log.PositionalWindow Log

namespace Checks.Strength

variable {Entry : Type} {M : Nat → Nat → Type} (Γm : PositionalMonoid M) {V : Type} {Comm : Type}
  (Γ : Factoring.Commitment (Factoring.prefixGrowth Entry) Comm) (Op : BlockOpener Comm M)

theorem Instance.PositionalWindow.positionalWindowScheme_enduringSound (D : Decomposition)
    (Context : Type) (μ : PositionalMeasure M Entry) (finalize : ∀ {a b : Nat}, M a b → V)
    (a b : Nat) (v : V) (P : Block → Prop) (hc : OpeningCompleteOn Γm Γ Op μ P)
    (hP : ∀ a b, ∀ blk ∈ D.cover a b, P blk) (H : OpeningSound Γm Γ Op μ) :
    Base.ck1_0.Factoring.EnduringSound
      (Base.ck1_0.Instance.PositionalWindow.positionalWindowScheme Γm Γ Op D Context μ finalize a b v P
        hc hP) :=
  (Base.ck1_0.Factoring.EnduringSound.bridge _).mpr
    (_root_.Log.PositionalWindow.positionalWindowScheme_enduringSound Γm Γ Op D Context μ
      finalize a b v P hc hP H)

theorem Instance.PositionalWindow.positionalWindowScheme_certLen (D : Decomposition) (Context : Type)
    (μ : PositionalMeasure M Entry) (finalize : ∀ {a b : Nat}, M a b → V) (a b : Nat) (v : V)
    (P : Block → Prop) (hc : OpeningCompleteOn Γm Γ Op μ P) (hP : ∀ a b, ∀ blk ∈ D.cover a b, P blk)
    (h : Comm) (c : List (Σ blk : Block, M blk.1 (blk.1 + blk.2)))
    (hacc : (Base.ck1_0.Instance.PositionalWindow.positionalWindowScheme Γm Γ Op D Context μ finalize a b v P
      hc hP).V h c) :
    c.length ≤ D.bound a b :=
  _root_.Log.PositionalWindow.positionalWindowScheme_certLen Γm Γ Op D Context μ finalize a b v
    P hc hP h c hacc

theorem Instance.PositionalWindow.positionalWindowScheme_certCost (D : Decomposition)
    (Context : Type) (μ : PositionalMeasure M Entry) (finalize : ∀ {a b : Nat}, M a b → V)
    (a b : Nat) (v : V) (P : Block → Prop) (hc : OpeningCompleteOn Γm Γ Op μ P)
    (hP : ∀ a b, ∀ blk ∈ D.cover a b, P blk) (H : OpeningSound Γm Γ Op μ) (size : Size M)
    (s : Nat → Nat) (hs : ∀ {i j : Nat}, i ≤ j → s i ≤ s j) (hμ : FoldBounded Γm size μ s)
    (w : Record Entry) (c : List (Σ blk : Block, M blk.1 (blk.1 + blk.2)))
    (hacc : (Base.ck1_0.Instance.PositionalWindow.positionalWindowScheme Γm Γ Op D Context μ finalize a b v P
      hc hP).V (Γ.C w) c) :
    certCost size c ≤ D.bound a b * s (b - a) :=
  _root_.Log.PositionalWindow.positionalWindowScheme_certCost Γm Γ Op D Context μ finalize a b v
    P hc hP H size s hs hμ w c hacc

theorem Instance.PositionalWindow.accepted_verifies (D : Decomposition) (Context : Type)
    (μ : PositionalMeasure M Entry) (finalize : ∀ {a b : Nat}, M a b → V) (a b : Nat) (v : V)
    (P : Block → Prop) (hc : OpeningCompleteOn Γm Γ Op μ P) (hP : ∀ a b, ∀ blk ∈ D.cover a b, P blk)
    (h : Comm) (c : List (Σ blk : Block, M blk.1 (blk.1 + blk.2)))
    (hacc : (Base.ck1_0.Instance.PositionalWindow.positionalWindowScheme Γm Γ Op D Context μ finalize a b v P
      hc hP).V h c) :
    Log.PositionalBoundary.Verify Γm Op.openBlock finalize h a b
      (c.filter (fun p => 0 < p.1.2)) v :=
  _root_.Log.PositionalWindow.accepted_verifies Γm Γ Op D Context μ finalize a b v P hc hP h c
    hacc

omit Γm Op in
theorem Instance.PositionalWindow.count_certCost (Opc : BlockOpener Comm (fun _ _ => Nat))
    (p : Entry → Bool) (Dc : Decomposition) (Context : Type) (finalize : Nat → V) (a b : Nat) (v : V)
    (Pc : Block → Prop) (hc : OpeningCompleteOn (flat countMonoid) Γ Opc (countMeasure p) Pc)
    (hP : ∀ a b, ∀ blk ∈ Dc.cover a b, Pc blk)
    (H : OpeningSound (flat countMonoid) Γ Opc (countMeasure p))
    (w : Record Entry) (c : List (Σ _ : Block, Nat))
    (hacc : (Base.ck1_0.Instance.PositionalWindow.positionalWindowScheme (flat countMonoid) Γ Opc Dc Context
      (countMeasure p) (fun n => finalize n) a b v Pc hc hP).V (Γ.C w) c) :
    certCost (fun _ _ n => Nat.log2 n + 1) c ≤ Dc.bound a b * (Nat.log2 (b - a) + 1) :=
  _root_.Log.PositionalWindow.count_certCost Γ Opc p Dc Context finalize a b v Pc hc hP H w c
    hacc

end Checks.Strength

end

section

open Factoring Log.QueryProof Log.PositionalWindow Log.Positional Log
open Log.Window (Block Aligned Consecutive Decomposition binaryCover binaryCover_aligned
  binaryCover_prefix_bound)
open Log.PositionalBoundary (CompactRange compactMonoid compactMeasure compactRange_prefix_le)
open Log.Consistency

namespace Checks.Strength

variable {Entry Comm Dg : Type} (Γ : Factoring.Commitment (prefixGrowth Entry) Comm)
  (Op : Log.PositionalWindow.BlockOpener Comm (CompactRange Dg))

theorem Instance.Consistency.compactPrefixScheme_enduringSound (Context : Type)
    (comb : Dg → Dg → Dg) (leafOf : Entry → Dg) (n : Nat) (v : List (Block × Dg))
    (hc : Log.PositionalWindow.OpeningCompleteOn (compactMonoid comb) Γ Op
      (compactMeasure leafOf) Aligned)
    (H : Log.PositionalWindow.OpeningSound (compactMonoid comb) Γ Op (compactMeasure leafOf)) :
    Base.ck1_0.Factoring.EnduringSound
      (Base.ck1_0.Instance.Consistency.compactPrefixScheme Γ Op Context comb leafOf n v hc) :=
  (Base.ck1_0.Factoring.EnduringSound.bridge _).mpr
    (_root_.Log.Consistency.compactPrefixScheme_enduringSound Γ Op Context comb leafOf n v hc H)

theorem Instance.Consistency.compactPrefixScheme_certLen (Context : Type) (comb : Dg → Dg → Dg)
    (leafOf : Entry → Dg) (n : Nat) (v : List (Block × Dg))
    (hc : Log.PositionalWindow.OpeningCompleteOn (compactMonoid comb) Γ Op
      (compactMeasure leafOf) Aligned)
    (h : Comm) (c : List (Σ blk : Block, CompactRange Dg blk.1 (blk.1 + blk.2)))
    (hacc : (Base.ck1_0.Instance.Consistency.compactPrefixScheme Γ Op Context comb leafOf n v hc).V h c) :
    c.length ≤ Nat.log2 n + 1 :=
  _root_.Log.Consistency.compactPrefixScheme_certLen Γ Op Context comb leafOf n v hc h c hacc

theorem Instance.Consistency.compactPrefixScheme_summaryLen (Context : Type) (comb : Dg → Dg → Dg)
    (leafOf : Entry → Dg) (n : Nat) (v : List (Block × Dg))
    (hc : Log.PositionalWindow.OpeningCompleteOn (compactMonoid comb) Γ Op
      (compactMeasure leafOf) Aligned)
    (h : Comm) (c : List (Σ blk : Block, CompactRange Dg blk.1 (blk.1 + blk.2)))
    (hacc : (Base.ck1_0.Instance.Consistency.compactPrefixScheme Γ Op Context comb leafOf n v hc).V h c) :
    v.length ≤ Nat.log2 n + 1 :=
  _root_.Log.Consistency.compactPrefixScheme_summaryLen Γ Op Context comb leafOf n v hc h c hacc

theorem Instance.Consistency.compactPrefixScheme_certCost (Context : Type) (comb : Dg → Dg → Dg)
    (leafOf : Entry → Dg) (n : Nat) (v : List (Block × Dg))
    (hc : Log.PositionalWindow.OpeningCompleteOn (compactMonoid comb) Γ Op
      (compactMeasure leafOf) Aligned)
    (H : Log.PositionalWindow.OpeningSound (compactMonoid comb) Γ Op (compactMeasure leafOf))
    (w : Record Entry) (c : List (Σ blk : Block, CompactRange Dg blk.1 (blk.1 + blk.2)))
    (hacc : (Base.ck1_0.Instance.Consistency.compactPrefixScheme Γ Op Context comb leafOf n v hc).V
      (Γ.C w) c) :
    certCost (fun _ _ x => x.1.length) c ≤ Nat.log2 n + 1 :=
  _root_.Log.Consistency.compactPrefixScheme_certCost Γ Op Context comb leafOf n v hc H w c hacc

theorem Instance.Consistency.extends_of_accepted (Context : Type) [Nonempty Context]
    (comb : Dg → Dg → Dg) (leafOf : Entry → Dg)
    (hc : Log.PositionalWindow.OpeningCompleteOn (compactMonoid comb) Γ Op
      (compactMeasure leafOf) Aligned)
    (H : Log.PositionalWindow.OpeningSound (compactMonoid comb) Γ Op (compactMeasure leafOf))
    (hinj : PeakBinding comb leafOf)
    (w₀ w : Record Entry) (c : List (Σ blk : Block, CompactRange Dg blk.1 (blk.1 + blk.2)))
    (hacc : (Base.ck1_0.Instance.Consistency.compactPrefixScheme Γ Op Context comb leafOf w₀.length
      (positionalFold (compactMonoid comb) (compactMeasure leafOf) w₀ 0 w₀.length
        (Nat.zero_le _) (Nat.le_refl _)).1 hc).V (Γ.C w) c) :
    w₀ ⊑ w :=
  _root_.Log.Consistency.extends_of_accepted Γ Op Context comb leafOf hc H hinj w₀ w c hacc

end Checks.Strength

end

section

open Factoring Evidence Log

namespace Checks.Strength

variable {Payload Entry Context : Type}

theorem Docimastic.no_seed_discharged {Comm : Type} {a : Node Payload}
    (Γ : Factoring.Commitment (prefixGrowth Entry) Comm)
    (φ_bind : Claim Entry Context) (hfiber : ¬ Factoring.Determined φ_bind)
    (ρ : RecordRealization Payload Entry a)
    (S : Base.ck1_0.Factoring.Scheme Γ φ_bind) (m : Node Payload) :
    ¬ Base.ck1_0.Docimastic.Discharges Γ φ_bind ρ S m :=
  fun h => _root_.Evidence.no_seed_discharged Γ φ_bind hfiber ρ S.toNew m
    ((Base.ck1_0.Docimastic.Discharges.bridge Γ φ_bind ρ S m).mp h)

end Checks.Strength

end

section

open Factoring Evidence Evidence.SuretyLite Log

namespace Checks.Strength

variable {Entry Context : Type} {ClassName : Type} [DecidableEq ClassName] {Signer : Type}

theorem Instance.SuretyLite.surety_ceiling {Comm : Type}
    (Γ : Factoring.Commitment (prefixGrowth Entry) Comm)
    (Genuine : Record Entry → Context → Prop) (hfiber : ¬ Factoring.Determined (bindingClaim Genuine))
    (e0 : Entry) (a : Node (LitePayload ClassName))
    (P : Policy Signer) (σ : EvidenceRecord Signer ClassName) :
    (¬ ∃ S : Base.ck1_0.Factoring.Scheme Γ (bindingClaim Genuine), Base.ck1_0.Factoring.SnapshotSound S) ∧
    (∀ S : Base.ck1_0.Factoring.Scheme Γ (bindingClaim Genuine), ∀ m ∈ depclosure a, m.seed? = true →
      ¬ Base.ck1_0.Docimastic.Discharges Γ (bindingClaim Genuine) (suretyRealization e0 a) S m ∧
        m ∈ openSurfaceI P σ a) ∧
    (TotalI P σ a → ∀ m ∈ depclosure a, m.seed? = false →
      ∃ i payload inputs, m = .derived i payload inputs ∧
        (∃ s, Evidence.corroboration (Label := ClassName) s i ∈ basisI P σ a) ∧
        (∃ s, Evidence.vouch s i (labelOf payload) ∈ basisI P σ a)) :=
  let t := _root_.Evidence.SuretyLite.surety_ceiling Γ Genuine hfiber e0 a P σ
  ⟨fun h => t.1 (Base.ck1_0.Factoring.exists_snapshot.mp h),
    fun S m hm hs =>
      let ⟨h1, h2⟩ := t.2.1 S.toNew m hm hs
      ⟨fun hd => h1 ((Base.ck1_0.Docimastic.Discharges.bridge _ _ _ S m).mp hd), h2⟩,
    t.2.2⟩

end Checks.Strength

end

section

open Factoring Log.PositionalWindow Log.Positional Log

namespace Checks.Strength

variable {Entry Comm : Type} {M : Nat → Nat → Type} (Γm : PositionalMonoid M)
  (Γ : Factoring.Commitment (prefixGrowth Entry) Comm)

theorem Instance.OffImage.positionalWindowScheme_not_imageSound [Inhabited Entry] {V : Type}
    (D : Log.Window.Decomposition) (Context : Type) (μ : PositionalMeasure M Entry)
    (finalize : ∀ {a b : Nat}, M a b → V) {a b : Nat} (hab : a ≤ b)
    (P : Log.Window.Block → Prop) (hP : ∀ a b, ∀ blk ∈ D.cover a b, P blk)
    (h : Comm) (hout : ∀ w, Γ.C w ≠ h) :
    ∃ (Op : BlockOpener Comm M) (_ : OpeningSound Γm Γ Op μ)
      (hc : OpeningCompleteOn Γm Γ Op μ P) (v : V),
      let S := Base.ck1_0.Instance.PositionalWindow.positionalWindowScheme Γm Γ Op D Context μ finalize a b
        v P hc hP
      (∃ c, S.V h c) ∧
      (∀ ψ : Record Entry → Prop, ¬ ∀ h' c, S.V h' c → ∃ w, Γ.C w = h' ∧ ψ w) ∧
      (∀ {EB : Type} (embed : Comm → EB), (∀ x y, embed x = embed y → x = y) →
        ∀ ψ, ¬ Base.ck1_0.Transport.ReadsLift embed Γ.C ψ ⟨S.Proof, S.V⟩) :=
  let ⟨Op, hs, hc, v, h1, h2, h3⟩ :=
    _root_.Log.OffImage.positionalWindowScheme_not_imageSound Γm Γ D Context μ finalize hab P
      hP h hout
  ⟨Op, hs, hc, v, h1, h2, fun embed hinj ψ hr => h3 embed hinj ψ hr⟩

end Checks.Strength

end

section

open Factoring Log

namespace Checks.Strength

theorem Transport.readsLift_of {EA EB CommA : Type} (embed : CommA → EB)
    (CA : Record EA → CommA) {ψ : Record EA → Prop} (S : Base.ck1_0.Transport.Verifier CommA)
    (complete : ∀ wA, ψ wA → ∃ c, S.V (CA wA) c)
    (imageSound : ∀ h c, S.V h c → ∃ wA, CA wA = h ∧ ψ wA) :
    Base.ck1_0.Transport.ReadsLift embed CA ψ S :=
  (Base.ck1_0.Transport.ReadsLift.bridge embed CA ψ S).mpr
    (_root_.Factoring.readsLift_of embed CA S.V complete imageSound)

theorem Transport.forced_of_readsLift {EA EB CommA : Type} (embed : CommA → EB)
    (hinj : ∀ h h', embed h = embed h' → h = h')
    (CA : Record EA → CommA) {ψ : Record EA → Prop} (S : Base.ck1_0.Transport.Verifier CommA)
    (hr : Base.ck1_0.Transport.ReadsLift embed CA ψ S) :
    (∀ wA, ψ wA → ∃ c, S.V (CA wA) c) ∧ (∀ h c, S.V h c → ∃ wA, CA wA = h ∧ ψ wA) :=
  _root_.Factoring.forced_of_readsLift embed hinj CA S.V
    ((Base.ck1_0.Transport.ReadsLift.bridge embed CA ψ S).mp hr)

theorem Transport.liftedAndVerifier_imageSound {EA EB CommA CommB : Type} (embed : CommA → EB)
    (CA : Record EA → CommA) (CB : Record EB → CommB) {ψ : Record EA → Prop}
    (S : Base.ck1_0.Transport.Verifier CommA)
    (himageSound : ∀ h c, S.V h c → ∃ wA, CA wA = h ∧ ψ wA) {φ : Record EB → Prop} (W : Type)
    (Chk : Record EB → W → Prop) (hφ : ∀ w, φ w ↔ ∃ t, Chk w t) :
    ∀ hB c, (Base.ck1_0.Transport.liftedAndVerifier embed CB S W Chk).V hB c →
      ∃ wB, CB wB = hB ∧ (_root_.Factoring.lift embed CA ψ wB ∧ φ wB) :=
  _root_.Factoring.liftedAndVerifier_imageSound embed CA CB S.V himageSound W Chk hφ

theorem Transport.LiftChain.andScheme_enduringSound {Context EA CommA EB CommB : Type}
    {CA : Record EA → CommA} {ψ : Record EA → Prop}
    (prev : Base.ck1_0.Transport.LiftChain EA CommA CA ψ) (embed : CommA → EB)
    {φ : Claim EB Context} (hmφ : Factoring.Monotone (prefixGrowth EB) φ) (W : Type)
    (Chk : Record EB → W → Prop) (hChkφ : ∀ w ξ, φ w ξ ↔ ∃ t, Chk w t)
    (Γ : Factoring.Commitment (prefixGrowth EB) CommB) :
    Base.ck1_0.Factoring.EnduringSound
      (Base.ck1_0.Transport.LiftChain.andScheme (Context := Context) prev embed W Chk hChkφ Γ) :=
  fun w c hc w' ξ hg =>
    let ⟨c', hc'⟩ :=
      (Base.ck1_0.Transport.LiftChain.andScheme.bridge prev embed W Chk hChkφ Γ (Γ.C w)).mp ⟨c, hc⟩
    _root_.Factoring.LiftChain.andScheme_enduringSound prefix_erases_nothing
      (Base.ck1_0.Transport.LiftChain.toNew prev) embed hmφ W Chk hChkφ Γ w c' hc' w' ξ hg

theorem Transport.enduringScheme_imageSound_iff {Context : Type} [Nonempty Context] {E Comm : Type}
    (Γ : Factoring.Commitment (Factoring.prefixGrowth E) Comm) :
    _root_.Checks.Strength.Base.ck5.Transport.VCImageSound Γ ↔
      ∀ (φ : Factoring.Claim E Context) (hd : Factoring.Determined φ),
        Factoring.Monotone (Factoring.prefixGrowth E) φ →
        ∀ (W : Type) (Chk : Factoring.Record E → W → Prop)
          (hChk : ∀ w ξ, φ w ξ ↔ ∃ t, Chk w t),
        ∀ h c, (Base.ck1_0.Transport.schemeVerifier (Base.ck1_0.Factoring.enduringScheme Γ φ W Chk hChk)).V h c →
          ∃ w, Γ.C w = h ∧ Base.ck3.Factoring.determinedProj φ hd w :=
  _root_.Factoring.enduringScheme_imageSound_iff Γ

theorem Transport.enduringScheme_not_imageSound {Context EB : Type} :
    ∃ (Γ : Factoring.Commitment (Factoring.prefixGrowth EB) (Option (Factoring.Record EB)))
      (hChk : ∀ (_ : Factoring.Record EB) (_ : Context), True ↔ ∃ _t : Unit, True),
      ∃ c, (Base.ck1_0.Transport.schemeVerifier (Base.ck1_0.Factoring.enduringScheme Γ (fun _ _ => True)
          Unit (fun _ _ => True) hChk)).V none c ∧ ¬ ∃ w, Γ.C w = none :=
  _root_.Factoring.enduringScheme_not_imageSound (prefixGrowth EB) []

theorem Transport.verified_lifts {Context : Type} [Nonempty Context] {EA EB CommB Comm : Type}
    (embed : Comm → EB) (Γ : Factoring.Commitment (Factoring.prefixGrowth EA) Comm)
    (φ : Factoring.Claim EA Context) (hd : Factoring.Determined φ) (W : Type)
    (Chk : Factoring.Record EA → W → Prop)
    (hChk : ∀ w ξ, φ w ξ ↔ ∃ t, Chk w t)
    (ΓB : Factoring.Commitment (Factoring.prefixGrowth EB) CommB) :
    Base.ck1_0.Factoring.EnduringSound
      (Base.ck1_0.Transport.liftingScheme (EA := EA) (Context := Context) embed Γ.C
        (ψ := Base.ck3.Factoring.determinedProj φ hd)
        (Base.ck1_0.Transport.schemeVerifier (Base.ck1_0.Factoring.snapshotScheme Γ φ W Chk hChk))
        (Base.ck5.Transport.snapshotScheme_complete Γ φ hd W Chk hChk)
        (Base.ck5.Transport.snapshotScheme_imageSound Γ φ hd W Chk hChk) ΓB) :=
  (Base.ck1_0.Factoring.EnduringSound.bridge _).mpr
    (_root_.Factoring.liftingScheme_enduringSound prefix_erases_nothing embed Γ.C
      (Base.ck1_0.Factoring.snapshotScheme Γ φ W Chk hChk).V
      (Base.ck5.Transport.snapshotScheme_complete Γ φ hd W Chk hChk)
      (Base.ck5.Transport.snapshotScheme_imageSound Γ φ hd W Chk hChk) ΓB)

end Checks.Strength

end

section

open Factoring Log

namespace Checks.Strength

universe u

/-- Strength for the definition of `Verifiable`: its base unfolding, a bare
    tuple of certificate type, encoding and verifier, complete and sound along
    `reach`, is the existence of a scheme sound along `reach`. -/
theorem Factoring.Verifiable {R X : Type} (S : Stratum.{u}) {Comm : Type} (eC : S.Enc Comm)
    (C : R → Comm) (reach : R → R → Prop) (φ : R → X → Prop) :
    (∃ (P : Type) (eP : S.Enc P) (V : Comm → P → Prop),
      S.Dec (S.prod eC eP) (fun p => V p.1 p.2) ∧
      (∀ w ξ, φ w ξ → ∃ c, V (C w) c) ∧
      ∀ w c, V (C w) c → ∀ w' ξ, reach w w' → φ w' ξ) ↔
      _root_.Factoring.Verifiable S eC C reach φ :=
  ⟨fun ⟨P, eP, V, hD, hc, hs⟩ => ⟨⟨P, eP, V, hD, hc⟩, hs⟩,
    fun ⟨⟨P, eP, V, hD, hc⟩, hs⟩ => ⟨P, eP, V, hD, hc, hs⟩⟩

end Checks.Strength

end

/-! ## Strength, checkpoint 1 -/

section

open Factoring Log

namespace Checks.Strength

universe u

theorem Factoring.exists_undetermined_claim {Entry Context : Type}
    (hnt : ∃ ξ ξ' : Context, ξ ≠ ξ') : ∃ φ : Claim Entry Context, ¬ Determined φ :=
  _root_.Factoring.exists_undetermined_claim [] hnt

theorem Factoring.subsingleton_context_trivializes {Entry Context : Type}
    (hsub : ∀ ξ ξ' : Context, ξ = ξ') : ∀ φ : Claim Entry Context, Determined φ :=
  _root_.Factoring.subsingleton_context_trivializes hsub

/-- Strength for the removed snapshot verifier's soundness, from the enduring
    verifier's at the discrete growth, through the frozen verifier's bridge. -/
theorem Factoring.snapshotVerifier_sound {R X : Type} {φ : R → X → Prop} {Comm W : Type}
    {C : R → Comm} (hbind : ∀ w w', C w = C w' → w = w')
    {Chk : R → W → Prop} (hChk : ∀ w ξ, φ w ξ ↔ ∃ t, Chk w t) :
    ∀ w c, Base.ck1.Factoring.snapshotVerifier C Chk (C w) c → ∀ w' ξ, w = w' → φ w' ξ :=
  fun w c hc w' ξ hw =>
    _root_.Factoring.enduringVerifier_sound (_root_.Factoring.eqCommitment C hbind) hChk
      (fun _ _ _ hφ hg => hg ▸ hφ) w (c.1, c.2, C w)
      ((Base.ck1.Factoring.snapshotVerifier.bridge C hbind Chk (C w) c (C w)).mp hc) w' ξ hw

/-! The guards cut at this checkpoint, each restated and proved from its
successor without naming itself. -/

/-- The snapshot leg, from the characterization at the discrete growth. -/
theorem Factoring.snapshot {R X : Type} {S : Stratum.{u}} (hS : S.Closed) {Comm : Type}
    {eR : S.Enc R} {eC : S.Enc Comm} (C : R → Comm) (hbind : ∀ w w', C w = C w' → w = w')
    (hC : S.Fn eR eC C) (hEq : S.Dec (S.prod eC eC) (fun p => p.1 = p.2)) (φ : R → X → Prop) :
    _root_.Factoring.Verifiable S eC C Eq φ ↔ Certifiable S eR φ :=
  (_root_.Factoring.characterization hS (eqCommitment C hbind) eC hC
      (hS.dec_comp (f := fun p : Comm × (Comm × Comm) => (p.1, p.2.1)) hEq
        (hS.fn_pair hS.fn_fst (hS.fn_comp hS.fn_fst hS.fn_snd))) φ).trans
    ⟨And.left, fun h => ⟨h, fun _ _ _ hφ hg => hg ▸ hφ⟩⟩

/-- Determination of a verifiable claim, from the collapse. -/
theorem Factoring.Verifiable.determined {R X : Type} {S : Stratum.{u}} {φ : R → X → Prop}
    {Comm : Type} {eC : S.Enc Comm} {C : R → Comm} {reach : R → R → Prop}
    (hrefl : ∀ w, reach w w) (h : _root_.Factoring.Verifiable S eC C reach φ) :
    Determined φ :=
  let ⟨_, hA, _⟩ := _root_.Factoring.Verifiable.collapse hrefl h
  fun w ξ ξ' => (hA w ξ).trans (hA w ξ').symm

/-- Monotonicity of a claim verifiable along the growth, from the collapse. -/
theorem Factoring.Verifiable.monotone {R X : Type} {S : Stratum.{u}} {φ : R → X → Prop}
    {Comm : Type} {eC : S.Enc Comm} {C : R → Comm} {G : Growth R}
    (h : _root_.Factoring.Verifiable S eC C G.grow φ) : Monotone G φ :=
  (_root_.Factoring.Verifiable.collapse G.refl h).elim fun _ h' => h'.2

/-- An exact admission check is a certifier, from Admission at the discrete
    growth (`writeOnce_iff` at `discrete R`). A sound and permissive admission
    check is a scheme over the record itself sound along equality, the same
    data rearranged; Admission reads that as certifiable and monotone along
    equality; and every claim is monotone along equality. -/
theorem Factoring.enforceable_iff_certifiable {R X : Type} {S : Stratum.{u}} (eR : S.Enc R)
    (φ : R → X → Prop) :
    Enforceable S eR φ ↔ Certifiable S eR φ :=
  (show Enforceable S eR φ ↔ _root_.Factoring.Verifiable S eR id (discrete R).grow φ from
    ⟨fun ⟨W, eW, Chk, hD, hs, hp⟩ =>
        ⟨⟨W, eW, Chk, hD, hp⟩, fun w t ht _ ξ hw => hw ▸ hs w t ht ξ⟩,
      fun ⟨⟨P, eP, V, hD, hc⟩, hs⟩ =>
        ⟨P, eP, V, hD, fun w t ht ξ => hs w t ht w ξ rfl, hc⟩⟩).trans
    ((_root_.Factoring.writeOnce_iff (discrete R) eR φ).trans
      ⟨And.left, fun h => ⟨h, fun _ _ _ hφ hg => hg ▸ hφ⟩⟩)

end Checks.Strength

end

/-! ## Strength, checkpoint 2 -/

section

open Factoring Log

namespace Checks.Strength

universe u

variable {Entry : Type}

theorem Factoring.binding_forced_of_uniform_soundness {Comm : Type} (Cw : Record Entry → Comm)
    (huniform : ∀ ψ : Record Entry → Prop, ∃ (Proof : Type) (V : Comm → Proof → Prop),
      (∀ w, ψ w → ∃ c, V (Cw w) c) ∧ (∀ w c, V (Cw w) c → ψ w)) :
    ∀ w w', Cw w = Cw w' → w = w' :=
  _root_.Factoring.binding_forced_of_uniform_soundness Cw huniform

theorem Factoring.collision_extraction_reduction {Comm : Type} (Cw : Record Entry → Comm)
    (Cert : Type) (Chk : Record Entry → Cert → Prop) (φ' : Record Entry → Prop)
    (hφ' : ∀ w, φ' w ↔ ∃ t, Chk w t) (target : Record Entry) (c : Record Entry × Cert)
    (hacc : Cw c.1 = Cw target ∧ Chk c.1 c.2) :
    φ' target ∨ (c.1 ≠ target ∧ Cw c.1 = Cw target) :=
  _root_.Factoring.collision_extraction_reduction Cw Cert Chk φ' hφ' target c hacc

theorem Factoring.collision_extraction_reduction_of_noCollision {Comm : Type}
    (Cw : Record Entry → Comm) (Cert : Type) (Chk : Record Entry → Cert → Prop)
    (φ' : Record Entry → Prop) (hφ' : ∀ w, φ' w ↔ ∃ t, Chk w t)
    (hnc : Base.ck2.Factoring.NoCollision Cw) (target : Record Entry)
    (c : Record Entry × Cert) (hacc : Cw c.1 = Cw target ∧ Chk c.1 c.2) : φ' target :=
  _root_.Factoring.collision_extraction_reduction_of_noCollision Cw Cert Chk φ' hφ'
    ((Base.ck2.Factoring.NoCollision.bridge Cw).mp hnc) target c hacc

theorem Factoring.preimageVC_completeness {Comm : Type} (Cw : Record Entry → Comm)
    (w₀ w : Record Entry) (hext : w₀ ⊑ w) :
    ∃ π, Base.ck2.Factoring.preimageVC Cw (Cw w₀) (Cw w) π :=
  let ⟨π, hπ⟩ := _root_.Factoring.preimageVC_completeness (prefixGrowth Entry) Cw w₀ w hext
  ⟨π, (Base.ck2.Factoring.preimageVC.bridge Cw _ _ π).mpr hπ⟩

theorem Factoring.preimageVC_soundness_up_to_collision {Comm : Type} (Cw : Record Entry → Comm)
    (w₀ w : Record Entry) (π : Record Entry × Record Entry)
    (hvc : Base.ck2.Factoring.preimageVC Cw (Cw w₀) (Cw w) π) :
    w₀ ⊑ w ∨ (π.1 ≠ w₀ ∧ Cw π.1 = Cw w₀) ∨ (π.2 ≠ w ∧ Cw π.2 = Cw w) :=
  _root_.Factoring.preimageVC_soundness_up_to_collision (prefixGrowth Entry) Cw w₀ w π
    ((Base.ck2.Factoring.preimageVC.bridge Cw _ _ π).mp hvc)

/-- The guard cut at this checkpoint: Erasure's necessity at every stratum,
    from the collapse, which makes every verifiable presence claim monotone,
    and `erases_nothing_iff`, which reads that as erasing nothing. -/
theorem Factoring.erases_nothing_of_presence_verifiable {Context : Type} [Nonempty Context]
    {S : Stratum.{u}} (G : Growth (Record Entry)) {Comm : Type} {eC : S.Enc Comm}
    {C : Record Entry → Comm}
    (h : ∀ e, _root_.Factoring.Verifiable S eC C G.grow (present Context e)) :
    ErasesNothing G :=
  (erases_nothing_iff G).mpr fun e =>
    ((h e).collapse G.refl).elim fun _ h' => h'.2

end Checks.Strength

end

/-! ## Strength, checkpoint 3

The connectives, the point claim, closure under `∨`, the atoms and the
determined projection are stated over any record type and growth; each old
statement over records of entries is the new one at the log, through the
checkpoint's frozen copies. A declaration that already carries an earlier
node's strength theorem takes this node's under `Checks.Strength.ck3`. -/

section

open Factoring Log

namespace Checks.Strength

universe u

/-! ### The determined projection -/

section DeterminedProj

variable {Entry Context : Type} [Nonempty Context]

theorem Factoring.determinedProj_iff {φ : Claim Entry Context} (hd : Determined φ)
    (w : Record Entry) (ξ : Context) : Base.ck3.Factoring.determinedProj φ hd w ↔ φ w ξ :=
  _root_.Factoring.determinedProj_iff hd w ξ

theorem Factoring.determinedProj_monotone {φ : Claim Entry Context} (hd : Determined φ)
    (hm : Monotone (prefixGrowth Entry) φ) (w w' : Record Entry)
    (h : Base.ck3.Factoring.determinedProj φ hd w) (hext : w ⊑ w') :
    Base.ck3.Factoring.determinedProj φ hd w' :=
  _root_.Factoring.determinedProj_monotone (prefixGrowth Entry) hd hm w w' h hext

theorem Factoring.determined_eq_proj {φ : Claim Entry Context} (hd : Determined φ) :
    φ = fun w _ => Base.ck3.Factoring.determinedProj φ hd w :=
  _root_.Factoring.determined_eq_proj hd

theorem Factoring.determined_iff_factors (φ : Claim Entry Context) :
    Determined φ ↔ ∃ ψ : Record Entry → Prop, φ = fun w _ => ψ w :=
  _root_.Factoring.determined_iff_factors φ

theorem Factoring.monotone_iff_projUpClosed {φ : Claim Entry Context} (hd : Determined φ) :
    Monotone (prefixGrowth Entry) φ ↔
      Base.ck3.Factoring.UpClosed (Base.ck3.Factoring.determinedProj φ hd) :=
  _root_.Factoring.monotone_iff_projUpClosed (prefixGrowth Entry) hd

end DeterminedProj

/-! ### The connectives and their examples -/

section Connectives

variable {Entry Context : Type}

theorem Monimic.Composition.and_determined {φ ψ : Claim Entry Context} (hφ : Determined φ)
    (hψ : Determined ψ) : Determined (Base.ck3.Monimic.Composition.Claim.and φ ψ) :=
  _root_.Factoring.and_determined hφ hψ

theorem Monimic.Composition.or_determined {φ ψ : Claim Entry Context} (hφ : Determined φ)
    (hψ : Determined ψ) : Determined (Base.ck3.Monimic.Composition.Claim.or φ ψ) :=
  _root_.Factoring.or_determined hφ hψ

theorem Monimic.Composition.not_determined_iff {φ : Claim Entry Context} :
    Determined (Base.ck3.Monimic.Composition.Claim.not φ) ↔ Determined φ :=
  _root_.Factoring.not_determined_iff

theorem Monimic.Composition.and_monotone {φ ψ : Claim Entry Context}
    (hφ : Monotone (prefixGrowth Entry) φ) (hψ : Monotone (prefixGrowth Entry) ψ) :
    Monotone (prefixGrowth Entry) (Base.ck3.Monimic.Composition.Claim.and φ ψ) :=
  _root_.Factoring.and_monotone hφ hψ

theorem Monimic.Composition.or_monotone {φ ψ : Claim Entry Context}
    (hφ : Monotone (prefixGrowth Entry) φ) (hψ : Monotone (prefixGrowth Entry) ψ) :
    Monotone (prefixGrowth Entry) (Base.ck3.Monimic.Composition.Claim.or φ ψ) :=
  _root_.Factoring.or_monotone hφ hψ

theorem Monimic.Composition.and_closed_row1 {φ ψ : Claim Entry Context}
    (hφc : Certifiable oracle () φ) (hψc : Certifiable oracle () ψ)
    (hφm : Monotone (prefixGrowth Entry) φ) (hψm : Monotone (prefixGrowth Entry) ψ) :
    Certifiable oracle () (Base.ck3.Monimic.Composition.Claim.and φ ψ) ∧
      Monotone (prefixGrowth Entry) (Base.ck3.Monimic.Composition.Claim.and φ ψ) :=
  (Factoring.characterization oracle_closed (eR := ()) (eC := ()) idCommitment () trivial trivial _).mp
    ((_root_.Factoring.verifiable_positive_closure oracle_closed (eR := ()) (eC := ()) idCommitment ()
        trivial trivial).1
      φ ψ ((Factoring.characterization oracle_closed (eR := ()) (eC := ()) idCommitment () trivial trivial φ).mpr ⟨hφc, hφm⟩)
      ((Factoring.characterization oracle_closed (eR := ()) (eC := ()) idCommitment () trivial trivial ψ).mpr ⟨hψc, hψm⟩))

theorem Monimic.Composition.or_closed_row1 {φ ψ : Claim Entry Context}
    (hφc : Certifiable oracle () φ) (hψc : Certifiable oracle () ψ)
    (hφm : Monotone (prefixGrowth Entry) φ) (hψm : Monotone (prefixGrowth Entry) ψ) :
    Certifiable oracle () (Base.ck3.Monimic.Composition.Claim.or φ ψ) ∧
      Monotone (prefixGrowth Entry) (Base.ck3.Monimic.Composition.Claim.or φ ψ) :=
  (Factoring.characterization oracle_closed (eR := ()) (eC := ()) idCommitment () trivial trivial _).mp
    ((_root_.Factoring.verifiable_positive_closure oracle_closed (eR := ()) (eC := ()) idCommitment ()
        trivial trivial).2.1
      oracle_certifiableOr φ ψ
      ((Factoring.characterization oracle_closed (eR := ()) (eC := ()) idCommitment () trivial trivial φ).mpr ⟨hφc, hφm⟩)
      ((Factoring.characterization oracle_closed (eR := ()) (eC := ()) idCommitment () trivial trivial ψ).mpr ⟨hψc, hψm⟩))

theorem Monimic.Composition.and_contamination_not_universal [Nonempty Context] (e : Entry) :
    Monotone (prefixGrowth Entry) (_root_.Factoring.falseClaim Entry Context) ∧
      ¬ Monotone (prefixGrowth Entry) (_root_.Factoring.emptyClaim Entry Context) ∧
      Monotone (prefixGrowth Entry) (Base.ck3.Monimic.Composition.Claim.and
        (_root_.Factoring.falseClaim Entry Context) (_root_.Factoring.emptyClaim Entry Context)) :=
  _root_.Factoring.and_contamination_not_universal e

theorem Monimic.Composition.or_contamination_not_universal [Nonempty Context] (e : Entry) :
    Monotone (prefixGrowth Entry) (_root_.Factoring.trueClaim Entry Context) ∧
      ¬ Monotone (prefixGrowth Entry) (_root_.Factoring.emptyClaim Entry Context) ∧
      Monotone (prefixGrowth Entry) (Base.ck3.Monimic.Composition.Claim.or
        (_root_.Factoring.trueClaim Entry Context) (_root_.Factoring.emptyClaim Entry Context)) :=
  _root_.Factoring.or_contamination_not_universal e

theorem Monimic.Composition.and_determined_contamination_not_universal
    (hnt : ∃ ξ ξ' : Context, ξ ≠ ξ') :
    ∃ ξ₁ : Context, Determined (_root_.Factoring.falseClaim Entry Context) ∧
      ¬ Determined (contextClaim Entry ξ₁) ∧
      Determined (Base.ck3.Monimic.Composition.Claim.and
        (_root_.Factoring.falseClaim Entry Context) (contextClaim Entry ξ₁)) :=
  _root_.Factoring.and_determined_contamination_not_universal hnt

theorem Monimic.Composition.and_contamination {φ ψ : Claim Entry Context}
    {w w' : Record Entry} {ξ : Context} (hφw : φ w ξ) (hψw : ψ w ξ) (hψw' : ¬ ψ w' ξ)
    (hext : w ⊑ w') :
    ¬ Monotone (prefixGrowth Entry) (Base.ck3.Monimic.Composition.Claim.and φ ψ) :=
  _root_.Factoring.and_contamination hφw hψw hψw' hext

theorem Monimic.Composition.or_contamination {φ ψ : Claim Entry Context}
    {w w' : Record Entry} {ξ : Context} (hψw : ψ w ξ) (hψw' : ¬ ψ w' ξ) (hφw' : ¬ φ w' ξ)
    (hext : w ⊑ w') :
    ¬ Monotone (prefixGrowth Entry) (Base.ck3.Monimic.Composition.Claim.or φ ψ) :=
  _root_.Factoring.or_contamination hψw hψw' hφw' hext

theorem Monimic.Composition.and_determined_contamination {φ ψ : Claim Entry Context}
    {w : Record Entry} {ξ₁ ξ₂ : Context} (hφ : φ w ξ₁) (hψ1 : ψ w ξ₁) (hψ2 : ¬ ψ w ξ₂) :
    ¬ Determined (Base.ck3.Monimic.Composition.Claim.and φ ψ) :=
  _root_.Factoring.and_determined_contamination hφ hψ1 hψ2

end Connectives

/-! ### Certifiability under the connectives, and the atoms -/

section Certifiability

variable {Entry Context : Type} {S : Stratum.{u}} {eR : S.Enc (Record Entry)}

theorem Monimic.Connectives.certifiable_congr {X : Type} {φ ψ : Record Entry → X → Prop}
    (h : ∀ w ξ, φ w ξ ↔ ψ w ξ) (hc : Certifiable S eR ψ) : Certifiable S eR φ :=
  _root_.Factoring.certifiable_congr h hc

theorem Monimic.Connectives.certifiable_and (hS : S.Closed) {X : Type}
    {φ ψ : Record Entry → X → Prop} (h₁ : Certifiable S eR φ) (h₂ : Certifiable S eR ψ) :
    Certifiable S eR (fun w ξ => φ w ξ ∧ ψ w ξ) :=
  _root_.Factoring.certifiable_and hS h₁ h₂

theorem Monimic.Connectives.oracle_certifiableOr :
    Base.ck3.Monimic.Connectives.CertifiableOr (Entry := Entry) oracle () :=
  (Base.ck3.Monimic.Connectives.CertifiableOr.bridge oracle ()).mpr
    _root_.Factoring.oracle_certifiableOr

end Certifiability

section Atoms

variable {Entry Context : Type}

theorem Monimic.Connectives.and_pointClaim_determined_iff (hnt : ∃ ξ ξ' : Context, ξ ≠ ξ')
    (φ : Claim Entry Context) (w₀ : Record Entry) (ξ₀ : Context) :
    Determined (Base.ck3.Monimic.Composition.Claim.and φ
      (Base.ck3.Monimic.Connectives.pointClaim w₀ ξ₀)) ↔ ¬ φ w₀ ξ₀ :=
  _root_.Factoring.and_pointClaim_determined_iff hnt φ w₀ ξ₀

/-- At the log every record grows into a longer one, given an entry. -/
theorem Monimic.Connectives.and_pointClaim_monotone_iff (e : Entry) (φ : Claim Entry Context)
    (w₀ : Record Entry) (ξ₀ : Context) :
    Monotone (prefixGrowth Entry) (Base.ck3.Monimic.Composition.Claim.and φ
      (Base.ck3.Monimic.Connectives.pointClaim w₀ ξ₀)) ↔ ¬ φ w₀ ξ₀ :=
  _root_.Factoring.and_pointClaim_monotone_iff (prefixGrowth Entry)
    (fun w => ⟨w ++ [e], ⟨[e], rfl⟩, fun h => by simpa using congrArg List.length h⟩) φ w₀ ξ₀

theorem Monimic.Connectives.and_det_summary_injective {B : Type}
    (hnt : ∃ ξ ξ' : Context, ξ ≠ ξ') (β : Claim Entry Context → B) (g : B → B → Prop)
    (hg : ∀ φ ψ, Determined (Base.ck3.Monimic.Composition.Claim.and φ ψ) ↔ g (β φ) (β ψ)) :
    Function.Injective β :=
  _root_.Factoring.and_det_summary_injective hnt β g hg

theorem Monimic.Connectives.and_mono_summary_injective {B : Type} (e : Entry)
    (β : Claim Entry Context → B) (g : B → B → Prop)
    (hg : ∀ φ ψ, Monotone (prefixGrowth Entry) (Base.ck3.Monimic.Composition.Claim.and φ ψ) ↔
      g (β φ) (β ψ)) :
    Function.Injective β :=
  _root_.Factoring.and_mono_summary_injective (prefixGrowth Entry)
    (fun w => ⟨w ++ [e], ⟨[e], rfl⟩, fun h => by simpa using congrArg List.length h⟩) β g hg

theorem Monimic.Connectives.or_det_summary_injective {B : Type}
    (hnt : ∃ ξ ξ' : Context, ξ ≠ ξ') (β : Claim Entry Context → B) (g : B → B → Prop)
    (hg : ∀ φ ψ, Determined (Base.ck3.Monimic.Composition.Claim.or φ ψ) ↔ g (β φ) (β ψ)) :
    Function.Injective β :=
  _root_.Factoring.or_det_summary_injective hnt β g hg

end Atoms

end Checks.Strength

end


section

open Factoring Effective Log
open Checks.Strength.Base.ck6a.Monimic.Grammar Checks.Strength.Base.ck6a.Monimic.Connectives
  Checks.Strength.Base.ck6a.Effective.Connectives

namespace Checks.Strength

section Effective

variable {Entry Context : Type} [Primcodable Entry]

theorem Effective.Connectives.computable_certifiableOr :
    Base.ck3.Monimic.Connectives.CertifiableOr computable
      (inferInstance : Primcodable (Record Entry)) :=
  _root_.Effective.Connectives.computable_certifiableOr

theorem Effective.Composition.and_closed_row1_comp {φ ψ : Claim Entry Context}
    (hφc : Certifiable computable (inferInstance : Primcodable (Record Entry)) φ)
    (hψc : Certifiable computable (inferInstance : Primcodable (Record Entry)) ψ)
    (hφm : Monotone (prefixGrowth Entry) φ) (hψm : Monotone (prefixGrowth Entry) ψ) :
    Certifiable computable (inferInstance : Primcodable (Record Entry))
        (Base.ck3.Monimic.Composition.Claim.and φ ψ) ∧
      Monotone (prefixGrowth Entry) (Base.ck3.Monimic.Composition.Claim.and φ ψ) :=
  (Effective.characterization idCommitment idCommitment_C_computable
      idCommitment_VC_computablePred _).mp
    ((_root_.Factoring.verifiable_positive_closure computable_closed idCommitment inferInstance
        idCommitment_C_computable idCommitment_VC_computablePred).1 φ ψ
      ((Effective.characterization idCommitment idCommitment_C_computable
        idCommitment_VC_computablePred φ).mpr ⟨hφc, hφm⟩)
      ((Effective.characterization idCommitment idCommitment_C_computable
        idCommitment_VC_computablePred ψ).mpr ⟨hψc, hψm⟩))

theorem Effective.Composition.or_closed_row1_comp {φ ψ : Claim Entry Context}
    (hφc : Certifiable computable (inferInstance : Primcodable (Record Entry)) φ)
    (hψc : Certifiable computable (inferInstance : Primcodable (Record Entry)) ψ)
    (hφm : Monotone (prefixGrowth Entry) φ) (hψm : Monotone (prefixGrowth Entry) ψ) :
    Certifiable computable (inferInstance : Primcodable (Record Entry))
        (Base.ck3.Monimic.Composition.Claim.or φ ψ) ∧
      Monotone (prefixGrowth Entry) (Base.ck3.Monimic.Composition.Claim.or φ ψ) :=
  (Effective.characterization idCommitment idCommitment_C_computable
      idCommitment_VC_computablePred _).mp
    ((_root_.Factoring.verifiable_positive_closure computable_closed idCommitment inferInstance
        idCommitment_C_computable idCommitment_VC_computablePred).2.1
      _root_.Effective.Connectives.computable_certifiableOr φ ψ
      ((Effective.characterization idCommitment idCommitment_C_computable
        idCommitment_VC_computablePred φ).mpr ⟨hφc, hφm⟩)
      ((Effective.characterization idCommitment idCommitment_C_computable
        idCommitment_VC_computablePred ψ).mpr ⟨hψc, hψm⟩))

theorem Effective.Connectives.and_optimal (a b : Cell) :
    ∃ φ ψ : Claim (ℕ ⊕ ℕ) (Bool × Bool),
      ExactC a φ ∧ ExactC b ψ ∧ ExactC (a.meet b) (Base.ck3.Monimic.Composition.Claim.and φ ψ) := by
  obtain ⟨φ, ψ, hφ, hψ, h⟩ := _root_.Effective.Profiles.and_optimalG (Cell.toProfile a) (Cell.toProfile b)
  refine ⟨φ, ψ, ?_, ?_, ?_⟩
  · exact Cell.bridge.1 a ▸ ExactC.bridge _ φ hφ
  · exact Cell.bridge.1 b ▸ ExactC.bridge _ ψ hψ
  · rw [← Cell.meet.bridge] at h
    exact Cell.bridge.1 (a.meet b) ▸ ExactC.bridge _ _ h

theorem Effective.Connectives.or_optimal (a b : Cell) :
    ∃ φ ψ : Claim (ℕ ⊕ ℕ) (Bool × Bool),
      ExactC a φ ∧ ExactC b ψ ∧ ExactC (a.meet b) (Base.ck3.Monimic.Composition.Claim.or φ ψ) := by
  obtain ⟨φ, ψ, hφ, hψ, h⟩ := _root_.Effective.Profiles.or_optimalG (Cell.toProfile a) (Cell.toProfile b)
  refine ⟨φ, ψ, ?_, ?_, ?_⟩
  · exact Cell.bridge.1 a ▸ ExactC.bridge _ φ hφ
  · exact Cell.bridge.1 b ▸ ExactC.bridge _ ψ hψ
  · rw [← Cell.meet.bridge] at h
    exact Cell.bridge.1 (a.meet b) ▸ ExactC.bridge _ _ h

theorem Effective.Connectives.not_optimal (a : Cell) :
    ∃ φ : Claim (ℕ ⊕ ℕ) (Bool × Bool),
      ExactC a φ ∧ ExactC a.neg (Base.ck3.Monimic.Composition.Claim.not φ) := by
  obtain ⟨φ, hφ, h⟩ := _root_.Effective.Profiles.not_optimalG (Cell.toProfile a)
  refine ⟨φ, Cell.bridge.1 a ▸ ExactC.bridge _ φ hφ, ?_⟩
  rw [← Cell.neg.bridge] at h
  exact Cell.bridge.1 a.neg ▸ ExactC.bridge _ _ h

theorem Effective.Connectives.sound_rules_below :
    (∀ R : Cell → Cell → Cell, (∀ (a b : Cell) (φ ψ : Claim (ℕ ⊕ ℕ) (Bool × Bool)),
      ExactC a φ → ExactC b ψ →
        Holds computable inferInstance (R a b) (Base.ck3.Monimic.Composition.Claim.and φ ψ)) →
      ∀ a b, (R a b).le (a.meet b)) ∧
    (∀ R : Cell → Cell → Cell, (∀ (a b : Cell) (φ ψ : Claim (ℕ ⊕ ℕ) (Bool × Bool)),
      ExactC a φ → ExactC b ψ →
        Holds computable inferInstance (R a b) (Base.ck3.Monimic.Composition.Claim.or φ ψ)) →
      ∀ a b, (R a b).le (a.meet b)) ∧
    (∀ R : Cell → Cell, (∀ (a : Cell) (φ : Claim (ℕ ⊕ ℕ) (Bool × Bool)),
      ExactC a φ → Holds computable inferInstance (R a) (Base.ck3.Monimic.Composition.Claim.not φ)) →
      ∀ a, (R a).le a.neg) := by
  have hG := _root_.Effective.Profiles.sound_rules_belowG
  refine ⟨fun R hR a b => ?_, fun R hR a b => ?_, fun R hR a => ?_⟩
  · have h := hG.1 (fun p q => Cell.toProfile (R (Cell.ofProfile p) (Cell.ofProfile q)))
      (fun p q φ ψ hp hq => (Holds.bridge _ _).mp
        (hR _ _ φ ψ (ExactC.bridge p φ hp) (ExactC.bridge q ψ hq))) (Cell.toProfile a) (Cell.toProfile b)
    rw [Cell.bridge.1, Cell.bridge.1, ← Cell.meet.bridge] at h
    exact (Cell.le.bridge _ _).mpr h
  · have h := hG.2.1 (fun p q => Cell.toProfile (R (Cell.ofProfile p) (Cell.ofProfile q)))
      (fun p q φ ψ hp hq => (Holds.bridge _ _).mp
        (hR _ _ φ ψ (ExactC.bridge p φ hp) (ExactC.bridge q ψ hq))) (Cell.toProfile a) (Cell.toProfile b)
    rw [Cell.bridge.1, Cell.bridge.1, ← Cell.meet.bridge] at h
    exact (Cell.le.bridge _ _).mpr h
  · have h := hG.2.2 (fun p => Cell.toProfile (R (Cell.ofProfile p)))
      (fun p φ hp => (Holds.bridge _ _).mp (hR _ φ (ExactC.bridge p φ hp))) (Cell.toProfile a)
    rw [Cell.bridge.1, ← Cell.neg.bridge] at h
    exact (Cell.le.bridge _ _).mpr h

end Effective

end Checks.Strength

end

section

open Factoring Log

namespace Checks.Strength

/-! ### Declarations an earlier node already carries

Each of these has a checkpoint 1.0 strength theorem under its own name, so
this node's states the checkpoint 2 statement under `Checks.Strength.ck3`. -/

section Transport

theorem ck3.Transport.LiftChain.andScheme_enduringSound {Context EA CommA EB CommB : Type}
    {CA : Record EA → CommA} {ψ : Record EA → Prop}
    (prev : _root_.Factoring.LiftChain EA CommA CA ψ) (embed : CommA → EB)
    {φ : Claim EB Context} (hmφ : Monotone (prefixGrowth EB) φ) (W : Type)
    (Chk : Record EB → W → Prop) (hChkφ : ∀ w ξ, φ w ξ ↔ ∃ t, Chk w t)
    (Γ : Factoring.Commitment (prefixGrowth EB) CommB) :
    EnduringSound (prefixGrowth EB)
      (Base.ck3.Transport.LiftChain.andScheme (Context := Context) prev embed W Chk hChkφ Γ) :=
  _root_.Factoring.LiftChain.andScheme_enduringSound prefix_erases_nothing prev embed hmφ W Chk hChkφ Γ

theorem ck3.Transport.enduringScheme_imageSound_iff {Context : Type} [Nonempty Context]
    {E Comm : Type} (Γ : Factoring.Commitment (prefixGrowth E) Comm) :
    _root_.Checks.Strength.Base.ck5.Transport.VCImageSound Γ ↔
      ∀ (φ : Claim E Context) (hd : Determined φ), Monotone (prefixGrowth E) φ →
        ∀ (W : Type) (Chk : Record E → W → Prop) (hChk : ∀ w ξ, φ w ξ ↔ ∃ t, Chk w t),
        ∀ h c, (_root_.Checks.Strength.Base.ck5.Transport.schemeVerifier (enduringScheme Γ φ W Chk hChk)) h c →
          ∃ w, Γ.C w = h ∧ Base.ck3.Factoring.determinedProj φ hd w :=
  _root_.Factoring.enduringScheme_imageSound_iff Γ

theorem ck3.Transport.verified_lifts {Context : Type} [Nonempty Context] {EA EB CommB Comm : Type}
    (embed : Comm → EB) (Γ : Factoring.Commitment (prefixGrowth EA) Comm)
    (φ : Claim EA Context) (hd : Determined φ) (W : Type) (Chk : Record EA → W → Prop)
    (hChk : ∀ w ξ, φ w ξ ↔ ∃ t, Chk w t) (ΓB : Factoring.Commitment (prefixGrowth EB) CommB) :
    EnduringSound (prefixGrowth EB)
      (_root_.Checks.Strength.Base.ck5.Transport.liftingScheme (EA := EA) (Context := Context) embed Γ.C
        (ψ := Base.ck3.Factoring.determinedProj φ hd)
        (_root_.Checks.Strength.Base.ck5.Transport.schemeVerifier
          (Base.ck5.Factoring.snapshotScheme Γ φ W Chk hChk))
        (Base.ck5.Transport.snapshotScheme_complete Γ φ hd W Chk hChk)
        (Base.ck5.Transport.snapshotScheme_imageSound Γ φ hd W Chk hChk) ΓB) :=
  _root_.Factoring.liftingScheme_enduringSound prefix_erases_nothing embed Γ.C
    (Base.ck5.Factoring.snapshotScheme Γ φ W Chk hChk).V
    (Base.ck5.Transport.snapshotScheme_complete Γ φ hd W Chk hChk)
    (Base.ck5.Transport.snapshotScheme_imageSound Γ φ hd W Chk hChk) ΓB

end Transport

end Checks.Strength

end

/-! ## Strength, checkpoint 4

The trust owed is restated over `Factor`; the log's as-of family is the
general one at prefix growth. The guards cut at this checkpoint are proved
here from their successors: the settings of `non_crossing`, `stratum_face`,
and the uniform watcher pin. A cut whose name an earlier node's strength
theorem holds takes `Checks.Strength.ck4`. -/

section

open Factoring Log

namespace Checks.Strength

universe u

section Owed

variable {R X D : Type} {S : Stratum.{u}}

theorem Factoring.record_all_least_owed (G : Growth R) {A : Type} {eR : S.Enc R}
    {eX : S.Enc X} (rec : R → X → A) (d : R × A → D) (φ : R → X → Prop)
    (k : Base.ck4.Factoring.Owed) :
    Base.ck4.Factoring.Owes S eR eX G rec φ k →
      Base.ck4.Factoring.Owes S eR eX G (fun w ξ => d (w, rec w ξ)) φ k := fun h =>
  (Base.ck4.Factoring.Owes.bridge S eR eX G _ φ k).mpr
    (_root_.Factoring.record_all_least_owed G rec d φ k.toFactor
      ((Base.ck4.Factoring.Owes.bridge S eR eX G rec φ k).mp h))

end Owed

section AsOf

variable {Entry Context : Type}

theorem Factoring.asOf_monotone (w_t : Record Entry) (φ : Claim Entry Context) :
    Monotone (prefixGrowth Entry) (Base.ck4.Factoring.asOf w_t φ) :=
  _root_.Factoring.asOfAlong_monotone (fun _ _ _ => ext_trans) w_t φ

theorem Factoring.asOf_at_anchor (w_t : Record Entry) (φ : Claim Entry Context) (ξ : Context) :
    Base.ck4.Factoring.asOf w_t φ w_t ξ ↔ φ w_t ξ :=
  _root_.Factoring.asOfAlong_at_anchor (prefixGrowth Entry) w_t φ ξ

theorem Factoring.asOf_determined {φ : Claim Entry Context} (hd : Determined φ)
    (w_t : Record Entry) : Determined (Base.ck4.Factoring.asOf w_t φ) :=
  _root_.Factoring.asOfAlong_determined (prefixGrowth Entry) hd w_t

theorem Factoring.asOf_eq_asOfAlong (w_t : Record Entry) (φ : Claim Entry Context) :
    Base.ck4.Factoring.asOf w_t φ = _root_.Factoring.asOfAlong (prefixGrowth Entry) w_t φ :=
  show _ = _root_.Factoring.asOfAlong (prefixGrowth Entry) w_t φ from rfl

theorem ck4.Factoring.asOf_enduring {Comm : Type} (Γ : Commitment (prefixGrowth Entry) Comm)
    (φ : Claim Entry Context) (hd : Determined φ) (w_t : Record Entry) :
    _root_.Factoring.Verifiable oracle () Γ.C (prefixGrowth Entry).grow (Base.ck4.Factoring.asOf w_t φ) :=
  _root_.Log.asOf_enduring Γ φ hd w_t

end AsOf

/-! ### The guards cut at this checkpoint, from their successors -/

section Cuts

variable {R X : Type} {Entry Context : Type}

/-- Cut #5: certifiability at the oracle is determination, from the two
    lines with the context hidden and equality, at the oracle as the stratum
    and as the oracle, over the identity commitment. -/
theorem Factoring.oracle_certifiable_iff (φ : R → X → Prop) :
    Certifiable oracle () φ ↔ Determined φ :=
  (non_crossing_hidden_S_eq (eR := ()) (eC := ()) oracle_closed id trivial
      (fun _ _ h => h) trivial φ).symm.trans
    (non_crossing_hidden_oracle_eq id (fun _ _ h => h) φ)

/-- Cut #17: the snapshot leg at the oracle, from the oracle line with the
    context hidden and equality, at the binding prefix growth forces. -/
theorem ck4.Factoring.snapshot_oracle {Comm : Type} (Γ : Commitment (prefixGrowth Entry) Comm)
    (φ : Claim Entry Context) : _root_.Factoring.Verifiable oracle () Γ.C Eq φ ↔ Determined φ :=
  non_crossing_hidden_oracle_eq Γ.C (prefix_commitment_binds Γ) φ

/-- Cut #18: endurance is monotonicity for a determined claim, from the oracle
    line with the context hidden and growth. -/
theorem ck4.Factoring.endurance_iff_monotone {Comm : Type}
    (Γ : Commitment (prefixGrowth Entry) Comm) (φ : Claim Entry Context) (hd : Determined φ) :
    _root_.Factoring.Verifiable oracle () Γ.C (prefixGrowth Entry).grow φ ↔ Monotone (prefixGrowth Entry) φ :=
  (non_crossing_hidden_oracle_G Γ φ).trans ⟨And.right, fun hm => ⟨hd, hm⟩⟩

/-- Cut #104: the as-of restriction endures over a transitive growth, from the
    uniform watcher pin, where over a transitive growth the closure is the
    growth, and the oracle line with the context hidden and growth. -/
theorem Factoring.asOfAlong_verifiable {G : Growth R}
    (htrans : ∀ a b c, G.grow a b → G.grow b c → G.grow a c) {Comm : Type}
    (Γ : Commitment G Comm) {φ : R → X → Prop} (hd : Determined φ) (w_t : R) :
    _root_.Factoring.Verifiable oracle () Γ.C G.grow (asOfAlong G w_t φ) := by
  have hstar : ∀ {a b : R}, G.star a b → G.grow a b := fun hr => by
    induction hr with
    | refl => exact G.refl _
    | tail _ hg ih => exact htrans _ _ _ ih hg
  refine (non_crossing_hidden_oracle_G Γ _).mpr
    ⟨fun _ ξ ξ' => and_congr Iff.rfl (hd w_t ξ ξ'), fun w w' ξ ⟨hg, h⟩ hg' => ?_⟩
  obtain ⟨hr, h'⟩ := asOf_joint_monotone G φ (w, w_t) (w', w_t) ξ
    ⟨.tail (.refl w_t) hg, h⟩ ⟨hg', rfl⟩
  exact ⟨hstar hr, h'⟩

end Cuts

end Checks.Strength

end

section

open Factoring Effective Log

namespace Checks.Strength

variable {Entry Context : Type} [Primcodable Entry]

/-- Cut #21: a claim the computable stratum does not certify has no verifier
    within it, from the stratum face with the context hidden. -/
theorem Effective.certifiability_trilemma_impossibility {R X Comm : Type} [Primcodable R]
    [Primcodable Comm] (C : R → Comm) (hC : Computable C) {reach : R → R → Prop}
    (hrefl : ∀ w, reach w w) (φ : R → X → Prop)
    (hnc : ¬ Certifiable computable (inferInstance : Primcodable R) φ) :
    ¬ _root_.Factoring.Verifiable computable (inferInstance : Primcodable Comm) C reach φ :=
  (stratum_face computable_closed).1 hnc _ C hC hrefl

/-- Cut #8: the factoring is canonical, from the four lines with the context
    hidden, at the oracle and at the computable stratum, and the uniqueness of
    the factoring. -/
theorem Effective.factoring_canonical {Comm : Type} [Primcodable Comm]
    (Γ : Commitment (prefixGrowth Entry) Comm) [Primcodable Γ.VCProof] (hCComp : Computable Γ.C)
    (hVCComp : ComputablePred (fun p : Comm × Comm × Γ.VCProof => Γ.VC p.1 p.2.1 p.2.2)) :
    (∀ s g (φ : Claim Entry Context), _root_.Effective.verification Γ s g φ ↔
        ∃ _ : Determined φ, (s = true → Certifiable computable
          (inferInstance : Primcodable (Record Entry)) φ) ∧
            (g = true → Monotone (prefixGrowth Entry) φ)) ∧
    ∀ (A : Claim Entry Context → Prop) (B : Bool → ∀ φ, A φ → Prop)
      (C : Bool → Claim Entry Context → Prop),
      (∀ s g φ, _root_.Effective.verification Γ s g φ ↔ ∃ a : A φ, B s φ a ∧ C g φ) →
      (∀ φ a, B false φ a) → (∀ φ, C false φ) →
        (∀ φ, A φ ↔ Determined φ) ∧ (∀ φ (a : A φ), B true φ a ↔
          Certifiable computable (inferInstance : Primcodable (Record Entry)) φ) ∧
          (∀ φ, Determined φ → (C true φ ↔ Monotone (prefixGrowth Entry) φ)) := by
  let Cert : Claim Entry Context → Prop :=
    Certifiable computable (inferInstance : Primcodable (Record Entry))
  have hcert : ∀ φ : Claim Entry Context, Cert φ ↔ Determined φ ∧ Cert φ :=
    fun _ => ⟨fun h => ⟨h.determined, h⟩, And.right⟩
  have m_oo : ∀ φ : Claim Entry Context,
      _root_.Effective.verification Γ false false φ ↔ Determined φ :=
    non_crossing_hidden_oracle_eq Γ.C (prefix_commitment_binds Γ)
  have m_co : ∀ φ : Claim Entry Context,
      _root_.Effective.verification Γ true false φ ↔ Determined φ ∧ Cert φ := fun φ =>
    (non_crossing_hidden_S_eq computable_closed Γ.C hCComp (prefix_commitment_binds Γ)
      (PrimrecPred.computablePred (Primrec.eq : PrimrecRel (@Eq Comm))) φ).trans (hcert φ)
  have m_oe : ∀ φ : Claim Entry Context, _root_.Effective.verification Γ false true φ ↔
      Determined φ ∧ Monotone (prefixGrowth Entry) φ :=
    non_crossing_hidden_oracle_G Γ
  have m_ce : ∀ φ : Claim Entry Context, _root_.Effective.verification Γ true true φ ↔
      (Determined φ ∧ Cert φ) ∧ Monotone (prefixGrowth Entry) φ := fun φ =>
    (non_crossing_hidden_S_G computable_closed Γ inferInstance hCComp hVCComp φ).trans
      (and_congr_left' (hcert φ))
  refine ⟨fun s g φ => ?_, fun A B C hfac hB hC =>
    unique_fibred Determined Cert (Monotone (prefixGrowth Entry))
      (_root_.Effective.verification Γ) m_oo m_co m_oe A B C hfac hB hC⟩
  cases s <;> cases g
  · exact (m_oo φ).trans ⟨fun hd => ⟨hd, nofun, nofun⟩, fun ⟨hd, _⟩ => hd⟩
  · exact (m_oe φ).trans ⟨fun ⟨hd, hm⟩ => ⟨hd, nofun, fun _ => hm⟩,
      fun ⟨hd, _, hm⟩ => ⟨hd, hm rfl⟩⟩
  · exact (m_co φ).trans ⟨fun ⟨hd, hc⟩ => ⟨hd, fun _ => hc, nofun⟩,
      fun ⟨hd, hc, _⟩ => ⟨hd, hc rfl⟩⟩
  · exact (m_ce φ).trans ⟨fun ⟨⟨hd, hc⟩, hm⟩ => ⟨hd, fun _ => hc, fun _ => hm⟩,
      fun ⟨hd, hc, hm⟩ => ⟨⟨hd, hc rfl⟩, hm rfl⟩⟩

end Checks.Strength

end

/-! ## Strength, checkpoint 5

The lift's monotonicity and schemes hold over any growth that erases
nothing, and image-soundness of the extension proof over any growth; each
old statement at the log is the new one at prefix growth, which erases
nothing (`prefix_erases_nothing`). The snapshot construction is the enduring
construction at equality: the old statements over its own verifier follow
from the new ones by moving the certificate. Equivocation is stated over a
pair of growth maps. The three guards cut here are proved from their
successors. -/

section

open Factoring Log

namespace Checks.Strength

section Lift

variable {Context EA EB CommA CommB : Type}

theorem Transport.lift_monotone (embed : CommA → EB) (CA : Record EA → CommA)
    (ψ : Record EA → Prop) :
    Monotone (prefixGrowth EB) (fun wB (_ : Context) => _root_.Factoring.lift embed CA ψ wB) :=
  _root_.Factoring.lift_monotone prefix_erases_nothing embed CA ψ

theorem Transport.liftC_monotone (embed : CommA → EB) (CA : Record EA → CommA)
    (φ : Claim EA Context) : Monotone (prefixGrowth EB) (_root_.Factoring.liftC embed CA φ) :=
  _root_.Factoring.liftC_monotone prefix_erases_nothing embed CA φ

theorem Transport.liftedClaim_monotone (embed : CommA → EB) (CA : Record EA → CommA)
    (ψ : Record EA → Prop) :
    Monotone (prefixGrowth EB) (_root_.Factoring.liftedClaim (Context := Context) embed CA ψ) :=
  _root_.Factoring.liftedClaim_monotone prefix_erases_nothing embed CA ψ

theorem Transport.liftingScheme_enduringSound (embed : CommA → EB) (CA : Record EA → CommA)
    {ψ : Record EA → Prop} {P : Type} (V : CommA → P → Prop)
    (hcomplete : ∀ wA, ψ wA → ∃ c, V (CA wA) c)
    (himageSound : ∀ h c, V h c → ∃ wA, CA wA = h ∧ ψ wA)
    (Γ : Commitment (prefixGrowth EB) CommB) :
    EnduringSound (prefixGrowth EB)
      (Base.ck5.Transport.liftingScheme (Context := Context) embed CA V hcomplete himageSound Γ) :=
  _root_.Factoring.liftingScheme_enduringSound prefix_erases_nothing embed CA V hcomplete
    himageSound Γ

theorem Transport.liftingChainScheme_enduringSound (embed : CommA → EB)
    (CA : Record EA → CommA) {ψ : Record EA → Prop} {P : Type} (V : CommA → P → Prop)
    (hcomplete : ∀ wA, ψ wA → ∃ c, V (CA wA) c)
    (himageSound : ∀ h c, V h c → ∃ wA, CA wA = h ∧ ψ wA)
    {φ : Claim EB Context} (hmφ : Monotone (prefixGrowth EB) φ)
    (W : Type) (Chk : Record EB → W → Prop) (hChkφ : ∀ w ξ, φ w ξ ↔ ∃ t, Chk w t)
    (Γ : Commitment (prefixGrowth EB) CommB) :
    EnduringSound (prefixGrowth EB)
      (Base.ck5.Transport.liftingChainScheme embed CA V hcomplete himageSound W Chk hChkφ Γ) :=
  _root_.Factoring.liftingChainScheme_enduringSound prefix_erases_nothing embed CA V hcomplete
    himageSound hmφ W Chk hChkφ Γ

theorem ck5.Transport.LiftChain.andScheme_enduringSound {EA CommA EB CommB : Type}
    {CA : Record EA → CommA} {ψ : Record EA → Prop}
    (prev : _root_.Factoring.LiftChain EA CommA CA ψ) (embed : CommA → EB)
    {φ : Claim EB Context} (hmφ : Monotone (prefixGrowth EB) φ) (W : Type)
    (Chk : Record EB → W → Prop) (hChkφ : ∀ w ξ, φ w ξ ↔ ∃ t, Chk w t)
    (Γ : Commitment (prefixGrowth EB) CommB) :
    EnduringSound (prefixGrowth EB)
      (Base.ck5.Transport.LiftChain.andScheme (Context := Context) prev embed W Chk hChkφ Γ) :=
  _root_.Factoring.LiftChain.andScheme_enduringSound prefix_erases_nothing prev embed hmφ W Chk
    hChkφ Γ

theorem Transport.forced_at_enduring_scheme_level (embed : CommA → EB)
    (hinj : ∀ h h', embed h = embed h' → h = h') (CA : Record EA → CommA)
    {ψ : Record EA → Prop} {P : Type} (V : CommA → P → Prop)
    (Γ : Commitment (prefixGrowth EB) CommB)
    (hcomplete : ∀ w, _root_.Factoring.lift embed CA ψ w →
      ∃ c : Record EB × (CommA × P) × Γ.VCProof,
        (embed c.2.1.1 ∈ c.1 ∧ V c.2.1.1 c.2.1.2) ∧ Γ.VC (Γ.C c.1) (Γ.C w) c.2.2)
    (hsound : ∀ (w : Record EB) (c : Record EB × (CommA × P) × Γ.VCProof),
        (embed c.2.1.1 ∈ c.1 ∧ V c.2.1.1 c.2.1.2) ∧ Γ.VC (Γ.C c.1) (Γ.C w) c.2.2 →
        _root_.Factoring.lift embed CA ψ w) :
    (∀ wA, ψ wA → ∃ c, V (CA wA) c) ∧ (∀ h c, V h c → ∃ wA, CA wA = h ∧ ψ wA) :=
  _root_.Factoring.forced_at_enduring_scheme_level prefix_erases_nothing embed hinj CA V Γ
    hcomplete hsound

theorem Transport.forced_at_snapshot_scheme_level (embed : CommA → EB)
    (hinj : ∀ h h', embed h = embed h' → h = h') (CA : Record EA → CommA)
    {ψ : Record EA → Prop} {P : Type} (V : CommA → P → Prop)
    (Γ : Commitment (prefixGrowth EB) CommB)
    (hcomplete : ∀ w, _root_.Factoring.lift embed CA ψ w →
      ∃ c : Record EB × CommA × P, Γ.C c.1 = Γ.C w ∧ embed c.2.1 ∈ c.1 ∧ V c.2.1 c.2.2)
    (hsound : ∀ (w : Record EB) (c : Record EB × CommA × P),
        Γ.C c.1 = Γ.C w ∧ embed c.2.1 ∈ c.1 ∧ V c.2.1 c.2.2 → _root_.Factoring.lift embed CA ψ w) :
    (∀ wA, ψ wA → ∃ c, V (CA wA) c) ∧ (∀ h c, V h c → ∃ wA, CA wA = h ∧ ψ wA) :=
  _root_.Factoring.forced_at_snapshot_scheme_level embed hinj CA V Γ.C (prefix_commitment_binds Γ)
    hcomplete hsound

end Lift

section Snapshot

variable {Context : Type} [Nonempty Context] {EA EB CommB Comm : Type}

theorem Transport.snapshotScheme_complete (Γ : Commitment (prefixGrowth EB) Comm)
    (φ : Claim EB Context) (hd : Determined φ) (W : Type) (Chk : Record EB → W → Prop)
    (hChk : ∀ w ξ, φ w ξ ↔ ∃ t, Chk w t) :
    ∀ w, determinedProj φ hd w →
      ∃ c, (Base.ck5.Transport.schemeVerifier (Base.ck5.Factoring.snapshotScheme Γ φ W Chk hChk))
        (Γ.C w) c := fun w hw =>
  (Base.ck5.Factoring.snapshotScheme.bridge Γ (prefix_commitment_binds Γ) φ W Chk hChk (Γ.C w)).mpr
    (_root_.Factoring.snapshotScheme_complete Γ.C (prefix_commitment_binds Γ) φ hd W Chk hChk w hw)

theorem Transport.snapshotScheme_imageSound (Γ : Commitment (prefixGrowth EB) Comm)
    (φ : Claim EB Context) (hd : Determined φ) (W : Type) (Chk : Record EB → W → Prop)
    (hChk : ∀ w ξ, φ w ξ ↔ ∃ t, Chk w t) :
    ∀ h c, (Base.ck5.Transport.schemeVerifier (Base.ck5.Factoring.snapshotScheme Γ φ W Chk hChk))
        h c → ∃ w, Γ.C w = h ∧ determinedProj φ hd w := fun h c hv =>
  let ⟨c', hc'⟩ := (Base.ck5.Factoring.snapshotScheme.bridge Γ (prefix_commitment_binds Γ) φ W Chk
    hChk h).mp ⟨c, hv⟩
  _root_.Factoring.snapshotScheme_imageSound Γ.C (prefix_commitment_binds Γ) φ hd W Chk hChk h c' hc'

/-- The old verified lift, over the snapshot construction's own verifier,
    from the new one over the enduring construction at equality: a
    certificate of the first is one of the second with the committed value
    added as its extension proof. -/
theorem ck5.Transport.verified_lifts (embed : Comm → EB)
    (Γ : Commitment (prefixGrowth EA) Comm) (φ : Claim EA Context) (hd : Determined φ) (W : Type)
    (Chk : Record EA → W → Prop) (hChk : ∀ w ξ, φ w ξ ↔ ∃ t, Chk w t)
    (ΓB : Commitment (prefixGrowth EB) CommB) :
    EnduringSound (prefixGrowth EB)
      (Base.ck5.Transport.liftingScheme (EA := EA) (Context := Context) embed Γ.C
        (Base.ck5.Transport.schemeVerifier (Base.ck5.Factoring.snapshotScheme Γ φ W Chk hChk))
        (Base.ck5.Transport.snapshotScheme_complete Γ φ hd W Chk hChk)
        (Base.ck5.Transport.snapshotScheme_imageSound Γ φ hd W Chk hChk) ΓB) := by
  rintro w ⟨w₀, ⟨h, wA, t⟩, π⟩ ⟨⟨hm, hC, ht⟩, hvc⟩ w' ξ hg
  exact _root_.Factoring.verified_lifts prefix_erases_nothing embed Γ.C (prefix_commitment_binds Γ)
    φ hd W Chk hChk ΓB w (w₀, (h, (wA, t, h)), π) ⟨⟨hm, ht, hC⟩, hvc⟩ w' ξ hg

end Snapshot

section ImageSound

variable {Context : Type} [Nonempty Context]

theorem Transport.enduringScheme_imageSound_of {E Comm : Type}
    (Γ : Commitment (prefixGrowth E) Comm) (hΓ : Base.ck5.Transport.VCImageSound Γ)
    (φ : Claim E Context) (hd : Determined φ) (hm : Monotone (prefixGrowth E) φ) (W : Type)
    (Chk : Record E → W → Prop) (hChk : ∀ w ξ, φ w ξ ↔ ∃ t, Chk w t) :
    ∀ h c, (Base.ck5.Transport.schemeVerifier (enduringScheme Γ φ W Chk hChk)) h c →
      ∃ w, Γ.C w = h ∧ determinedProj φ hd w :=
  _root_.Factoring.enduringScheme_imageSound_of Γ hΓ φ hd hm W Chk hChk

theorem Transport.vcImageSound_of_enduringScheme_imageSound {E Comm : Type}
    (Γ : Commitment (prefixGrowth E) Comm)
    (h : ∀ h c, (Base.ck5.Transport.schemeVerifier (enduringScheme Γ (fun _ (_ : Context) => True)
        Unit (fun _ _ => True)
        (fun _ _ => ⟨fun _ => ⟨(), trivial⟩, fun _ => trivial⟩))) h c →
      ∃ w, Γ.C w = h ∧ determinedProj (X := Context) (fun _ _ => True)
        (fun _ _ _ => Iff.rfl) w) :
    Base.ck5.Transport.VCImageSound Γ :=
  _root_.Factoring.vcImageSound_of_enduringScheme_imageSound Γ h

theorem ck5.Transport.enduringScheme_imageSound_iff {E Comm : Type}
    (Γ : Commitment (prefixGrowth E) Comm) :
    Base.ck5.Transport.VCImageSound Γ ↔
      ∀ (φ : Claim E Context) (hd : Determined φ), Monotone (prefixGrowth E) φ →
        ∀ (W : Type) (Chk : Record E → W → Prop) (hChk : ∀ w ξ, φ w ξ ↔ ∃ t, Chk w t),
        ∀ h c, (Base.ck5.Transport.schemeVerifier (enduringScheme Γ φ W Chk hChk)) h c →
          ∃ w, Γ.C w = h ∧ determinedProj φ hd w :=
  _root_.Factoring.enduringScheme_imageSound_iff Γ

omit [Nonempty Context] in
theorem ck5.Transport.enduringScheme_not_imageSound {EB : Type} :
    ∃ (Γ : Commitment (prefixGrowth EB) (Option (Record EB)))
      (hChk : ∀ (_ : Record EB) (_ : Context), True ↔ ∃ _t : Unit, True),
      ∃ c, (Base.ck5.Transport.schemeVerifier (enduringScheme Γ (fun _ _ => True)
          Unit (fun _ _ => True) hChk)) none c ∧ ¬ ∃ w, Γ.C w = none :=
  _root_.Factoring.enduringScheme_not_imageSound (prefixGrowth EB) []

end ImageSound

section Equivocation

variable {Entry Context : Type}

theorem Instance.Identity.oneView_agreement_undetermined {e1 e2 : Entry} (hne : e1 ≠ e2) :
    ¬ Determined (X := Record Entry) (fun w ξ => viewsConsistent w ξ) :=
  _root_.Factoring.oneView_agreement_undetermined (prefixGrowth Entry)
    (singleton_not_consistent hne)

theorem Instance.Identity.divergence_monotone (tag : Entry → Bool) :
    Monotone (prefixGrowth Entry) (splitDiverge (Context := Context) tag) :=
  _root_.Factoring.divergence_monotone (G := prefixGrowth Entry) (fun _ _ _ => ext_trans)
    (fun _ _ _ ha hb => prefix_consistent_below ha hb)
    (fun w : Record Entry => w.filter tag) (fun w : Record Entry => w.filter (fun e => ! tag e))
    (fun _ _ ⟨u, h⟩ => ⟨u.filter tag, by subst h; exact List.filter_append _ _⟩)
    (fun _ _ ⟨u, h⟩ => ⟨u.filter (fun e => ! tag e), by subst h; exact List.filter_append _ _⟩)

end Equivocation

/-! ### The guards cut at this checkpoint, from their successors -/

section Cuts

/-- Cut #32: a neutral extension cannot cure, from the two Conservation iffs
    at the log. -/
theorem Factoring.neutral_cannot_cure {Context : Type} (EntryR New : Type)
    {φ : Claim EntryR Context} :
    (¬ Determined φ → ¬ Determined (erasurePullback EntryR New φ)) ∧
    (¬ Monotone (prefixGrowth EntryR) φ →
      ¬ Monotone (prefixGrowth (EntryR' EntryR New)) (erasurePullback EntryR New φ)) :=
  ⟨fun h hc => h ((erasurePullback_determined_iff EntryR New).mp hc),
   fun h hc => h ((erasurePullback_monotone_iff EntryR New).mp hc)⟩

/-- Cut #36: image-soundness survives a further lift conjoined with a native
    claim, from `LiftChain.verifierOf_spec` at a `stepAnd` hop over a base
    scheme whose claim records that `V` accepts. -/
theorem Factoring.liftedAndVerifier_imageSound {EA EB CommA CommB : Type} (embed : CommA → EB)
    (CA : Record EA → CommA) (CB : Record EB → CommB) {ψ : Record EA → Prop} {P : Type}
    (V : CommA → P → Prop) (himageSound : ∀ h c, V h c → ∃ wA, CA wA = h ∧ ψ wA)
    {φ : Record EB → Prop} (W : Type) (Chk : Record EB → W → Prop)
    (hφ : ∀ w, φ w ↔ ∃ t, Chk w t) :
    ∀ hB c, liftedAndVerifier embed CB V W Chk hB c →
      ∃ wB, CB wB = hB ∧ (lift embed CA ψ wB ∧ φ wB) := by
  let ψ' : Record EA → Prop := fun wA => ψ wA ∧ ∃ c, V (CA wA) c
  let s : Scheme oracle () CA (fun w (_ : Unit) => ψ' w) :=
    { Proof := P, eP := (), V := V, dec := trivial,
      complete := fun _ _ ⟨_, c, hc⟩ => ⟨c, hc⟩ }
  have hs : s.ImageSound := fun h c hv =>
    let ⟨wA, hCA, hψ⟩ := himageSound h c hv
    ⟨wA, hCA, fun _ => ⟨hψ, c, hCA ▸ hv⟩⟩
  intro hB c hv
  obtain ⟨wB, hw, hl⟩ :=
    LiftChain.verifierOf_spec (LiftChain.stepAnd (LiftChain.base CA ψ' s hs) embed CB φ W Chk hφ)
      hB c hv
  obtain ⟨⟨h, hm, wA, hc, hψ', -⟩, hφw⟩ := hl ()
  exact ⟨wB, hw, ⟨h, hm, wA, hc, hψ'⟩, hφw⟩

/-- Cut #98: disagreement has an enduring scheme, from `divergence_monotone`
    at the log, `splitDiverge_determined` and the oracle line with the context
    hidden and growth. -/
theorem Factoring.divergence_enduring {Entry Context Comm : Type}
    (Γ : Commitment (prefixGrowth Entry) Comm) (tag : Entry → Bool) :
    _root_.Factoring.Verifiable oracle () Γ.C (prefixGrowth _).grow (splitDiverge (Context := Context) tag) :=
  (non_crossing_hidden_oracle_G Γ _).mpr ⟨splitDiverge_determined tag,
    _root_.Factoring.divergence_monotone (G := prefixGrowth Entry) (fun _ _ _ => ext_trans)
      (fun _ _ _ ha hb => prefix_consistent_below ha hb)
      (fun w : Record Entry => w.filter tag) (fun w : Record Entry => w.filter (fun e => ! tag e))
      (fun _ _ ⟨u, h⟩ => ⟨u.filter tag, by subst h; exact List.filter_append _ _⟩)
      (fun _ _ ⟨u, h⟩ => ⟨u.filter (fun e => ! tag e), by subst h; exact List.filter_append _ _⟩)⟩

end Cuts

end Checks.Strength

end

/-! ## Strength, checkpoint 6a

The cell-indexed statements, re-derived over the frozen cells from the cube
forms that succeed them, through the cells' bridges; the closures of the
verifiable claims from `Factoring.verifiable_positive_closure`; the
statements the flat grammar made, where a successor entails them; and the
generalized computable-stratum lemmas at their old types. The statements
restated or lost at this checkpoint owe none (`lean-renames.tsv`). -/

section

open Factoring Effective Log
open Checks.Strength.Base.ck6a.Monimic.Grammar Checks.Strength.Base.ck6a.Monimic.Connectives
  Checks.Strength.Base.ck6a.Effective.Connectives

namespace Checks.Strength

section Optimality

theorem ck6a.Effective.Connectives.and_optimal (a b : Cell) :
    ∃ φ ψ : Claim (ℕ ⊕ ℕ) (Bool × Bool),
      ExactC a φ ∧ ExactC b ψ ∧ ExactC (a.meet b) (Factoring.Claim.and φ ψ) := by
  obtain ⟨φ, ψ, hφ, hψ, h⟩ := _root_.Effective.Profiles.and_optimalG (Cell.toProfile a) (Cell.toProfile b)
  refine ⟨φ, ψ, Cell.bridge.1 a ▸ ExactC.bridge _ φ hφ, Cell.bridge.1 b ▸ ExactC.bridge _ ψ hψ, ?_⟩
  rw [← Cell.meet.bridge] at h
  exact Cell.bridge.1 (a.meet b) ▸ ExactC.bridge _ _ h

theorem ck6a.Effective.Connectives.or_optimal (a b : Cell) :
    ∃ φ ψ : Claim (ℕ ⊕ ℕ) (Bool × Bool),
      ExactC a φ ∧ ExactC b ψ ∧ ExactC (a.meet b) (Factoring.Claim.or φ ψ) := by
  obtain ⟨φ, ψ, hφ, hψ, h⟩ := _root_.Effective.Profiles.or_optimalG (Cell.toProfile a) (Cell.toProfile b)
  refine ⟨φ, ψ, Cell.bridge.1 a ▸ ExactC.bridge _ φ hφ, Cell.bridge.1 b ▸ ExactC.bridge _ ψ hψ, ?_⟩
  rw [← Cell.meet.bridge] at h
  exact Cell.bridge.1 (a.meet b) ▸ ExactC.bridge _ _ h

theorem ck6a.Effective.Connectives.not_optimal (a : Cell) :
    ∃ φ : Claim (ℕ ⊕ ℕ) (Bool × Bool),
      ExactC a φ ∧ ExactC a.neg (Factoring.Claim.not φ) := by
  obtain ⟨φ, hφ, h⟩ := _root_.Effective.Profiles.not_optimalG (Cell.toProfile a)
  refine ⟨φ, Cell.bridge.1 a ▸ ExactC.bridge _ φ hφ, ?_⟩
  rw [← Cell.neg.bridge] at h
  exact Cell.bridge.1 a.neg ▸ ExactC.bridge _ _ h

theorem ck6a.Effective.Connectives.sound_rules_below :
    (∀ R : Cell → Cell → Cell, (∀ (a b : Cell) (φ ψ : Claim (ℕ ⊕ ℕ) (Bool × Bool)),
      ExactC a φ → ExactC b ψ →
        Holds computable inferInstance (R a b) (Factoring.Claim.and φ ψ)) →
      ∀ a b, (R a b).le (a.meet b)) ∧
    (∀ R : Cell → Cell → Cell, (∀ (a b : Cell) (φ ψ : Claim (ℕ ⊕ ℕ) (Bool × Bool)),
      ExactC a φ → ExactC b ψ →
        Holds computable inferInstance (R a b) (Factoring.Claim.or φ ψ)) →
      ∀ a b, (R a b).le (a.meet b)) ∧
    (∀ R : Cell → Cell, (∀ (a : Cell) (φ : Claim (ℕ ⊕ ℕ) (Bool × Bool)),
      ExactC a φ → Holds computable inferInstance (R a) (Factoring.Claim.not φ)) →
      ∀ a, (R a).le a.neg) := by
  have hG := _root_.Effective.Profiles.sound_rules_belowG
  refine ⟨fun R hR a b => ?_, fun R hR a b => ?_, fun R hR a => ?_⟩
  · have h := hG.1 (fun p q => Cell.toProfile (R (Cell.ofProfile p) (Cell.ofProfile q)))
      (fun p q φ ψ hp hq => (Holds.bridge _ _).mp
        (hR _ _ φ ψ (ExactC.bridge p φ hp) (ExactC.bridge q ψ hq))) (Cell.toProfile a) (Cell.toProfile b)
    rw [Cell.bridge.1, Cell.bridge.1, ← Cell.meet.bridge] at h
    exact (Cell.le.bridge _ _).mpr h
  · have h := hG.2.1 (fun p q => Cell.toProfile (R (Cell.ofProfile p) (Cell.ofProfile q)))
      (fun p q φ ψ hp hq => (Holds.bridge _ _).mp
        (hR _ _ φ ψ (ExactC.bridge p φ hp) (ExactC.bridge q ψ hq))) (Cell.toProfile a) (Cell.toProfile b)
    rw [Cell.bridge.1, Cell.bridge.1, ← Cell.meet.bridge] at h
    exact (Cell.le.bridge _ _).mpr h
  · have h := hG.2.2 (fun p => Cell.toProfile (R (Cell.ofProfile p)))
      (fun p φ hp => (Holds.bridge _ _).mp (hR _ φ (ExactC.bridge p φ hp))) (Cell.toProfile a)
    rw [Cell.bridge.1, ← Cell.neg.bridge] at h
    exact (Cell.le.bridge _ _).mpr h

/-- #9: the six cells are the bit triples whose certifiability bit implies
    their determination bit, from the triples the claims realize
    (`Effective.Profiles.cells_of_cube`): a cell is realized by the claim of
    its profile, and a realized triple is the exact cell of its claim. -/
theorem Monimic.Grammar.Cell.bits_iff (d c m : Bool) :
    (∃ x : Cell, x.det = d ∧ x.cert = c ∧ x.mono = m) ↔ (c = true → d = true) := by
  have hcube := _root_.Effective.Profiles.cells_of_cube (Entry := ℕ) d c m
  refine ⟨fun ⟨x, hd, hc, hm⟩ => hcube.mp ?_, fun h => ?_⟩
  · obtain ⟨φ, hφ⟩ := _root_.Effective.Profiles.cube_realized (Entry := ℕ) (Cell.toProfile x)
    have hx := Cell.bridge.1 x ▸ ExactC.bridge _ φ hφ
    exact ⟨φ, hd ▸ hx.1, hc ▸ hx.2.1, hm ▸ hx.2.2⟩
  · obtain ⟨φ, hd, hc, hm⟩ := hcube.mpr h
    refine ⟨Cell.ofProfile ⟨d, c, m⟩, ?_⟩
    have hb := Cell.ofBits.bridge (d := d) (c := d && c) (m := m)
      (fun h' => (Bool.and_eq_true _ _ ▸ h').1)
    have hdc : (d && c) = c := by cases d <;> cases c <;> simp_all
    exact ⟨congrArg Profile.det hb, (congrArg Profile.given hb).trans hdc, congrArg Profile.mono hb⟩

end Optimality

section Closure

variable {Entry Context : Type}

theorem ck6a.Monimic.Composition.and_closed_row1 {φ ψ : Claim Entry Context}
    (hφc : Certifiable oracle () φ) (hψc : Certifiable oracle () ψ)
    (hφm : Monotone (prefixGrowth Entry) φ) (hψm : Monotone (prefixGrowth Entry) ψ) :
    Certifiable oracle () (Factoring.Claim.and φ ψ) ∧
      Monotone (prefixGrowth Entry) (Factoring.Claim.and φ ψ) :=
  (Factoring.characterization oracle_closed (eR := ()) (eC := ()) idCommitment () trivial trivial _).mp
    ((_root_.Factoring.verifiable_positive_closure oracle_closed (eR := ()) (eC := ()) idCommitment ()
        trivial trivial).1
      φ ψ ((Factoring.characterization oracle_closed (eR := ()) (eC := ()) idCommitment () trivial trivial φ).mpr ⟨hφc, hφm⟩)
      ((Factoring.characterization oracle_closed (eR := ()) (eC := ()) idCommitment () trivial trivial ψ).mpr ⟨hψc, hψm⟩))

theorem ck6a.Monimic.Composition.or_closed_row1 {φ ψ : Claim Entry Context}
    (hφc : Certifiable oracle () φ) (hψc : Certifiable oracle () ψ)
    (hφm : Monotone (prefixGrowth Entry) φ) (hψm : Monotone (prefixGrowth Entry) ψ) :
    Certifiable oracle () (Factoring.Claim.or φ ψ) ∧
      Monotone (prefixGrowth Entry) (Factoring.Claim.or φ ψ) :=
  (Factoring.characterization oracle_closed (eR := ()) (eC := ()) idCommitment () trivial trivial _).mp
    ((_root_.Factoring.verifiable_positive_closure oracle_closed (eR := ()) (eC := ()) idCommitment ()
        trivial trivial).2.1
      oracle_certifiableOr φ ψ
      ((Factoring.characterization oracle_closed (eR := ()) (eC := ()) idCommitment () trivial trivial φ).mpr ⟨hφc, hφm⟩)
      ((Factoring.characterization oracle_closed (eR := ()) (eC := ()) idCommitment () trivial trivial ψ).mpr ⟨hψc, hψm⟩))

theorem ck6a.Monimic.Cells.undetermined_cell_empty {Comm : Type}
    (Γ : Factoring.Commitment (prefixGrowth Entry) Comm) (φ : Claim Entry Context)
    (hnd : ¬ Factoring.Determined φ) : ¬ _root_.Factoring.Verifiable oracle () Γ.C Eq φ :=
  _root_.Factoring.determination_face hnd Γ.C (fun _ => rfl)

theorem ck6a.Monimic.Cells.undetermined_cell_empty_nonmonotone {Comm : Type}
    (Γ : Factoring.Commitment (prefixGrowth Entry) Comm) (φ : Claim Entry Context)
    (hnd : ¬ Factoring.Determined φ) (_hnm : ¬ Factoring.Monotone (prefixGrowth Entry) φ) :
    ¬ _root_.Factoring.Verifiable oracle () Γ.C Eq φ :=
  _root_.Factoring.determination_face hnd Γ.C (fun _ => rfl)

variable [Primcodable Entry]

theorem ck6a.Effective.Composition.and_closed_row1_comp {φ ψ : Claim Entry Context}
    (hφc : Factoring.Certifiable computable (inferInstance : Primcodable (Record Entry)) φ)
    (hψc : Factoring.Certifiable computable (inferInstance : Primcodable (Record Entry)) ψ)
    (hφm : Factoring.Monotone (prefixGrowth Entry) φ) (hψm : Factoring.Monotone (prefixGrowth Entry) ψ) :
    Factoring.Certifiable computable (inferInstance : Primcodable (Record Entry)) (Claim.and φ ψ) ∧
      Factoring.Monotone (prefixGrowth Entry) (Claim.and φ ψ) :=
  (Effective.characterization idCommitment idCommitment_C_computable
      idCommitment_VC_computablePred _).mp
    ((_root_.Factoring.verifiable_positive_closure computable_closed idCommitment inferInstance
        idCommitment_C_computable idCommitment_VC_computablePred).1 φ ψ
      ((Effective.characterization idCommitment idCommitment_C_computable
        idCommitment_VC_computablePred φ).mpr ⟨hφc, hφm⟩)
      ((Effective.characterization idCommitment idCommitment_C_computable
        idCommitment_VC_computablePred ψ).mpr ⟨hψc, hψm⟩))

theorem ck6a.Effective.Composition.or_closed_row1_comp {φ ψ : Claim Entry Context}
    (hφc : Factoring.Certifiable computable (inferInstance : Primcodable (Record Entry)) φ)
    (hψc : Factoring.Certifiable computable (inferInstance : Primcodable (Record Entry)) ψ)
    (hφm : Factoring.Monotone (prefixGrowth Entry) φ) (hψm : Factoring.Monotone (prefixGrowth Entry) ψ) :
    Factoring.Certifiable computable (inferInstance : Primcodable (Record Entry)) (Claim.or φ ψ) ∧
      Factoring.Monotone (prefixGrowth Entry) (Claim.or φ ψ) :=
  (Effective.characterization idCommitment idCommitment_C_computable
      idCommitment_VC_computablePred _).mp
    ((_root_.Factoring.verifiable_positive_closure computable_closed idCommitment inferInstance
        idCommitment_C_computable idCommitment_VC_computablePred).2.1
      _root_.Effective.Connectives.computable_certifiableOr φ ψ
      ((Effective.characterization idCommitment idCommitment_C_computable
        idCommitment_VC_computablePred φ).mpr ⟨hφc, hφm⟩)
      ((Effective.characterization idCommitment idCommitment_C_computable
        idCommitment_VC_computablePred ψ).mpr ⟨hψc, hψm⟩))

end Closure

section Generalized

variable {Entry Context : Type} [Primcodable Entry]

theorem ck6a.Effective.Connectives.computable_certifiableOr :
    CertifiableOr computable (inferInstance : Primcodable (Record Entry)) :=
  _root_.Effective.Connectives.computable_certifiableOr

theorem Effective.Composition.certifiable_or {X : Type} {φ ψ : Record Entry → X → Prop}
    (h₁ : Factoring.Certifiable computable (inferInstance : Primcodable (Record Entry)) φ)
    (h₂ : Factoring.Certifiable computable (inferInstance : Primcodable (Record Entry)) ψ) :
    Factoring.Certifiable computable (inferInstance : Primcodable (Record Entry))
      (fun w ξ => φ w ξ ∨ ψ w ξ) :=
  _root_.Effective.Connectives.certifiable_or h₁ h₂

theorem Effective.Connectives.emptyRecord_certifiable :
    Factoring.Certifiable computable (inferInstance : Primcodable (Record ℕ)) (emptyClaim ℕ Bool) :=
  _root_.Effective.Profiles.emptyClaim_certifiable Bool

theorem Effective.Connectives.exists_diverges : ∃ e : ℕ, Effective.NonCertifiable.Diverges e :=
  _root_.Effective.Profiles.exists_diverges

theorem Effective.Connectives.haltClaim_certifiable :
    Factoring.Certifiable computable (inferInstance : Primcodable (Record ℕ)) haltClaim :=
  certifiable_congr (fun w ξ => haltClaim.bridge w ξ)
    (_root_.Effective.Profiles.haltClaim_certifiable (Entry := ℕ) Bool)

end Generalized

section Tools

variable {E E' : Type} [Primcodable E] [Primcodable E']

theorem Effective.Connectives.certifiable_comp {X X' : Type} {φ : Record E → X → Prop}
    {f : Record E' → Record E} (hf : Computable f) (g : X' → X)
    (h : Factoring.Certifiable computable (inferInstance : Primcodable (Record E)) φ) :
    Factoring.Certifiable computable (inferInstance : Primcodable (Record E'))
      (fun w ξ => φ (f w) (g ξ)) :=
  _root_.Effective.Connectives.certifiable_comp hf g h

end Tools

section Grammar

open _root_.Log.QueryProof _root_.Log.Positional
open Checks.Strength.Base.ck6a.Monimic.PositionalGrammar

variable {Entry Context : Type}

/-- The positive half over cells, from the positive half over profiles: a
    term's row, read as a profile, is the profile its kind declares. -/
theorem Effective.PositionalHonest.term_cell_positive_sound {M : Nat → Nat → Type}
    {Γm : PositionalMonoid M} {V : Type}
    (t : @Base.ck6b.Monimic.PositionalGrammar.PositionalTerm Entry Context M Γm V) :
    Cell.positiveSignature (PositionalTerm.cell t) (Base.ck6b.Monimic.PositionalGrammar.denote Context t) := by
  have h := _root_.Effective.PositionalHonest.term_positive_sound
    (Base.ck6b.Monimic.PositionalGrammar.PositionalTerm.toNew t)
  rw [(Base.ck6b.Monimic.PositionalGrammar.PositionalTerm.bridge).1 t,
    ← Base.ck6b.Monimic.PositionalGrammar.denote.bridge t, ← PositionalTerm.cell.bridge t] at h
  exact (Cell.positiveSignature.bridge _ _).mpr h

/-- A flat world read represented by a fold without the context would be
    determined (`Factoring.determined_iff_factors`), which a separating
    context pair refutes. -/
theorem Monimic.Grammar.worldFixed_no_uniform_fold {M V : Type} (Γm : FoldMonoid M)
    (μ : Entry → Context → M) (finalize : M → V) (a b : Nat) (v : V)
    (w : Record Entry) (ξ₁ ξ₂ : Context)
    (hsep : ¬ (b ≤ w.length ∧ finalize (_root_.Log.rangeFold Γm (fun e => μ e ξ₁) w a b) = v ↔
               b ≤ w.length ∧ finalize (_root_.Log.rangeFold Γm (fun e => μ e ξ₂) w a b) = v)) :
    ¬ ∃ (μ' : Entry → M) (finalize' : M → V) (a' b' : Nat) (v' : V), ∀ w' ξ,
        denote Context (Term.worldFixed (Γm := Γm) μ finalize a b v) w' ξ
          ↔ b' ≤ w'.length ∧ finalize' (_root_.Log.rangeFold Γm μ' w' a' b') = v' := by
  rintro ⟨μ', finalize', a', b', v', hrep⟩
  haveI : Nonempty Context := ⟨ξ₁⟩
  have hdet := (_root_.Factoring.determined_iff_factors
    (denote Context (Term.worldFixed (Γm := Γm) μ finalize a b v))).mpr
    ⟨fun w' => b' ≤ w'.length ∧ finalize' (_root_.Log.rangeFold Γm μ' w' a' b') = v',
      funext fun w' => funext fun ξ => propext (hrep w' ξ)⟩
  exact hsep (hdet w ξ₁ ξ₂)

/-- Every list homomorphism is a flat term's denotation, from positional
    coverage at the flat monoid: the moving record read from `0` is the
    positional one (`Term.bridge`), and the positional term `coverage_moving`
    names reads the whole record's summary. -/
theorem Monimic.PositionalGrammar.coverage_flat {M : Type} {h : Record Entry → M} (hh : IsListHom h)
    (v : M) :
    ∃ (Γm : FoldMonoid M) (t : @Term Entry Context M Γm M),
      ∀ w (ξ : Context), denote Context t w ξ ↔ h w = v := by
  obtain ⟨Γm, h0, happ⟩ := hh
  refine ⟨Γm, Term.checkedMoving (Γm := Γm) (fun e => h [e]) id 0 v, fun w ξ => ?_⟩
  have hcov := _root_.Log.PositionalGrammar.coverage_moving (flat Γm)
    (ofListHom_isLocalHom Γm h h0 happ) (fun {_ _} (x : M) => x) 0 v w ξ
  rw [measureOf_ofListHom] at hcov
  refine (Term.bridge Γm (fun e => h [e]) id v w ξ).trans (hcov.trans ?_)
  show (∃ _ : (0 : Nat) ≤ w.length, h (slice w 0 w.length) = v) ↔ h w = v
  rw [slice_full]
  exact ⟨fun ⟨_, heq⟩ => heq, fun heq => ⟨Nat.zero_le _, heq⟩⟩

end Grammar

end Checks.Strength

end

/-! ## Strength, checkpoint 6a: the rule's soundness

The cell rule's soundness, at any stratum, is a projection of
`Factoring.rule_sound` read through the cells' bridges: a cell's bits are its
profile's, and the meet and negation of cells are those of their profiles. The
statements of checkpoint 3's evidence, over its frozen connectives, follow the
same way. -/

section

open Factoring Log
open Checks.Strength.Base.ck6a.Monimic.Grammar Checks.Strength.Base.ck6a.Monimic.Connectives

namespace Checks.Strength

universe u

section RuleSound

variable {Entry Context : Type} {S : Stratum.{u}} {eR : S.Enc (Record Entry)} {a b : Cell}
  {φ ψ : Claim Entry Context}

/-- A meet's bits are the parts' bits, conjoined. -/
private theorem meet_bits (a b : Cell) :
    (a.meet b).det = (a.det && b.det) ∧ (a.meet b).cert = (a.cert && b.cert) ∧
      (a.meet b).mono = (a.mono && b.mono) := by
  have h := Cell.meet.bridge a b
  simp only [Cell.toProfile, Profile.meet, Profile.mk.injEq] at h
  exact h

/-- A negation's bits: determination kept, the other two cleared. -/
private theorem neg_bits (a : Cell) :
    a.neg.det = a.det ∧ a.neg.cert = false ∧ a.neg.mono = false := by
  have h := Cell.neg.bridge a
  simp only [Cell.toProfile, Profile.neg, Profile.mk.injEq] at h
  exact h

open Classical in
theorem ck6a.Monimic.Connectives.holds_and (hS : S.Closed) (ha : Holds S eR a φ)
    (hb : Holds S eR b ψ) : Holds S eR (a.meet b) (Factoring.Claim.and φ ψ) := by
  have hr := _root_.Factoring.rule_sound S eR (prefixGrowth Entry) φ ψ
  simp only [conditions, Bool.and_eq_true, decide_eq_true_eq] at hr
  obtain ⟨hd, hc, hm⟩ := meet_bits a b
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [hd, Bool.and_eq_true] at h; exact hr.1 ⟨ha.1 h.1, hb.1 h.2⟩
  · rw [hc, Bool.and_eq_true] at h; exact hr.2.1 hS ⟨ha.2.1 h.1, hb.2.1 h.2⟩
  · rw [hm, Bool.and_eq_true] at h; exact hr.2.2.1 ⟨ha.2.2 h.1, hb.2.2 h.2⟩

open Classical in
theorem ck6a.Monimic.Connectives.holds_or (hS : Factoring.CertifiableOr S eR) (ha : Holds S eR a φ)
    (hb : Holds S eR b ψ) : Holds S eR (a.meet b) (Factoring.Claim.or φ ψ) := by
  have hr := _root_.Factoring.rule_sound S eR (prefixGrowth Entry) φ ψ
  simp only [conditions, Bool.and_eq_true, decide_eq_true_eq] at hr
  obtain ⟨hd, hc, hm⟩ := meet_bits a b
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [hd, Bool.and_eq_true] at h; exact hr.2.2.2.1 ⟨ha.1 h.1, hb.1 h.2⟩
  · rw [hc, Bool.and_eq_true] at h; exact hr.2.2.2.2.1 hS ⟨ha.2.1 h.1, hb.2.1 h.2⟩
  · rw [hm, Bool.and_eq_true] at h; exact hr.2.2.2.2.2.1 ⟨ha.2.2 h.1, hb.2.2 h.2⟩

open Classical in
theorem ck6a.Monimic.Connectives.holds_not (ha : Holds S eR a φ) :
    Holds S eR a.neg (Factoring.Claim.not φ) := by
  have hr := (_root_.Factoring.rule_sound S eR (prefixGrowth Entry) φ φ).2.2.2.2.2.2
  simp only [conditions] at hr
  obtain ⟨hd, hc, hm⟩ := neg_bits a
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [hd] at h; exact of_decide_eq_true (hr ▸ decide_eq_true (ha.1 h))
  · rw [hc] at h; exact absurd h Bool.false_ne_true
  · rw [hm] at h; exact absurd h Bool.false_ne_true

open Classical in
theorem Monimic.Connectives.holds_and (hS : S.Closed) (ha : Holds S eR a φ)
    (hb : Holds S eR b ψ) :
    Holds S eR (a.meet b) (Base.ck3.Monimic.Composition.Claim.and φ ψ) := by
  have hr := _root_.Factoring.rule_sound S eR (prefixGrowth Entry) φ ψ
  simp only [conditions, Bool.and_eq_true, decide_eq_true_eq] at hr
  obtain ⟨hd, hc, hm⟩ := meet_bits a b
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [hd, Bool.and_eq_true] at h; exact hr.1 ⟨ha.1 h.1, hb.1 h.2⟩
  · rw [hc, Bool.and_eq_true] at h; exact hr.2.1 hS ⟨ha.2.1 h.1, hb.2.1 h.2⟩
  · rw [hm, Bool.and_eq_true] at h; exact hr.2.2.1 ⟨ha.2.2 h.1, hb.2.2 h.2⟩

open Classical in
theorem Monimic.Connectives.holds_or (hS : Base.ck3.Monimic.Connectives.CertifiableOr S eR)
    (ha : Holds S eR a φ) (hb : Holds S eR b ψ) :
    Holds S eR (a.meet b) (Base.ck3.Monimic.Composition.Claim.or φ ψ) := by
  have hr := _root_.Factoring.rule_sound S eR (prefixGrowth Entry) φ ψ
  simp only [conditions, Bool.and_eq_true, decide_eq_true_eq] at hr
  obtain ⟨hd, hc, hm⟩ := meet_bits a b
  have hO := (Base.ck3.Monimic.Connectives.CertifiableOr.bridge S eR).mp hS
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [hd, Bool.and_eq_true] at h; exact hr.2.2.2.1 ⟨ha.1 h.1, hb.1 h.2⟩
  · rw [hc, Bool.and_eq_true] at h; exact hr.2.2.2.2.1 hO ⟨ha.2.1 h.1, hb.2.1 h.2⟩
  · rw [hm, Bool.and_eq_true] at h; exact hr.2.2.2.2.2.1 ⟨ha.2.2 h.1, hb.2.2 h.2⟩

open Classical in
theorem Monimic.Connectives.holds_not (ha : Holds S eR a φ) :
    Holds S eR a.neg (Base.ck3.Monimic.Composition.Claim.not φ) := by
  have hr := (_root_.Factoring.rule_sound S eR (prefixGrowth Entry) φ φ).2.2.2.2.2.2
  simp only [conditions] at hr
  obtain ⟨hd, hc, hm⟩ := neg_bits a
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [hd] at h; exact of_decide_eq_true (hr ▸ decide_eq_true (ha.1 h))
  · rw [hc] at h; exact absurd h Bool.false_ne_true
  · rw [hm] at h; exact absurd h Bool.false_ne_true

end RuleSound

end Checks.Strength

end

/-! ## Strength, checkpoint 6b

The window scheme's fold is the log's window fold, and the compound tags
over six-kind terms are tags over their images. -/

section

open Factoring Log

namespace Checks.Strength

/-- A cover's blocks fold to the window's fold, read through the frozen
    copy's bridge. -/
theorem Instance.Window.cover_fold_eq_windowFold {Entry M : Type} (Γm : FoldMonoid M)
    (μ : Entry → M) (D : _root_.Log.Window.Decomposition) (w : Record Entry) (a b : Nat) :
    (D.cover a b).foldl (fun acc blk => Γm.op acc (_root_.Log.Window.blockFold Γm μ w blk)) Γm.e
      = Base.ck6b.Instance.Window.windowFold Γm μ w a b :=
  (_root_.Log.Window.cover_fold_eq_rangeFold Γm μ D w a b).trans
    (Base.ck6b.Instance.Window.windowFold.bridge Γm μ w a b).symm

/-- The guard cut at this checkpoint, #62: the boundary theorem as a fold is
    the boundary theorem with the characterization of the positional
    homomorphisms as finalized folds. -/
theorem Log.PositionalBoundary.representation_fold {Entry Comm Val : Type}
    {M : Nat → Nat → Type} (Γm : _root_.Log.Positional.PositionalMonoid M)
    (Γ : _root_.Factoring.Commitment (prefixGrowth Entry) Comm)
    (Op : Comm → (blk : _root_.Log.Window.Block) → M blk.1 (blk.1 + blk.2) → Prop)
    (finalize : ∀ {a b : Nat}, M a b → Val)
    (q : (a b : Nat) → (w : Record Entry) → a ≤ b → b ≤ w.length → Val)
    (hloc : _root_.Log.PositionalBoundary.QueryLocal q)
    (hsound : _root_.Log.PositionalBoundary.Sound Γm Γ Op finalize q)
    (hcomp : _root_.Log.PositionalBoundary.Complete Γm Γ Op finalize q)
    (hfaithful : _root_.Log.PositionalBoundary.NonOverRevealing Γm Γ Op finalize) :
    ∃ μ : _root_.Log.Positional.PositionalMeasure M Entry, ∀ (w : Record Entry) (a b : Nat)
      (hab : a ≤ b) (hb : b ≤ w.length),
        q a b w hab hb = finalize (_root_.Log.Positional.positionalFold Γm μ w a b hab hb) := by
  obtain ⟨hh, hhh, hq⟩ :=
    _root_.Log.PositionalBoundary.representation Γm Γ Op finalize q hloc hsound hcomp hfaithful
  obtain ⟨μ, hμ⟩ := (_root_.Log.Positional.isLocalHom_iff_fold Γm hh).mp hhh
  exact ⟨μ, fun w a b hab hb => by rw [hq, ← hμ w a b hab hb]⟩

/-- The guard cut at this checkpoint, #71: the boundary theorem applied to the
    positional window scheme, its locality, soundness and completeness from
    the scheme's own opening hypotheses. -/
theorem Log.PositionalWindow.positionalWindow_representation {Entry : Type}
    {M : Nat → Nat → Type} (Γm : _root_.Log.Positional.PositionalMonoid M) {V : Type} {Comm : Type}
    (Γ : _root_.Factoring.Commitment (prefixGrowth Entry) Comm)
    (Op : _root_.Log.PositionalWindow.BlockOpener Comm M) (D : _root_.Log.Window.Decomposition)
    (μ : _root_.Log.Positional.PositionalMeasure M Entry) (finalize : ∀ {a b : Nat}, M a b → V)
    (P : _root_.Log.Window.Block → Prop)
    (hc : _root_.Log.PositionalWindow.OpeningCompleteOn Γm Γ Op μ P)
    (hP : ∀ a b, ∀ blk ∈ D.cover a b, P blk) (H : _root_.Log.PositionalWindow.OpeningSound Γm Γ Op μ)
    (hfaithful : _root_.Log.PositionalBoundary.NonOverRevealing Γm Γ Op.openBlock finalize) :
    ∃ hh : _root_.Log.Positional.Summary M Entry, _root_.Log.Positional.IsLocalPositionalHom Γm hh ∧
      ∀ (w : Record Entry) (a b : Nat) (hab : a ≤ b) (hb : b ≤ w.length),
        _root_.Log.PositionalWindow.windowQuery Γm μ finalize a b w hab hb
          = finalize (hh a b w hab hb) :=
  _root_.Log.PositionalBoundary.representation Γm Γ Op.openBlock finalize
    (_root_.Log.PositionalWindow.windowQuery Γm μ finalize)
    (_root_.Log.PositionalWindow.windowQuery_local Γm μ finalize)
    (_root_.Log.PositionalWindow.sound_of_openingSound Γm Γ Op μ finalize H)
    (_root_.Log.PositionalWindow.complete_of_openingCompleteOn Γm Γ Op D μ finalize P hc hP) hfaithful

/-- The guard cut at this checkpoint, #79: a checked fixed term's denotation
    is determined and monotone by the positive half at its profile, the top
    one, and so verifiable for good at the oracle by `non_crossing`'s line
    for a hidden context, the oracle and the growth. -/
theorem Log.PositionalGrammar.checkedFixed_sound {Entry Context : Type} {M : Nat → Nat → Type}
    (Γm : _root_.Log.Positional.PositionalMonoid M) {V : Type} {Comm : Type}
    (Γ : _root_.Factoring.Commitment (prefixGrowth Entry) Comm)
    (μ : _root_.Log.Positional.PositionalMeasure M Entry) (finalize : ∀ {a b : Nat}, M a b → V)
    (a b : Nat) (v : V) :
    _root_.Factoring.Determined (_root_.Log.PositionalGrammar.denote Context
        (_root_.Log.PositionalGrammar.PositionalTerm.checkedFixed (Γm := Γm) μ finalize a b v)) ∧
      _root_.Factoring.Monotone (prefixGrowth Entry) (_root_.Log.PositionalGrammar.denote Context
        (_root_.Log.PositionalGrammar.PositionalTerm.checkedFixed (Γm := Γm) μ finalize a b v)) ∧
      _root_.Factoring.Verifiable oracle () Γ.C (prefixGrowth Entry).grow
        (_root_.Log.PositionalGrammar.denote Context
          (_root_.Log.PositionalGrammar.PositionalTerm.checkedFixed (Γm := Γm) μ finalize a b v)) := by
  obtain ⟨hd, hm⟩ := _root_.Effective.PositionalHonest.term_positive_sound
    (_root_.Log.PositionalGrammar.PositionalTerm.checkedFixed (Context := Context) (Γm := Γm)
      μ finalize a b v)
  exact ⟨hd rfl, hm rfl, (_root_.Factoring.non_crossing_hidden_oracle_G Γ _).mpr ⟨hd rfl, hm rfl⟩⟩

/-- No tag over six-kind terms over-claims: it is a tag over their images. -/
theorem Effective.PositionalHonest.TaggedG.no_overclaim {Entry Context : Type} [Primcodable Entry]
    [Primcodable Context] {p : Profile} {φ : Claim Entry Context}
    (h : Base.ck6b.Effective.PositionalHonest.TaggedG p φ) :
    _root_.Effective.PositionalHonest.positiveSignature p φ ∧
      _root_.Effective.PositionalHonest.givenSignature p φ :=
  _root_.Effective.PositionalHonest.TaggedG.no_overclaim
    (Base.ck6b.Effective.PositionalHonest.TaggedG.bridge h)

end Checks.Strength

end

/-! ## Frozen copies, checkpoint 7

The id-keyed form of the provenance threshold is retired: a vouch names an
id, and two parts sharing an id let one part's establishment stand for the
other's. The node-wise `Evidence.ProvenanceThreshold` is the definition. -/

section

open Factoring Evidence

namespace Checks.Strength.Base.ck7.Docimastic

variable {Payload Label Signer : Type} [DecidableEq Label]

/-- Frozen: the id-keyed provenance threshold. -/
def ProvenanceFloorByBasis (wellFormed : Payload → Bool) (labelOf : Payload → Label) (closureOk : Payload → Bool)
    (P : Policy Signer) (σ : EvidenceRecord Signer Label) (a : Node Payload) : Prop :=
  ∀ m ∈ depclosure a, m.seed? = false →
    ∃ i payload inputs, m = Node.derived i payload inputs ∧
      ∃ s, Evidence.vouch s i (labelOf payload) ∈ basis wellFormed labelOf closureOk P σ a

/-- The node-wise threshold gives the id-keyed one, on every artifact: a
    part's own vouch is in the basis. The converse needs ids unique in the
    closure (`Evidence.Identified`); without it, a vouch for one part can
    stand for another part sharing its id, so the bridge runs one way. -/
theorem ProvenanceFloorByBasis.bridge (wellFormed : Payload → Bool) (labelOf : Payload → Label)
    (closureOk : Payload → Bool) (P : Policy Signer) (σ : EvidenceRecord Signer Label)
    (a : Node Payload) (h : ProvenanceThreshold wellFormed labelOf P σ a) :
    ProvenanceFloorByBasis wellFormed labelOf closureOk P σ a := by
  intro m hm hs
  obtain ⟨i, payload, inputs, rfl, hest⟩ := h m hm hs
  have hv := hest
  simp only [established, Bool.and_eq_true_iff, List.any_eq_true] at hv
  obtain ⟨_, e, he, hmatch⟩ := hv
  cases e with
  | corroboration _ _ => simp at hmatch
  | vouch s t label =>
      simp only [Bool.and_eq_true_iff, decide_eq_true_eq] at hmatch
      obtain ⟨⟨hs', rfl⟩, rfl⟩ := hmatch
      refine ⟨t, payload, inputs, rfl, s, ?_⟩
      simp only [basis, List.mem_filter, hs', Bool.true_and, List.any_eq_true]
      exact ⟨he, _, hm, by simp [Node.id, hest]⟩

end Checks.Strength.Base.ck7.Docimastic

end

/-! ## Strength, checkpoint 7

The seed residue no longer takes a realization it never used: its first
half is that no scheme for the binding claim is snapshot-sound, from which
no seed is discharged under any realization. -/

section

open Factoring Evidence Log

namespace Checks.Strength

/-- Every seed is undischargeable under the realization `ρ`, and residual:
    no scheme for the binding claim is snapshot-sound, so none discharges a
    seed, whichever realization reads its record. -/
theorem Docimastic.seeds_undischargeable_and_residual {Payload Entry Context Label Signer : Type}
    [DecidableEq Label] {Comm : Type} (Γ : Factoring.Commitment (prefixGrowth Entry) Comm)
    (φ_bind : Claim Entry Context) (hfiber : ¬ Factoring.Determined φ_bind) (a : Node Payload)
    (ρ : RecordRealization Payload Entry a)
    (wellFormed : Payload → Bool) (labelOf : Payload → Label) (closureOk : Payload → Bool)
    (P : Policy Signer) (σ : EvidenceRecord Signer Label) :
    ∀ S : Scheme oracle () Γ.C φ_bind, ∀ m ∈ depclosure a, m.seed? = true →
      ¬ Discharges Γ φ_bind ρ S m ∧ m ∈ openSurface wellFormed labelOf closureOk P σ a :=
  fun S m hmem hseed =>
    let h := _root_.Evidence.seeds_undischargeable_and_residual Γ φ_bind hfiber a wellFormed labelOf
      closureOk P σ S m hmem hseed
    ⟨fun hd => h.1 hd.1, h.2⟩

/-- The guard cut at this checkpoint, #27: the open surface shrinks as
    evidence arrives, because closure is monotone, so its distinct count
    shrinks too. -/
theorem Evidence.card_openSurface_anti_evidence {Payload Label Signer : Type} [DecidableEq Label]
    [DecidableEq Payload] (wellFormed : Payload → Bool)
    (labelOf : Payload → Label) (closureOk : Payload → Bool) (P : Policy Signer)
    {σ σ' : EvidenceRecord Signer Label} (hg : Incl σ σ') (a : Node Payload) :
    card (openSurface wellFormed labelOf closureOk P σ' a) ≤
      card (openSurface wellFormed labelOf closureOk P σ a) := by
  refine card_le_of_subset fun m hm => ?_
  simp only [openSurface, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hm ⊢
  exact ⟨hm.1, fun hc => hm.2
    (_root_.Evidence.closedClaim_monotone wellFormed labelOf closureOk P σ σ' m hc hg)⟩

/-- The guard cut at this checkpoint, #107: closure of a fixed part is
    determined, since the part is fixed, and monotone
    (`closedClaim_monotone`), so verifiable for good at the oracle by
    `non_crossing`'s line for a hidden context, the oracle and the growth. -/
theorem Evidence.closedClaim_verifiable {Payload Label Signer : Type} [DecidableEq Label]
    {Context Comm : Type}
    (Γ : Commitment (inclGrowth (Evidence Signer Label)) Comm)
    (wellFormed : Payload → Bool) (labelOf : Payload → Label) (closureOk : Payload → Bool)
    (P : Policy Signer) (m : Node Payload) :
    Verifiable oracle () Γ.C (inclGrowth (Evidence Signer Label)).grow
      (fun σ (_ : Context) => closedClaim wellFormed labelOf closureOk P σ m) :=
  (_root_.Factoring.non_crossing_hidden_oracle_G Γ _).mpr
    ⟨fun _ _ _ => Iff.rfl, fun σ σ' _ h hg =>
      _root_.Evidence.closedClaim_monotone wellFormed labelOf closureOk P σ σ' m h hg⟩

/-- The guard cut at this checkpoint, #108: a vouch's refutation endures by
    Refutation's fact half (`refuted_verifiable`), and a verdict pinned to an
    anchor endures by the watcher's uniform pin (`asOf_joint_monotone`) at
    inclusion growth, whose closure is inclusion, with `non_crossing`'s line
    for a hidden context, the oracle and the growth. -/
theorem Evidence.vouch_refutation_endures {Payload Label Signer : Type} [DecidableEq Label]
    {Context Comm : Type}
    (Γ : Commitment (inclGrowth (Evidence Signer Label)) Comm)
    (wellFormed : Payload → Bool) (labelOf : Payload → Label) (closureOk : Payload → Bool)
    (P : Policy Signer) :
    (∀ (v : Evidence Signer Label) (refutes : Evidence Signer Label → Prop),
      Verifiable oracle () Γ.C (inclGrowth (Evidence Signer Label)).grow
        (fun σ (_ : Context) => v ∈ σ ∧ ∃ e ∈ σ, refutes e)) ∧
    (∀ (σ_t : EvidenceRecord Signer Label) (m : Node Payload) (b : Bucket),
      Verifiable oracle () Γ.C (inclGrowth (Evidence Signer Label)).grow
        (asOfAlong (inclGrowth (Evidence Signer Label)) σ_t
          (fun σ (_ : Context) => classify wellFormed labelOf closureOk P σ m = b))) := by
  have hstar : ∀ {x y : EvidenceRecord Signer Label},
      (inclGrowth (Evidence Signer Label)).star x y → Incl x y := by
    intro x y h
    induction h with
    | refl => exact incl_refl _
    | tail _ hg ih => exact incl_trans ih hg
  refine ⟨fun v refutes => _root_.Factoring.refuted_verifiable (fun _ _ h => h) Γ v refutes,
    fun σ_t m b => (_root_.Factoring.non_crossing_hidden_oracle_G Γ _).mpr
      ⟨fun _ _ _ => Iff.rfl, fun σ σ' ξ ⟨hg, hb⟩ hg' => ?_⟩⟩
  have h := _root_.Factoring.asOf_joint_monotone (inclGrowth (Evidence Signer Label))
    (fun σ (_ : Context) => classify wellFormed labelOf closureOk P σ m = b) (σ, σ_t) (σ', σ_t) ξ
    ⟨.tail (.refl σ_t) hg, hb⟩ ⟨hg', rfl⟩
  exact ⟨hstar h.1, h.2⟩

/-- The id-keyed threshold, retired at this checkpoint (#109): on an
    artifact whose parts are identified it is the node-wise
    `ProvenanceThreshold`, because a vouch in the basis for a part's id is a
    vouch for that part. The node-wise direction holds on every artifact
    (`Base.ck7.Docimastic.ProvenanceFloorByBasis.bridge`). -/
theorem Docimastic.provenanceFloorByBasis_iff {Payload Label Signer : Type} [DecidableEq Label]
    (wellFormed : Payload → Bool) (labelOf : Payload → Label)
    (closureOk : Payload → Bool) (P : Policy Signer) (σ : EvidenceRecord Signer Label)
    {a : Node Payload} (hid : Identified a) :
    Base.ck7.Docimastic.ProvenanceFloorByBasis wellFormed labelOf closureOk P σ a ↔
      ProvenanceThreshold wellFormed labelOf P σ a := by
  refine ⟨fun h m hm hs => ?_,
    Base.ck7.Docimastic.ProvenanceFloorByBasis.bridge wellFormed labelOf closureOk P σ a⟩
  obtain ⟨i, payload, inputs, rfl, s, hv⟩ := h m hm hs
  simp only [basis, List.mem_filter, Bool.and_eq_true_iff, List.any_eq_true] at hv
  obtain ⟨_, _, m', hm', hmatch⟩ := hv
  cases m' with
  | ground j t => simp at hmatch
  | derived j p xs =>
      simp only [Bool.and_eq_true_iff, decide_eq_true_eq, Node.id] at hmatch
      obtain ⟨hj, _, hest⟩ := hmatch
      have heq := hid _ hm' _ hm (by simp [Node.id, hj])
      cases heq
      exact ⟨_, _, _, rfl, hest⟩

end Checks.Strength

end

/-! ## Strength, checkpoint 8

The lifted snapshot scheme's biconditional asks for injectivity only on its
reverse half; the old statement, with injectivity on both, is its
instance. -/

section

open Factoring

namespace Checks.Strength

/-- The lifted snapshot scheme exists exactly when A's claim is
    certifiable, for an injective carrier and commitment: both halves of the
    restated theorem, the forward one not using the injectivity. -/
theorem Effective.Lifting.lift_snapshot_scheme_iff {Entry Context EA CommA : Type}
    [Primcodable Entry] [Primcodable EA]
    [Primcodable CommA] {CommB : Type} [Primcodable CommB]
    (embed : CommA → Entry) (hE : Computable embed)
    (hinjE : ∀ h h', embed h = embed h' → h = h')
    (CA : Record EA → CommA) (hC : Computable CA) (hinjC : ∀ w w', CA w = CA w' → w = w')
    (ψ : Record EA → Prop) (ΓB : _root_.Factoring.Commitment (_root_.Factoring.prefixGrowth Entry) CommB)
    (hCB : Computable ΓB.C) :
    _root_.Factoring.Verifiable _root_.Effective.computable (inferInstance : Primcodable CommB) ΓB.C Eq
        (liftedClaim (Context := Context) embed CA ψ) ↔
      _root_.Factoring.Certifiable _root_.Effective.computable (inferInstance : Primcodable (Record EA))
        (fun wA (_ : Context) => ψ wA) :=
  let h := _root_.Effective.Lifting.lift_snapshot_scheme_iff (Context := Context) embed hE CA hC ψ ΓB hCB
  ⟨h.2 hinjE hinjC, h.1⟩

/-- The guard cut at this checkpoint, #35: the forward half of
    `lift_snapshot_scheme_iff`, which needs no injectivity. -/
theorem Effective.Lifting.lift_snapshot_scheme_of_certifiable {Entry Context EA CommA : Type}
    [Primcodable Entry] [Primcodable EA]
    [Primcodable CommA] {CommB : Type} [Primcodable CommB]
    (embed : CommA → Entry) (hE : Computable embed)
    (CA : Record EA → CommA) (hC : Computable CA)
    (ψ : Record EA → Prop) (ΓB : _root_.Factoring.Commitment (_root_.Factoring.prefixGrowth Entry) CommB)
    (hCB : Computable ΓB.C)
    (h : _root_.Factoring.Certifiable _root_.Effective.computable (inferInstance : Primcodable (Record EA))
      (fun wA (_ : Context) => ψ wA)) :
    _root_.Factoring.Verifiable _root_.Effective.computable (inferInstance : Primcodable CommB) ΓB.C Eq
      (liftedClaim (Context := Context) embed CA ψ) :=
  (_root_.Effective.Lifting.lift_snapshot_scheme_iff (Context := Context) embed hE CA hC ψ ΓB hCB).1 h

/-- The guard cut at this checkpoint, #94: certifiability under a design is
    certifiability given the context, at a closed stratum
    (`Factoring.certifiableUnder_iff_given`), read at the computable stratum
    with equality decided by `Primrec.eq`. -/
theorem Effective.certifiableUnder_iff_given {R X D : Type} [Primcodable R] [Primcodable X]
    [Primcodable D] {o : R → X → D} (ho : Computable (fun p : R × X => o p.1 p.2))
    {φ : R → X → Prop} (hd : _root_.Factoring.DeterminedUnder o φ) :
    _root_.Factoring.CertifiableUnder _root_.Effective.computable (inferInstance : Primcodable R)
        (inferInstance : Primcodable D) o φ ↔
      _root_.Factoring.CertifiableGiven _root_.Effective.computable (inferInstance : Primcodable R)
        (inferInstance : Primcodable X) φ :=
  _root_.Factoring.certifiableUnder_iff_given _root_.Effective.computable_closed ho
    (PrimrecPred.computablePred (Primrec.eq : PrimrecRel (@Eq D))) hd

/-- The guard cut at this checkpoint, #101: presence endures at the
    computable stratum exactly when growth erases nothing. Erasure's law at
    the oracle (`Factoring.presence_endures_iff_erases_nothing`) gives
    monotonicity of every presence claim exactly when growth erases nothing;
    presence is computably certifiable (`present_certifiable`); and the
    characterization at the computable stratum (`Effective.characterization`)
    joins the two. -/
theorem Effective.presence_endures_iff_erases_nothing {Entry Context : Type} [Primcodable Entry]
    [Nonempty Context] (G : _root_.Factoring.Growth (Record Entry))
    {Comm : Type} [Primcodable Comm] (Γ : _root_.Factoring.Commitment G Comm) [Primcodable Γ.VCProof]
    (hC : Computable Γ.C)
    (hVC : ComputablePred (fun p : Comm × Comm × Γ.VCProof => Γ.VC p.1 p.2.1 p.2.2)) :
    _root_.Factoring.ErasesNothing G ↔
      ∀ e, _root_.Factoring.Verifiable _root_.Effective.computable (inferInstance : Primcodable Comm)
        Γ.C G.grow (present Context e) := by
  have hlaw := _root_.Factoring.presence_endures_iff_erases_nothing (Context := Context) G Γ
  constructor
  · intro h e
    have hmono := ((_root_.Factoring.non_crossing_hidden_oracle_G Γ _).mp (hlaw.mp h e)).2
    exact (_root_.Effective.characterization Γ hC hVC _).mpr
      ⟨_root_.Effective.present_certifiable Context e, hmono⟩
  · intro h
    exact hlaw.mpr fun e => (_root_.Factoring.non_crossing_hidden_oracle_G Γ _).mpr
      ⟨fun _ _ _ => Iff.rfl, ((_root_.Effective.characterization Γ hC hVC _).mp (h e)).2⟩

end Checks.Strength

end

/-! ## Strength, checkpoint 9a

The sweep deletes the guard-cut declarations nothing uses. The two the
paper cites keep their statements here, proved from the successors their
markers now name. -/

section

open Factoring Log

namespace Checks.Strength

/-- The sweep deletes #62, cited by the paper: the boundary theorem as a fold is
    the boundary theorem with the characterization of the positional
    homomorphisms as finalized folds. -/
theorem ck9a.Log.PositionalBoundary.representation_fold {Entry Comm Val : Type}
    {M : Nat → Nat → Type} (Γm : _root_.Log.Positional.PositionalMonoid M)
    (Γ : _root_.Factoring.Commitment (prefixGrowth Entry) Comm)
    (Op : Comm → (blk : _root_.Log.Window.Block) → M blk.1 (blk.1 + blk.2) → Prop)
    (finalize : ∀ {a b : Nat}, M a b → Val)
    (q : (a b : Nat) → (w : Record Entry) → a ≤ b → b ≤ w.length → Val)
    (hloc : _root_.Log.PositionalBoundary.QueryLocal q)
    (hsound : _root_.Log.PositionalBoundary.Sound Γm Γ Op finalize q)
    (hcomp : _root_.Log.PositionalBoundary.Complete Γm Γ Op finalize q)
    (hfaithful : _root_.Log.PositionalBoundary.NonOverRevealing Γm Γ Op finalize) :
    ∃ μ : _root_.Log.Positional.PositionalMeasure M Entry, ∀ (w : Record Entry) (a b : Nat)
      (hab : a ≤ b) (hb : b ≤ w.length),
        q a b w hab hb = finalize (_root_.Log.Positional.positionalFold Γm μ w a b hab hb) := by
  obtain ⟨hh, hhh, hq⟩ :=
    _root_.Log.PositionalBoundary.representation Γm Γ Op finalize q hloc hsound hcomp hfaithful
  obtain ⟨μ, hμ⟩ := (_root_.Log.Positional.isLocalHom_iff_fold Γm hh).mp hhh
  exact ⟨μ, fun w a b hab hb => by rw [hq, ← hμ w a b hab hb]⟩

/-- The sweep deletes #79, cited by the paper: a checked fixed term's denotation
    is determined and monotone by the positive half at its profile, the top
    one, and so verifiable for good at the oracle by `non_crossing`'s line
    for a hidden context, the oracle and the growth. -/
theorem ck9a.Log.PositionalGrammar.checkedFixed_sound {Entry Context : Type} {M : Nat → Nat → Type}
    (Γm : _root_.Log.Positional.PositionalMonoid M) {V : Type} {Comm : Type}
    (Γ : _root_.Factoring.Commitment (prefixGrowth Entry) Comm)
    (μ : _root_.Log.Positional.PositionalMeasure M Entry) (finalize : ∀ {a b : Nat}, M a b → V)
    (a b : Nat) (v : V) :
    _root_.Factoring.Determined (_root_.Log.PositionalGrammar.denote Context
        (_root_.Log.PositionalGrammar.PositionalTerm.checkedFixed (Γm := Γm) μ finalize a b v)) ∧
      _root_.Factoring.Monotone (prefixGrowth Entry) (_root_.Log.PositionalGrammar.denote Context
        (_root_.Log.PositionalGrammar.PositionalTerm.checkedFixed (Γm := Γm) μ finalize a b v)) ∧
      _root_.Factoring.Verifiable oracle () Γ.C (prefixGrowth Entry).grow
        (_root_.Log.PositionalGrammar.denote Context
          (_root_.Log.PositionalGrammar.PositionalTerm.checkedFixed (Γm := Γm) μ finalize a b v)) := by
  obtain ⟨hd, hm⟩ := _root_.Effective.PositionalHonest.term_positive_sound
    (_root_.Log.PositionalGrammar.PositionalTerm.checkedFixed (Context := Context) (Γm := Γm)
      μ finalize a b v)
  exact ⟨hd rfl, hm rfl, (_root_.Factoring.non_crossing_hidden_oracle_G Γ _).mpr ⟨hd rfl, hm rfl⟩⟩

end Checks.Strength

end
