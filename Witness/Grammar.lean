import Instance.QueryProof
import Instance.Window

/-!
# Witness.Grammar — the query term language, its denotation, and honesty

Mechanizes the paper's claim grammar and its six-cell structure as a Lean
term language, over this shape: **one core
judgment**, `⊢⁺`/`⊨` as sugar rather than separate constructors, and the
closure/basis calculus (`∴ c ∵ ⟨Σ|B⟩`) left entirely out of scope — a second
calculus over different objects (dependency closures paired with evidence),
never unified with this one.

## What `Term` is, precisely

The grammar's `c ::= Q = v | c ∧ c | c ∨ c | c | k` and its three judgments
`R ⊨ c`, `R ⊢ c ◁ π`, `R ⊢⁺ c ◁ π` are **not** re-mechanized here. The judgments
already exist — `EonEalm.Determined`/`Scheme`/`SnapshotSound`/`EnduringSound` (
`Core.Schemes`) are exactly `⊨`/`⊢`/`⊢⁺` under other names, `⊢⁺` being
`EnduringSound` where `⊢` is `SnapshotSound`. What did not exist is the atomic
query `Q = ⟨μ ; M ; f⟩ˢ ρ` as syntax with a denotation — `Term` below is that,
and only that: the fold triple (measure, monoid, finalizer) plus a range, tagged
by the three modes the cell table's six rows are built from. The connectives
`∧`, `∨` and `¬` are not constructors of `Term`: they are `Prop`'s own,
applied pointwise to claims (`Witness.Composition`'s `Claim.and`, `Claim.or`,
`Claim.not`). A compound's cell is computed from its parts' cells by one rule,
the meet of the three guarantee bits for `∧` and `∨` and determination alone
for `¬`. `Witness.Connectives` proves the rule never over-claims
at every stratum closed under the connective (`∧` under `Stratum.Closed`,
`∨` under the added `CertifiableOr`; `¬` needs nothing) and that no rule from the parts' cells is exact;
`Effective.Connectives` proves it optimal at the computable stratum and
extends the tags' honesty to every compound (`Tagged.no_overclaim`). The form
`| k` and the closure judgment are not mechanized here; closure is the
out-of-scope second calculus.

## Six constructors, not eight, and why that is not a well-formedness side condition

A world-read measure and a declared checker never coexist: `EonEalm.
determination_gate` forbids a snapshot-sound scheme for *any* claim that is not
record-determined, checker or no, so "checked" is not a coordinate a world-read
term could honestly carry. Rather than declare all eight `(read, checker,
window)` combinations and add a well-formedness predicate ruling two out, `Term`
below simply has no constructor for them — the excluded pair is not
constructible, not merely disallowed. The reason is minimality: a redundant constructor would force `Term.cell` to be
a surjection quotiented down to six classes rather than a total function onto a
six-constructor type, and every metatheorem below would carry two dead cases.

## Base case reused, not re-derived

`Instance.QueryProof.foldAll` and the proof technique behind `queryClaim`'s
three theorems (`_determined`, `_monotone`, `_hnp`) plus
`queryClaim_enduring_exists` are the base case, already proved and reused
here. `Instance.QueryProof.queryClaim` stays a **prefix** instance
(`Σ_μ [0, b)`); its own bounded scheme, `Instance.Window.prefixScheme`, is
`Instance.Window.windowScheme` specialized to `a = 0` — a different module's
concern, not this file's. So the fixed-window rows below fold over `[a, b)`
via a small range-fold family (`rangeFold`/`rangeClaim`) local to this file,
built the same way `queryClaim` is — `foldAll` plus `endurance_construction`/
`hasChecker_trivial` — keeping "the grammar's window" and "the one concrete
verification scheme `Witness.Cells` exhibits for it" from blurring together.
The moving-window cases still reuse `foldAll` directly (no truncation,
matching `movingAbsenceClaim`'s own shape); the world-read cases reuse
`rangeFold`/`foldAll` at the measure
`fun e => μ e ξ`, holding `ξ` fixed for one fold. No new `induction`: every
proof below is the same shape `queryClaim_monotone` already used, one extra
rewrite for the added lower bound.

## The window is `[a, b)`, matching the calculus's range

The calculus's range is general,
`ρ ::= [a,b) | [a,now)` — a lower bound `a` as well as an upper one. The
three fixed-window constructors
carry both:
`rangeFold Γm μ w a b := foldAll Γm μ ((w.take b).drop a)` — take the record's
first `b` entries, then drop the first `a` of those, leaving exactly `[a,b)`.
Framing it this way (rather than `(w.drop a).take (b - a)`) is what keeps the
monotonicity proof a one-line extension of `queryClaim_monotone`'s own:
`(w ++ u).take b = w.take b` (for `b ≤ w.length`) is the whole argument
already, and `List.drop a` applied to an equal pair of lists needs nothing
further — extending the record past `b` cannot touch entries below `b`,
identically for any `a`, so the argument that made `[0, b)` monotone makes
`[a, b)` monotone for the same reason.

The three moving-window constructors (`checkedMoving`/`uncheckedMoving`/
`worldMoving`) carry the same lower bound `a`, over `[a, now)`: `denote` folds
`w.drop a` (or, for `worldMoving`, the context-fixed measure over `w.drop a`)
rather than the whole record, matching the calculus's `[a, now)`. Every theorem about these three rows carries `a`
through unchanged in its logical content — a separating witness still
separates, a determinacy argument still ignores `ξ`, monotonicity still fails
at the same append — the fold's domain is just `w.drop a` instead of `w`.

## Mathlib-free: `Witness`, unchanged

This file lives in the existing `Witness` `lean_lib` (already Mathlib-free, and
already in `lakefile.toml`'s `defaultTargets`) rather than a new one, and
`import Instance.QueryProof` only reaches `Core` transitively
(`Instance/QueryProof.lean` imports `Core` alone), so `Witness`'s
Mathlib-freedom is preserved, not merely unbroken by accident. `import
Instance.Window` (added for the bridging lemma and `checkedFixed_bounded_
scheme` below, per that module's own import-order constraint — it cannot
import `Witness.Grammar` without inverting the layering, so the reverse
import lands here instead) reaches no further: `Instance/Window.lean` itself
imports only `Instance.QueryProof`, the same `Core`-alone leaf this file
already depended on.
-/

namespace Witness
namespace Grammar

open EonEalm
open Instance.QueryProof

variable {Entry Context : Type}

/-- A query term: the fold triple `⟨μ ; M ; f⟩` at a range, tagged by exactly the
    six combinations the cell table's determination gate leaves realizable — see
    the module doc for why there is no seventh or eighth constructor.

    - `checkedFixed`/`uncheckedFixed` — record measure, fixed window `[a, b)`;
      differ only in the declared checker tag (Row 1 / Row 4).
    - `checkedMoving`/`uncheckedMoving` — record measure, moving window
      `[a, now)`, matching the calculus's own general range (Row 3 / Row 6).
    - `worldFixed`/`worldMoving` — world measure (`Entry → Context → M`,
      curried in place of an uncurried `Entry × Context → M`), fixed window `[a, b)` /
      moving window `[a, now)` (Row 2 / Row 5); no checked/unchecked split,
      since the checker coordinate is not free here at all. -/
inductive Term {M : Type} (Γm : FoldMonoid M) {V : Type} : Type where
  /-- Row 1 — the verifiable cell. -/
  | checkedFixed (μ : Entry → M) (finalize : M → V) (a b : Nat) (v : V) : Term Γm
  /-- Row 3 — "trust the currency-holder." -/
  | checkedMoving (μ : Entry → M) (finalize : M → V) (a : Nat) (v : V) : Term Γm
  /-- Row 4 — "trust the voucher." -/
  | uncheckedFixed (μ : Entry → M) (finalize : M → V) (a b : Nat) (v : V) : Term Γm
  /-- Row 6 — the voucher, restated on staleness. -/
  | uncheckedMoving (μ : Entry → M) (finalize : M → V) (a : Nat) (v : V) : Term Γm
  /-- Row 2 — "trust the witness-of-history," fixed window. -/
  | worldFixed (μ : Entry → Context → M) (finalize : M → V) (a b : Nat) (v : V) : Term Γm
  /-- Row 5 — witness-of-history, moving window. -/
  | worldMoving (μ : Entry → Context → M) (finalize : M → V) (a : Nat) (v : V) : Term Γm

/-! ## The range fold `[a, b)`, local to this file

`Instance.QueryProof.queryClaim` stays a prefix (`[0, b)`) instance by design
(see the module doc) — the range-fold family below is `Term`'s own, built the
same way `queryClaim` is (`foldAll` plus `endurance_construction`/
`hasChecker_trivial`), never by editing `Instance.QueryProof`. -/

/-- `[a, b)` of `w`, via `μ`: take the first `b` entries, then drop the first
    `a` of those. Framed this way (rather than `(w.drop a).take (b - a)`) so
    that `rangeClaim_monotone` extends `queryClaim_monotone`'s own proof by one
    rewrite — see the module doc. -/
def rangeFold {M : Type} (Γm : FoldMonoid M) (μ : Entry → M) (w : Record Entry) (a b : Nat) :
    M :=
  foldAll Γm μ ((w.take b).drop a)

variable {M : Type} (Γm : FoldMonoid M) {V : Type}

/-- The range-query claim: the fold over `w[a, b)`, finalized, equals `v` — and
    `b` is actually available (`b ≤ w.length`). Ignores `ξ` (`Determined`) by
    construction, exactly as `queryClaim` does. -/
def rangeClaim (Context : Type) (μ : Entry → M) (finalize : M → V) (a b : Nat) (v : V) :
    Claim Entry Context :=
  fun w _ => b ≤ w.length ∧ finalize (rangeFold Γm μ w a b) = v

theorem rangeClaim_determined (Context : Type) (μ : Entry → M) (finalize : M → V) (a b : Nat)
    (v : V) : Determined (rangeClaim Γm Context μ finalize a b v) :=
  fun _ _ _ => Iff.rfl

/-- `w ⊑ w'` leaves `w'[a, b) = w[a, b)` for `b ≤ w.length`: extending the
    record cannot touch entries below `b`, for any `a` — the one-rewrite
    extension of `queryClaim_monotone` the module doc promises. -/
theorem rangeClaim_monotone (Context : Type) (μ : Entry → M) (finalize : M → V) (a b : Nat)
    (v : V) : Monotone (rangeClaim Γm Context μ finalize a b v) := by
  intro w w' ξ hφ hext
  obtain ⟨u, hu⟩ := hext
  subst hu
  obtain ⟨hble, heq⟩ := hφ
  refine ⟨by rw [List.length_append]; omega, ?_⟩
  have htake : (w ++ u).take b = w.take b := List.take_append_of_le_length hble
  have hrange : rangeFold Γm μ (w ++ u) a b = rangeFold Γm μ w a b := by
    show foldAll Γm μ (((w ++ u).take b).drop a) = foldAll Γm μ ((w.take b).drop a)
    rw [htake]
  rw [hrange]
  exact heq

/-- `C`, at the oracle stratum: trivially satisfiable, exactly as
    `queryClaim_hnp` is. -/
theorem rangeClaim_hnp (Context : Type) [Nonempty Context] (μ : Entry → M) (finalize : M → V)
    (a b : Nat) (v : V) :
    HasChecker (determinedProj (rangeClaim Γm Context μ finalize a b v)
      (rangeClaim_determined Γm Context μ finalize a b v)) :=
  hasChecker_trivial _

/-- The scheme, obtained the same way `queryClaim_enduring_exists` is —
    `endurance_construction` applied to `rangeClaim`'s `Determined`/`Monotone`/
    `HasChecker` facts, no new induction. -/
theorem rangeClaim_enduring_exists (Context : Type) [Nonempty Context] {Comm : Type}
    (μ : Entry → M) (finalize : M → V) (Γ : Commitment Entry Comm) (a b : Nat) (v : V) :
    ∃ S : Scheme Γ (rangeClaim Γm Context μ finalize a b v), EnduringSound S :=
  endurance_construction Γ (rangeClaim Γm Context μ finalize a b v)
    (rangeClaim_determined Γm Context μ finalize a b v) (rangeClaim_monotone Γm Context μ finalize a b v)
    (rangeClaim_hnp Γm Context μ finalize a b v)

/-! ## The denotation `⟦·⟧` -/

/-- `⟦·⟧` — a term's denotation, folding over the record (and, for a world-read
    term, over the record at a fixed ambient context). `checkedFixed`/
    `uncheckedFixed` unfold to `rangeClaim` verbatim, on purpose: it is what
    lets `checkedFixed_sound` below reuse `rangeClaim_enduring_exists` with no
    rewriting. -/
def denote {M V : Type} {Γm : FoldMonoid M} (Context : Type) : @Term Entry Context M Γm V → Claim Entry Context
  | .checkedFixed μ finalize a b v => rangeClaim Γm Context μ finalize a b v
  | .uncheckedFixed μ finalize a b v => rangeClaim Γm Context μ finalize a b v
  | .checkedMoving μ finalize a v => fun w _ => finalize (foldAll Γm μ (w.drop a)) = v
  | .uncheckedMoving μ finalize a v => fun w _ => finalize (foldAll Γm μ (w.drop a)) = v
  | .worldFixed μ finalize a b v =>
      fun w ξ => b ≤ w.length ∧ finalize (rangeFold Γm (fun e => μ e ξ) w a b) = v
  | .worldMoving μ finalize a v =>
      fun w ξ => finalize (foldAll Γm (fun e => μ e ξ) (w.drop a)) = v

/-! ## SOUNDNESS — Row 1's declared modes are honest -/

/-- **SOUNDNESS.** A term tagged `checkedFixed` (Row 1) denotes a
    claim that is `Determined` and `Monotone`, and — `HasChecker` being
    trivially satisfiable at the oracle stratum this Mathlib-free package works
    at (`hasChecker_trivial`, consumed inside `rangeClaim_enduring_exists`) —
    admits an enduring-sound scheme over *any* commitment. `denote` unfolds a
    `checkedFixed` term to `rangeClaim` by definition (see `denote` above), so
    this is `rangeClaim_{determined,monotone,enduring_exists}` applied at the
    term's own fields — no new induction, exactly "the general statement over
    the term structure" the already-proved base case licenses. -/
theorem checkedFixed_sound [Nonempty Context] {M V Comm : Type} (Γm : FoldMonoid M)
    (Γ : Commitment Entry Comm)
    (μ : Entry → M) (finalize : M → V) (a b : Nat) (v : V) :
    Determined (denote Context (Term.checkedFixed (Γm := Γm) μ finalize a b v)) ∧
      Monotone (denote Context (Term.checkedFixed (Γm := Γm) μ finalize a b v)) ∧
      ∃ S : Scheme Γ (denote Context (Term.checkedFixed (Γm := Γm) μ finalize a b v)), EnduringSound S :=
  ⟨rangeClaim_determined Γm Context μ finalize a b v, rangeClaim_monotone Γm Context μ finalize a b v,
    rangeClaim_enduring_exists Γm Context μ finalize Γ a b v⟩

/-- **Caveat, not a contradiction of the settled shape.** At this Mathlib-free,
    oracle-stratum package, `uncheckedFixed` (Row 4) reaches the *identical*
    conclusion, by the identical proof: `rangeClaim_determined`/`_monotone`
    never inspect a "checked" intent at all, and `rangeClaim_enduring_exists`
    needs only `HasChecker`, trivially available for every predicate here
    (`EonEalm.hasChecker_trivial`). This mechanizes, rather than contradicts,
    the point that the grammar cannot detect a lie about computability but
    makes the lie checkable, and it is exactly why
    `checkedFixed_sound` is stated about the `checkedFixed` tag specifically and
    never claimed as "Row 1 is the only tag reaching this conclusion." The
    checker tag is load-bearing at the computable stratum (`Effective/`,
    outside this Mathlib-free package by construction):
    `Effective.HonestGrammar.CTerm` refines `Term` by a proof field that a
    "checked" tag (Rows 1 and 3 alone) must discharge — a genuine
    computable-membership proof of the term's own denotation — and requires
    nothing of an "unchecked" tag, since asking for more trust than a claim
    needs is conservative, never dishonest. The resulting theorem,
    `Effective.HonestGrammar.CTerm_no_overclaim`, is exactly the honest
    reading of this caveat: no tag ever claims MORE verifiability than its
    denotation has, on any of the three axes, though it may honestly claim
    less. `Effective.HonestGrammar.row1_cannot_overclaim`/
    `row3_cannot_overclaim` exhibit the failure this rules out: a claim
    genuinely lacking a computable checker (the same one
    `Effective.HonestGrammar.row4_not_certifiable`/`row6_not_certifiable`
    exhibit) cannot be honestly tagged "checked" at all. -/
theorem uncheckedFixed_also_sound [Nonempty Context] {M V Comm : Type} (Γm : FoldMonoid M)
    (Γ : Commitment Entry Comm)
    (μ : Entry → M) (finalize : M → V) (a b : Nat) (v : V) :
    Determined (denote Context (Term.uncheckedFixed (Γm := Γm) μ finalize a b v)) ∧
      Monotone (denote Context (Term.uncheckedFixed (Γm := Γm) μ finalize a b v)) ∧
      ∃ S : Scheme Γ (denote Context (Term.uncheckedFixed (Γm := Γm) μ finalize a b v)), EnduringSound S :=
  ⟨rangeClaim_determined Γm Context μ finalize a b v, rangeClaim_monotone Γm Context μ finalize a b v,
    rangeClaim_enduring_exists Γm Context μ finalize Γ a b v⟩

/-! ## SOUNDNESS — the remaining rows, honestly

Rows 1 and 4 are `Determined ∧ Monotone` unconditionally, for every instantiation of
their fields — `queryClaim`'s own theorems never inspect `μ`/`finalize` beyond their
types. The other four rows are not like this: each is built from an *arbitrary*
`μ`/`finalize`/`v`, and a degenerate instantiation (constant `μ`, constant
`finalize`) makes a row's defining property come out the *wrong* way — e.g. a
`checkedMoving` term with `μ` and `finalize` both constant at `Γm.e`/`v₀` denotes a
claim that is `Monotone` (trivially, always true), the opposite of Row 3's tag.
`Term.cell_surjective`'s own witnessing terms are exactly this degenerate case, by
construction.

So "the tag is honest" cannot be an unconditional fact about term *structure alone*
for these four rows — only about term structure *plus* a witness that the
instantiation is not degenerate: a **separating entry** (one whose presence in the
fold changes the finalized answer, for the two moving rows) or a **separating
context pair** (two contexts whose measures disagree at some record, for the two
world-measure rows). This generalizes the `Core.Axes.exists_undetermined_claim` /
`Witness.Cells` rows-2-and-5 idiom from a fixed concrete claim to an arbitrary
term's abstract fields — the witness must be supplied because `Entry` and
`Context` are bare parameters (`Core.Model` grants no inhabitant of either, and
`[Nonempty Context]` alone is not enough to separate two values).

**This is the honest gap**: `Term` as built admits
tag-dishonest instantiations — nothing in the type forces a `checkedMoving` term's
fold to actually depend on the window, or a `worldFixed` term's measure to actually
depend on the context. The theorems below are the strongest *true* statement the
abstractness of `μ`/`finalize` allows: honest, hypothesis-carrying tag soundness,
not a weaker restatement chosen for convenience. -/

/-! ### Row 3 / Row 6 — `Determined` unconditionally (the moving-window claim never
inspects `ξ`, exactly as the fixed-window rows don't). -/

theorem checkedMoving_determined {M V : Type} (Γm : FoldMonoid M)
    (μ : Entry → M) (finalize : M → V) (a : Nat) (v : V) :
    Determined (denote Context (Term.checkedMoving (Γm := Γm) μ finalize a v)) :=
  fun _ _ _ => Iff.rfl

theorem uncheckedMoving_determined {M V : Type} (Γm : FoldMonoid M)
    (μ : Entry → M) (finalize : M → V) (a : Nat) (v : V) :
    Determined (denote Context (Term.uncheckedMoving (Γm := Γm) μ finalize a v)) :=
  fun _ _ _ => Iff.rfl

/-- **Row 3, the ¬M half, honestly.** A `checkedMoving` term fails `Monotone` given a
    *separating entry*: a record `w` at which the term's claim holds, extended by one
    entry `e` at which it fails — the `Instance.QueryProof.isTip_not_monotone` /
    `movingAbsence_not_monotone` idiom, transported from those concrete claims to the
    abstract fold. Both sides carry the term's own lower bound `a`, matching what
    `denote` actually unfolds to (`w.drop a`, not `w`). -/
theorem checkedMoving_not_monotone_of_separating {M V : Type} (Γm : FoldMonoid M)
    (μ : Entry → M) (finalize : M → V) (a : Nat) (v : V) (w : Record Entry) (e : Entry)
    (ξ : Context) (heq : finalize (foldAll Γm μ (w.drop a)) = v)
    (hne : finalize (foldAll Γm μ ((w ++ [e]).drop a)) ≠ v) :
    ¬ Monotone (denote Context (Term.checkedMoving (Γm := Γm) μ finalize a v)) := by
  intro hmono
  have h0 : denote Context (Term.checkedMoving (Γm := Γm) μ finalize a v) w ξ := heq
  exact hne (hmono w (w ++ [e]) ξ h0 ⟨[e], rfl⟩)

/-- Row 6's ¬M half, the identical proof (`denote` unfolds `uncheckedMoving` to the
    same shape as `checkedMoving`, differing only in the tag). -/
theorem uncheckedMoving_not_monotone_of_separating {M V : Type} (Γm : FoldMonoid M)
    (μ : Entry → M) (finalize : M → V) (a : Nat) (v : V) (w : Record Entry) (e : Entry)
    (ξ : Context) (heq : finalize (foldAll Γm μ (w.drop a)) = v)
    (hne : finalize (foldAll Γm μ ((w ++ [e]).drop a)) ≠ v) :
    ¬ Monotone (denote Context (Term.uncheckedMoving (Γm := Γm) μ finalize a v)) := by
  intro hmono
  have h0 : denote Context (Term.uncheckedMoving (Γm := Γm) μ finalize a v) w ξ := heq
  exact hne (hmono w (w ++ [e]) ξ h0 ⟨[e], rfl⟩)

/-! ### Row 2 / Row 5 — world-measure terms

Row 2's window is fixed, so it is `Monotone` unconditionally — `rangeClaim_monotone`'s
own proof, transported to the ξ-fixed measure `fun e => μ e ξ` (no new induction) —
and fails `Determined` only given a separating context pair. Row 5's window moves, so
it fails *both* axes, each given its own separating witness. -/

theorem worldFixed_monotone {M V : Type} (Γm : FoldMonoid M)
    (μ : Entry → Context → M) (finalize : M → V) (a b : Nat) (v : V) :
    Monotone (denote Context (Term.worldFixed (Γm := Γm) μ finalize a b v)) := by
  intro w w' ξ hφ hext
  exact rangeClaim_monotone Γm Context (fun e => μ e ξ) finalize a b v w w' ξ hφ hext

/-- **Row 2, the ¬D half, honestly.** A `worldFixed` term fails `Determined` given a
    *separating context pair* at some record `w`: two contexts whose ξ-fixed measures
    disagree on whether the claim holds at `w`. A `μ` that ignores `ξ` entirely makes
    `worldFixed` `Determined`, contradicting Row 2's own tag — exactly the gap the
    section doc names, so this hypothesis cannot be dropped. -/
theorem worldFixed_not_determined_of_separating {M V : Type} (Γm : FoldMonoid M)
    (μ : Entry → Context → M) (finalize : M → V) (a b : Nat) (v : V)
    (w : Record Entry) (ξ₁ ξ₂ : Context)
    (hsep : ¬ (b ≤ w.length ∧ finalize (rangeFold Γm (fun e => μ e ξ₁) w a b) = v ↔
               b ≤ w.length ∧ finalize (rangeFold Γm (fun e => μ e ξ₂) w a b) = v)) :
    ¬ Determined (denote Context (Term.worldFixed (Γm := Γm) μ finalize a b v)) :=
  fun hdet => hsep (hdet w ξ₁ ξ₂)

/-- Row 5 fails `Determined` by the identical argument, at the moving-window
    denotation (no `b ≤ w.length` conjunct to carry). Both folds carry the
    term's own lower bound `a`. -/
theorem worldMoving_not_determined_of_separating {M V : Type} (Γm : FoldMonoid M)
    (μ : Entry → Context → M) (finalize : M → V) (a : Nat) (v : V)
    (w : Record Entry) (ξ₁ ξ₂ : Context)
    (hsep : ¬ (finalize (foldAll Γm (fun e => μ e ξ₁) (w.drop a)) = v ↔
               finalize (foldAll Γm (fun e => μ e ξ₂) (w.drop a)) = v)) :
    ¬ Determined (denote Context (Term.worldMoving (Γm := Γm) μ finalize a v)) :=
  fun hdet => hsep (hdet w ξ₁ ξ₂)

/-- **Row 5, the ¬M half, honestly.** Row 5's window is moving, so — unlike Row 2 —
    it also fails `Monotone`, given a separating entry at a *fixed* context: the same
    shape as `checkedMoving_not_monotone_of_separating`, transported to the ξ-fixed
    measure. -/
theorem worldMoving_not_monotone_of_separating {M V : Type} (Γm : FoldMonoid M)
    (μ : Entry → Context → M) (finalize : M → V) (a : Nat) (v : V)
    (w : Record Entry) (e : Entry) (ξ : Context)
    (heq : finalize (foldAll Γm (fun e' => μ e' ξ) (w.drop a)) = v)
    (hne : finalize (foldAll Γm (fun e' => μ e' ξ) ((w ++ [e]).drop a)) ≠ v) :
    ¬ Monotone (denote Context (Term.worldMoving (Γm := Γm) μ finalize a v)) := by
  intro hmono
  have h0 : denote Context (Term.worldMoving (Γm := Γm) μ finalize a v) w ξ := heq
  exact hne (hmono w (w ++ [e]) ξ h0 ⟨[e], rfl⟩)

/-! ## The mode-vector ↔ inhabited-cell bijection -/

/-- The six inhabited cells, named to match `Witness.Cells`' six rows in the same
    order. Not eight: see the module doc and `Term`'s own doc comment for why a
    world-read/checked combination has no representative to map from. -/
inductive Cell where
  | row1 | row2 | row3 | row4 | row5 | row6
  deriving DecidableEq, Repr

/-- **The term-to-cell half.** The mode a term carries, read off
    its constructor — total by construction, and definitional: every case
    is a one-line tag, no proof obligation. -/
def Term.cell {M V : Type} {Γm : FoldMonoid M} : @Term Entry Context M Γm V → Cell
  | .checkedFixed .. => .row1
  | .worldFixed .. => .row2
  | .checkedMoving .. => .row3
  | .uncheckedFixed .. => .row4
  | .worldMoving .. => .row5
  | .uncheckedMoving .. => .row6

/-- **Generativity.** Every one of the six inhabited cells is realized by some
    term — terms surject onto mode vectors — made concrete by the trivial
    witnessing terms (`μ` constant at the monoid's own unit, `finalize` constant
    at a supplied `v₀`). Together with
    `Term.cell`'s totality and `Cell`'s six named constructors matching
    `Witness.Cells`' six rows one-for-one, this is the bijection: `Cell` (six
    inhabitants) is exactly the image of `Term.cell`, and no eighth or seventh
    class exists on either side to quotient away. -/
theorem Term.cell_surjective {M V : Type} (Γm : FoldMonoid M) (v₀ : V) :
    ∀ c : Cell, ∃ t : @Term Entry Context M Γm V, t.cell = c
  | .row1 => ⟨.checkedFixed (fun _ => Γm.e) (fun _ => v₀) 0 0 v₀, rfl⟩
  | .row2 => ⟨.worldFixed (fun _ _ => Γm.e) (fun _ => v₀) 0 0 v₀, rfl⟩
  | .row3 => ⟨.checkedMoving (fun _ => Γm.e) (fun _ => v₀) 0 v₀, rfl⟩
  | .row4 => ⟨.uncheckedFixed (fun _ => Γm.e) (fun _ => v₀) 0 0 v₀, rfl⟩
  | .row5 => ⟨.worldMoving (fun _ _ => Γm.e) (fun _ => v₀) 0 v₀, rfl⟩
  | .row6 => ⟨.uncheckedMoving (fun _ => Γm.e) (fun _ => v₀) 0 v₀, rfl⟩

/-! ## The bijection's other direction — a term's tag agrees with its denotation

`cell_surjective` is one half: every cell has a realizing term. The half adequacy
needs is the other direction — that a term's own tag is not a free-floating label,
but agrees with what its denotation actually is. The SOUNDNESS section above proved
this row by row; this section assembles it into one statement over the term
structure, in its honest form.

The honest form has two halves, and they are not symmetric — this asymmetry is
itself the content, not an artifact of how the statement is packaged:

* the **positive** half — the properties a tag *guarantees* — holds unconditionally,
  for every instantiation of a term's fields, and is exactly what
  `Cell.positiveSignature`/`term_cell_positive_sound` below state as one theorem,
  proved by cases on `Term`;
* the **negative** half — the properties a tag's row entry in `Witness.Cells`
  additionally *denies* (Row 2's ¬D, Row 3/6's ¬M, Row 5's ¬D∧¬M) — is exactly the
  four `*_of_separating` theorems in the SOUNDNESS section, each conditioned on an
  explicit witness. They are not folded into one uniform theorem here: the witness
  each needs is shaped differently per row (a context pair for Rows 2/5, an entry
  for Rows 3/5/6), so a single statement covering all four would have to existentially
  quantify over that shape per case, which is exactly six separate statements wearing
  one signature — no more assembled than stating them separately. Presenting them
  as the four lemmas they already are, beside the one assembled positive theorem, is
  the honest packaging, not a shortfall against "one theorem." -/

/-- The unconditional positive half of each row's D/M signature, read off `Witness.
    Cells`' table: what a term's tag guarantees about its denotation for **every**
    instantiation, with no separating witness required. Row 5 guarantees nothing
    unconditionally (both of its axes need a witness — see the SOUNDNESS section),
    hence `True`. -/
def Cell.positiveSignature : Cell → Claim Entry Context → Prop
  | .row1 => fun φ => Determined φ ∧ Monotone φ
  | .row2 => fun φ => Monotone φ
  | .row3 => fun φ => Determined φ
  | .row4 => fun φ => Determined φ ∧ Monotone φ
  | .row5 => fun _ => True
  | .row6 => fun φ => Determined φ

/-- **The positive half, assembled.** Every term's denotation
    satisfies the positive signature its own tag names — proved by cases on `t`,
    each case discharged by a SOUNDNESS-section lemma (or, for Rows 1/4, directly by
    `rangeClaim`'s own theorems, as `checkedFixed_sound`/`uncheckedFixed_also_sound`
    already establish). No new proof content: the SOUNDNESS section, assembled. -/
theorem term_cell_positive_sound {M V : Type} {Γm : FoldMonoid M} (t : @Term Entry Context M Γm V) :
    Cell.positiveSignature t.cell (denote Context t) := by
  cases t with
  | checkedFixed μ finalize a b v =>
      exact ⟨rangeClaim_determined Γm Context μ finalize a b v,
        rangeClaim_monotone Γm Context μ finalize a b v⟩
  | uncheckedFixed μ finalize a b v =>
      exact ⟨rangeClaim_determined Γm Context μ finalize a b v,
        rangeClaim_monotone Γm Context μ finalize a b v⟩
  | checkedMoving μ finalize a v => exact checkedMoving_determined Γm μ finalize a v
  | uncheckedMoving μ finalize a v => exact uncheckedMoving_determined Γm μ finalize a v
  | worldFixed μ finalize a b v => exact worldFixed_monotone Γm μ finalize a b v
  | worldMoving _ _ _ _ => trivial

/-! ## GENERATIVE, FORWARD — every term denotes a fold over the record

Two readings of "denotes a fold over the record" are possible, and they are **not**
equivalent for a world-measure term — this divergence is recorded rather than
papered over:

* **weak / context-indexed**: at each *fixed* ambient context `ξ`, `w ↦ ⟦t⟧ w ξ` is a
  fold-derived predicate over `w` alone. This holds **uniformly for all six rows**,
  with no hypothesis — `denote_isFold` below.
* **strong / context-independent**: a *single* fold representation (one `μ'`, chosen
  before `ξ` is) works for every context at once. This holds for the four
  record-measure rows (`denote` never inspects `ξ` there in the first place, so the
  weak witness already is the strong one), but **fails for the two world-measure
  rows** whenever a separating context pair exists — `worldFixed_no_uniform_fold`
  and `worldMoving_no_uniform_fold` below prove the failure outright, from the same
  ¬D witness the SOUNDNESS section already needed, rather than merely asserting it.

So "generative, forward" holds without qualification only in the weak reading;
in the strong reading it holds exactly for the record-measure rows and fails
(demonstrably, not just plausibly) for the world-measure ones. The statement below
is not weakened to make this true — both readings are stated, and the strong one is
refuted where it fails. -/

/-- **The weak/context-indexed reading, assembled over the term
    structure.** At every fixed context `ξ`, a term's denotation restricted to `w`
    is exactly a fold: the `b`-bounded prefix fold for the two fixed-window row
    families (checked/unchecked-fixed, world-fixed) or the whole-record fold for the
    two moving-window families. Each case is `denote`'s own defining equation
    (`rfl`/`Iff.rfl`) — no new fold lemma, exactly as the module doc promises. -/
theorem denote_isFold {M V : Type} {Γm : FoldMonoid M} (t : @Term Entry Context M Γm V) (ξ : Context) :
    (∃ (μ' : Entry → M) (finalize' : M → V) (a b : Nat) (v' : V),
        ∀ w, denote Context t w ξ ↔ b ≤ w.length ∧ finalize' (rangeFold Γm μ' w a b) = v') ∨
    (∃ (μ' : Entry → M) (finalize' : M → V) (a : Nat) (v' : V),
        ∀ w, denote Context t w ξ ↔ finalize' (foldAll Γm μ' (w.drop a)) = v') := by
  cases t with
  | checkedFixed μ finalize a b v => exact Or.inl ⟨μ, finalize, a, b, v, fun _ => Iff.rfl⟩
  | uncheckedFixed μ finalize a b v => exact Or.inl ⟨μ, finalize, a, b, v, fun _ => Iff.rfl⟩
  | checkedMoving μ finalize a v => exact Or.inr ⟨μ, finalize, a, v, fun _ => Iff.rfl⟩
  | uncheckedMoving μ finalize a v => exact Or.inr ⟨μ, finalize, a, v, fun _ => Iff.rfl⟩
  | worldFixed μ finalize a b v =>
      exact Or.inl ⟨fun e => μ e ξ, finalize, a, b, v, fun _ => Iff.rfl⟩
  | worldMoving μ finalize a v =>
      exact Or.inr ⟨fun e => μ e ξ, finalize, a, v, fun _ => Iff.rfl⟩

/-- **No uniform fold represents a Row 2 term.** No single,
    context-independent `(μ', finalize', a', b', v')` can represent a `worldFixed`
    term's denotation at *every* context at once, given a separating context pair:
    such a representation would make the term `Determined` (a fold over `w` alone
    never mentions `ξ`), contradicting `worldFixed_not_determined_of_separating`. -/
theorem worldFixed_no_uniform_fold {M V : Type} (Γm : FoldMonoid M)
    (μ : Entry → Context → M) (finalize : M → V) (a b : Nat) (v : V)
    (w : Record Entry) (ξ₁ ξ₂ : Context)
    (hsep : ¬ (b ≤ w.length ∧ finalize (rangeFold Γm (fun e => μ e ξ₁) w a b) = v ↔
               b ≤ w.length ∧ finalize (rangeFold Γm (fun e => μ e ξ₂) w a b) = v)) :
    ¬ ∃ (μ' : Entry → M) (finalize' : M → V) (a' b' : Nat) (v' : V), ∀ w' ξ,
        denote Context (Term.worldFixed (Γm := Γm) μ finalize a b v) w' ξ
          ↔ b' ≤ w'.length ∧ finalize' (rangeFold Γm μ' w' a' b') = v' := by
  rintro ⟨μ', finalize', a', b', v', hrep⟩
  have hdet : Determined (denote Context (Term.worldFixed (Γm := Γm) μ finalize a b v)) :=
    fun w' ξ ξ' => (hrep w' ξ).trans (hrep w' ξ').symm
  exact worldFixed_not_determined_of_separating Γm μ finalize a b v w ξ₁ ξ₂ hsep hdet

/-- Row 5's analogue: no context-independent lower-bounded fold represents a
    `worldMoving` term's denotation, given a separating context pair. The
    representation's own `a'` ranges freely — a uniform fold at any lower
    bound is refuted, not only one matching the term's own `a`. -/
theorem worldMoving_no_uniform_fold {M V : Type} (Γm : FoldMonoid M)
    (μ : Entry → Context → M) (finalize : M → V) (a : Nat) (v : V)
    (w : Record Entry) (ξ₁ ξ₂ : Context)
    (hsep : ¬ (finalize (foldAll Γm (fun e => μ e ξ₁) (w.drop a)) = v ↔
               finalize (foldAll Γm (fun e => μ e ξ₂) (w.drop a)) = v)) :
    ¬ ∃ (μ' : Entry → M) (finalize' : M → V) (a' : Nat) (v' : V), ∀ w' ξ,
        denote Context (Term.worldMoving (Γm := Γm) μ finalize a v) w' ξ
          ↔ finalize' (foldAll Γm μ' (w'.drop a')) = v' := by
  rintro ⟨μ', finalize', a', v', hrep⟩
  have hdet : Determined (denote Context (Term.worldMoving (Γm := Γm) μ finalize a v)) :=
    fun w' ξ ξ' => (hrep w' ξ).trans (hrep w' ξ').symm
  exact worldMoving_not_determined_of_separating Γm μ finalize a v w ξ₁ ξ₂ hsep hdet

/-! ## NON-DEGENERATE WITNESSES — the behavioral realization of the six rows

`Term.cell_surjective` above proves the six rows are *inhabited*, but its witnesses
(`μ` constant at `Γm.e`, `finalize` constant at a supplied `v₀`) return the same
value at every record and every context. Such a term is trivially `Determined` and
trivially `Monotone` regardless of which row it is tagged with — `cell_surjective`
establishes surjectivity of `Term.cell` onto `Cell`, a fact about the six
*constructors*, not about the six rows' *behavior*. A degenerate row-5 witness
makes this concrete: `Term.worldMoving (fun _ _ => Γm.e) (fun _ => v₀) a v₀`, at any
lower bound `a`, denotes `fun _ _ => v₀ = v₀`, i.e. `True` — trivially `Determined`
and `Monotone`, exactly the *opposite* of what row 5's tag (`¬D ∧ ¬M`) asserts.

This section supplies, for each row, a witness whose measure genuinely reads its
record (an embedding, not a constant) and — for rows 2, 3, 5, 6, whose tags include
a negative half that is not unconditional in the term's abstract fields — a
concrete separating datum (a supplied entry, or a concrete pair discharging the
separating-pair hypothesis `hnt`) discharging that negative half
from actual fold behavior. Rows 1 and 4 need
no separating datum (`rangeClaim_determined`/`_monotone` never inspect `μ`/
`finalize`), so their witness below simply avoids the degenerate shape for
consistency with the other five and with what adequacy's nominative leg cites. -/

/-- **The trap, mechanized.** `cell_surjective`'s degenerate row-5 witness
    (constant `μ`, constant `finalize`) is `Determined` *and* `Monotone` — the
    exact opposite of what row 5's own tag (`¬D ∧ ¬M`) asserts, both directions
    provable by `Iff.rfl`/identity since the denoted claim reduces to `v₀ = v₀`
    regardless of `w` or `ξ`. This is the mechanized form of why `cell_surjective`
    cannot be the witness adequacy cites: a "nominative" theorem built on it would
    hold vacuously, true because the underlying claim says nothing. -/
theorem degenerate_row5_witness_determined_and_monotone {Entry Context M V : Type}
    (Γm : FoldMonoid M) (a : Nat) (v₀ : V) :
    Determined (denote (Entry := Entry) Context
      (Term.worldMoving (Γm := Γm) (fun _ _ => Γm.e) (fun _ => v₀) a v₀)) ∧
    Monotone (denote (Entry := Entry) Context
      (Term.worldMoving (Γm := Γm) (fun _ _ => Γm.e) (fun _ => v₀) a v₀)) :=
  ⟨fun _ _ _ => Iff.rfl, fun _ _ _ h _ => h⟩

/-- A fold over a one-entry record is just the measure at that entry — the
    single-step unfolding every witness below needs, since each is exhibited at a
    record of length exactly one. General over `M`, so it is proved once here
    rather than inline six times. -/
theorem foldAll_singleton {M : Type} (Γm : FoldMonoid M) (μ : Entry → M) (e : Entry) :
    foldAll Γm μ [e] = μ e := by
  show ([e] : Record Entry).foldl (fun acc e' => Γm.op acc (μ e')) Γm.e = μ e
  simp [Γm.id_left]

/-- `rangeFold_singleton`'s companion at the `[0, 1)` window: the range fold over a
    one-entry record at the trivial window is likewise just the measure at that
    entry. -/
theorem rangeFold_singleton {M : Type} (Γm : FoldMonoid M) (μ : Entry → M) (e : Entry) :
    rangeFold Γm μ [e] 0 1 = μ e := by
  show foldAll Γm μ ((([e] : Record Entry).take 1).drop 0) = μ e
  simp [foldAll_singleton]

/-! ### Rows 1 / 4 — record-reading, unconditionally sound

`μ := fun e' => [e']` over `listMonoid Entry` literally embeds the window's own
content into the fold (contrast the degenerate constant-`Γm.e` measure); `finalize
:= List.isEmpty` reads that embedding back out. Row 1/4's `D ∧ M` holds for this
choice by the same unconditional argument `checkedFixed_sound`/
`uncheckedFixed_also_sound` already give — no separating datum needed, since
neither property depends on the measure at all. -/

theorem row1_witness_nondegenerate :
    Term.cell (Context := Context) (Term.checkedFixed (Γm := listMonoid Entry)
        (fun e' => [e']) List.isEmpty 0 1 false) = .row1 ∧
    Determined (denote Context (Term.checkedFixed (Γm := listMonoid Entry)
        (fun e' => [e']) List.isEmpty 0 1 false)) ∧
    Monotone (denote Context (Term.checkedFixed (Γm := listMonoid Entry)
        (fun e' => [e']) List.isEmpty 0 1 false)) :=
  ⟨rfl, rangeClaim_determined (listMonoid Entry) Context (fun e' => [e']) List.isEmpty 0 1 false,
    rangeClaim_monotone (listMonoid Entry) Context (fun e' => [e']) List.isEmpty 0 1 false⟩

theorem row4_witness_nondegenerate :
    Term.cell (Context := Context) (Term.uncheckedFixed (Γm := listMonoid Entry)
        (fun e' => [e']) List.isEmpty 0 1 false) = .row4 ∧
    Determined (denote Context (Term.uncheckedFixed (Γm := listMonoid Entry)
        (fun e' => [e']) List.isEmpty 0 1 false)) ∧
    Monotone (denote Context (Term.uncheckedFixed (Γm := listMonoid Entry)
        (fun e' => [e']) List.isEmpty 0 1 false)) :=
  ⟨rfl, rangeClaim_determined (listMonoid Entry) Context (fun e' => [e']) List.isEmpty 0 1 false,
    rangeClaim_monotone (listMonoid Entry) Context (fun e' => [e']) List.isEmpty 0 1 false⟩

/-! ### Rows 3 / 6 — the separating entry, concretely

The same embedding measure, now exhibiting the negative half: at `w := []` the
fold is empty (`isEmpty = true`); appending any single entry `e` makes it
nonempty (`isEmpty = false`) — a genuine flip driven by the record's own content,
parametric in `e : Entry` alone (`Entry`, `Core.Model`'s own type parameter,
carries no inhabitant, so `e` is supplied, never manufactured, matching the
`isTip_not_monotone`/
`absenceClaim_not_monotone` idiom already in this corpus). -/

theorem row3_witness_nondegenerate [Nonempty Context] (e : Entry) :
    Term.cell (Context := Context) (Term.checkedMoving (Γm := listMonoid Entry)
        (fun e' => [e']) List.isEmpty 0 true) = .row3 ∧
    Determined (denote Context (Term.checkedMoving (Γm := listMonoid Entry)
        (fun e' => [e']) List.isEmpty 0 true)) ∧
    ¬ Monotone (denote Context (Term.checkedMoving (Γm := listMonoid Entry)
        (fun e' => [e']) List.isEmpty 0 true)) := by
  refine ⟨rfl, checkedMoving_determined (listMonoid Entry) (fun e' => [e']) List.isEmpty 0 true, ?_⟩
  apply checkedMoving_not_monotone_of_separating (listMonoid Entry)
    (fun e' => [e']) List.isEmpty 0 true [] e (Classical.ofNonempty)
  · show List.isEmpty (foldAll (listMonoid Entry) (fun e' => [e']) (([] : Record Entry).drop 0)) = true
    rfl
  · show List.isEmpty (foldAll (listMonoid Entry) (fun e' => [e']) (([] ++ [e]).drop 0)) ≠ true
    rw [List.drop_zero, List.nil_append, foldAll_singleton]
    simp

theorem row6_witness_nondegenerate [Nonempty Context] (e : Entry) :
    Term.cell (Context := Context) (Term.uncheckedMoving (Γm := listMonoid Entry)
        (fun e' => [e']) List.isEmpty 0 true) = .row6 ∧
    Determined (denote Context (Term.uncheckedMoving (Γm := listMonoid Entry)
        (fun e' => [e']) List.isEmpty 0 true)) ∧
    ¬ Monotone (denote Context (Term.uncheckedMoving (Γm := listMonoid Entry)
        (fun e' => [e']) List.isEmpty 0 true)) := by
  refine ⟨rfl, uncheckedMoving_determined (listMonoid Entry) (fun e' => [e']) List.isEmpty 0 true, ?_⟩
  apply uncheckedMoving_not_monotone_of_separating (listMonoid Entry)
    (fun e' => [e']) List.isEmpty 0 true [] e (Classical.ofNonempty)
  · show List.isEmpty (foldAll (listMonoid Entry) (fun e' => [e']) (([] : Record Entry).drop 0)) = true
    rfl
  · show List.isEmpty (foldAll (listMonoid Entry) (fun e' => [e']) (([] ++ [e]).drop 0)) ≠ true
    rw [List.drop_zero, List.nil_append, foldAll_singleton]
    simp

/-! ### Rows 2 / 5 — the separating context pair, concretely

`μ := fun _ ξ => [ξ]` over `listMonoid Context` reads the *ambient context* into
the fold (ignoring which entry triggered it — appropriate, since rows 2/5's
distinguishing behavior is about `ξ`, not about which entry is present). At a
one-entry record, two different contexts `ξ₁ ≠ ξ₂` (the same separating-pair
hypothesis `Witness.Cells` rows 2/5 already consume) fold to `[ξ₁]` and `[ξ₂]`
respectively — genuinely different answers, driven by which context is supplied,
not by which constructor built the term. Row 5 additionally needs the moving
window to fail `Monotone`: at the *same* fixed context, extending `[e]` to `[e, e]`
doubles the fold (`[ξ₁, ξ₁]` vs `[ξ₁]`), a length mismatch independent of any
property of `e`. -/

theorem row2_witness_nondegenerate (hnt : ∃ ξ ξ' : Context, ξ ≠ ξ') (e : Entry) :
    ∃ ξ₁ : Context,
      Term.cell (Context := Context) (Term.worldFixed (Γm := listMonoid Context)
          (fun (_ : Entry) ξ => [ξ]) id 0 1 [ξ₁]) = .row2 ∧
      Monotone (denote Context (Term.worldFixed (Γm := listMonoid Context)
          (fun (_ : Entry) ξ => [ξ]) id 0 1 [ξ₁])) ∧
      ¬ Determined (denote Context (Term.worldFixed (Γm := listMonoid Context)
          (fun (_ : Entry) ξ => [ξ]) id 0 1 [ξ₁])) := by
  obtain ⟨ξ₁, ξ₂, hne⟩ := hnt
  refine ⟨ξ₁, rfl,
    worldFixed_monotone (listMonoid Context) (fun (_ : Entry) ξ => [ξ]) id 0 1 [ξ₁], ?_⟩
  apply worldFixed_not_determined_of_separating (listMonoid Context)
    (fun (_ : Entry) ξ => [ξ]) id 0 1 [ξ₁] [e] ξ₁ ξ₂
  simp only [rangeFold_singleton]
  intro hcontra
  have hQ := (hcontra.mp ⟨by simp, rfl⟩).2
  injection hQ with h
  exact hne h.symm

theorem row5_witness_nondegenerate (hnt : ∃ ξ ξ' : Context, ξ ≠ ξ') (e : Entry) :
    ∃ ξ₁ : Context,
      Term.cell (Context := Context) (Term.worldMoving (Γm := listMonoid Context)
          (fun (_ : Entry) ξ => [ξ]) id 0 [ξ₁]) = .row5 ∧
      ¬ Determined (denote Context (Term.worldMoving (Γm := listMonoid Context)
          (fun (_ : Entry) ξ => [ξ]) id 0 [ξ₁])) ∧
      ¬ Monotone (denote Context (Term.worldMoving (Γm := listMonoid Context)
          (fun (_ : Entry) ξ => [ξ]) id 0 [ξ₁])) := by
  obtain ⟨ξ₁, ξ₂, hne⟩ := hnt
  refine ⟨ξ₁, rfl, ?_, ?_⟩
  · apply worldMoving_not_determined_of_separating (listMonoid Context)
      (fun (_ : Entry) ξ => [ξ]) id 0 [ξ₁] [e] ξ₁ ξ₂
    simp only [List.drop_zero, foldAll_singleton]
    intro hcontra
    have hQ := hcontra.mp rfl
    injection hQ with h
    exact hne h.symm
  · apply worldMoving_not_monotone_of_separating (listMonoid Context)
      (fun (_ : Entry) ξ => [ξ]) id 0 [ξ₁] [e] e ξ₁
    · show id (foldAll (listMonoid Context) (fun _ : Entry => [ξ₁]) (([e] : Record Entry).drop 0))
        = [ξ₁]
      rw [List.drop_zero]
      exact foldAll_singleton (listMonoid Context) (fun _ => [ξ₁]) e
    · show id (foldAll (listMonoid Context) (fun _ : Entry => [ξ₁])
        (([e] ++ [e] : Record Entry).drop 0)) ≠ [ξ₁]
      rw [List.drop_zero, foldAll_append, foldAll_singleton]
      intro hcontra
      have hlen := congrArg List.length hcontra
      simp [listMonoid] at hlen

/-! ## GENERATIVE, FORWARD — the record-measure fragment folds uniformly -/

/-- The record-measure fragment: the four rows whose measure never reads the
    ambient context in the first place (`checkedFixed`/`uncheckedFixed`/
    `checkedMoving`/`uncheckedMoving`) — everything but the two world-measure
    rows. Made explicit so `denote_isFold_uniform` below can state the fragment
    restriction rather than leave it implicit in which cases the proof happens to
    cover. -/
def Term.RecordMeasure {M V : Type} {Γm : FoldMonoid M} : @Term Entry Context M Γm V → Prop
  | .checkedFixed .. => True
  | .uncheckedFixed .. => True
  | .checkedMoving .. => True
  | .uncheckedMoving .. => True
  | .worldFixed .. => False
  | .worldMoving .. => False

/-- **Adequacy, generative/forward, strong reading.** Every term of the
    record-measure fragment denotes a *single*, context-independent fold — one
    `(μ', finalize', ...)` that works at *every* `ξ` at once, not merely at each
    `ξ` taken separately (`denote_isFold`'s weaker, unconditional-over-all-six-rows
    reading). The fragment restriction is not cosmetic: `worldFixed_no_uniform_fold`
    and `worldMoving_no_uniform_fold` below refute exactly this strong reading for
    the two excluded rows, given a separating context pair — supplied concretely by
    `row2_witness_nondegenerate`/`row5_witness_nondegenerate` above. -/
theorem denote_isFold_uniform {M V : Type} {Γm : FoldMonoid M} (t : @Term Entry Context M Γm V)
    (hfrag : t.RecordMeasure) :
    (∃ (μ' : Entry → M) (finalize' : M → V) (a b : Nat) (v' : V),
        ∀ w ξ, denote Context t w ξ ↔ b ≤ w.length ∧ finalize' (rangeFold Γm μ' w a b) = v') ∨
    (∃ (μ' : Entry → M) (finalize' : M → V) (a : Nat) (v' : V),
        ∀ w ξ, denote Context t w ξ ↔ finalize' (foldAll Γm μ' (w.drop a)) = v') := by
  cases t with
  | checkedFixed μ finalize a b v => exact Or.inl ⟨μ, finalize, a, b, v, fun _ _ => Iff.rfl⟩
  | uncheckedFixed μ finalize a b v => exact Or.inl ⟨μ, finalize, a, b, v, fun _ _ => Iff.rfl⟩
  | checkedMoving μ finalize a v => exact Or.inr ⟨μ, finalize, a, v, fun _ _ => Iff.rfl⟩
  | uncheckedMoving μ finalize a v => exact Or.inr ⟨μ, finalize, a, v, fun _ _ => Iff.rfl⟩
  | worldFixed _ _ _ _ _ => exact absurd hfrag (by simp [Term.RecordMeasure])
  | worldMoving _ _ _ _ => exact absurd hfrag (by simp [Term.RecordMeasure])

/-! ## GENERATIVE, BACKWARD — cited, not mechanized

**Every fold over the record is denoted by some term of the record-measure
fragment** — the converse of `denote_isFold_uniform`: given an arbitrary
list-homomorphic `(μ', finalize', v')` (or its `[a,b)`-windowed variant), a term
exists whose denotation matches it exactly. This is *not* proved here. It is the
third homomorphism theorem (Gibbons, "The Third Homomorphism Theorem," 1996 —
citing the fact that a function that is both a left-fold and a right-fold over
lists is a list homomorphism, and conversely that a list homomorphism arises from
an associative combining operator, i.e. is exactly a `foldAll`/`rangeFold`
instance): the class of "term denotations" (`Term.checkedMoving`/`.checkedFixed`/
etc. and their `⟦·⟧`) and the class of "list-homomorphic folds" (`foldAll Γm μ' ·`)
coincide, but establishing that coincidence in the converse direction is a
published theorem about fold algebra, not new content this development
contributes. The rule this package holds to is that published theorems are
cited and mechanization is reserved for what is ours — so this leg is recorded here
as a citation, deliberately with no Lean statement standing in for it: no new
declared axiom, no placeholder-tactic stand-in, no hand-rolled proof of a
homomorphism-representation fact this package does not need in order to state
its own results. -/

/-! ## NOMINATIVE — every row is genuinely realized, for genuine instantiations

The six rows classify *some* term's denotation — but only conditionally: the
degenerate witness above shows the naive universal ("every term's own tag matches
its behavior") is **false** as an unconditional statement, since a constant `μ`/
`finalize` makes every row's positive half hold and every row's negative half
fail regardless of tag. What is true, and is adequacy's nominative content, is
that each row has a *genuine* instantiation — built from the non-degenerate
witnesses above — whose denotation carries exactly the full two-sided signature
(`Witness.Cells`' table: D/M where asserted, ¬D/¬M where asserted) its own tag
names, discharged from actual fold behavior rather than from which constructor
built the term. -/

theorem adequacy_nominative [Nonempty Context] (hnt : ∃ ξ ξ' : Context, ξ ≠ ξ') (e : Entry) :
    (Term.cell (Context := Context) (Term.checkedFixed (Γm := listMonoid Entry)
          (fun e' => [e']) List.isEmpty 0 1 false) = .row1 ∧
        Determined (denote Context (Term.checkedFixed (Γm := listMonoid Entry)
          (fun e' => [e']) List.isEmpty 0 1 false)) ∧
        Monotone (denote Context (Term.checkedFixed (Γm := listMonoid Entry)
          (fun e' => [e']) List.isEmpty 0 1 false))) ∧
    (∃ ξ₁ : Context,
        Term.cell (Context := Context) (Term.worldFixed (Γm := listMonoid Context)
            (fun (_ : Entry) ξ => [ξ]) id 0 1 [ξ₁]) = .row2 ∧
        Monotone (denote Context (Term.worldFixed (Γm := listMonoid Context)
            (fun (_ : Entry) ξ => [ξ]) id 0 1 [ξ₁])) ∧
        ¬ Determined (denote Context (Term.worldFixed (Γm := listMonoid Context)
            (fun (_ : Entry) ξ => [ξ]) id 0 1 [ξ₁]))) ∧
    (Term.cell (Context := Context) (Term.checkedMoving (Γm := listMonoid Entry)
          (fun e' => [e']) List.isEmpty 0 true) = .row3 ∧
        Determined (denote Context (Term.checkedMoving (Γm := listMonoid Entry)
          (fun e' => [e']) List.isEmpty 0 true)) ∧
        ¬ Monotone (denote Context (Term.checkedMoving (Γm := listMonoid Entry)
          (fun e' => [e']) List.isEmpty 0 true))) ∧
    (Term.cell (Context := Context) (Term.uncheckedFixed (Γm := listMonoid Entry)
          (fun e' => [e']) List.isEmpty 0 1 false) = .row4 ∧
        Determined (denote Context (Term.uncheckedFixed (Γm := listMonoid Entry)
          (fun e' => [e']) List.isEmpty 0 1 false)) ∧
        Monotone (denote Context (Term.uncheckedFixed (Γm := listMonoid Entry)
          (fun e' => [e']) List.isEmpty 0 1 false))) ∧
    (∃ ξ₁ : Context,
        Term.cell (Context := Context) (Term.worldMoving (Γm := listMonoid Context)
            (fun (_ : Entry) ξ => [ξ]) id 0 [ξ₁]) = .row5 ∧
        ¬ Determined (denote Context (Term.worldMoving (Γm := listMonoid Context)
            (fun (_ : Entry) ξ => [ξ]) id 0 [ξ₁])) ∧
        ¬ Monotone (denote Context (Term.worldMoving (Γm := listMonoid Context)
            (fun (_ : Entry) ξ => [ξ]) id 0 [ξ₁]))) ∧
    (Term.cell (Context := Context) (Term.uncheckedMoving (Γm := listMonoid Entry)
          (fun e' => [e']) List.isEmpty 0 true) = .row6 ∧
        Determined (denote Context (Term.uncheckedMoving (Γm := listMonoid Entry)
          (fun e' => [e']) List.isEmpty 0 true)) ∧
        ¬ Monotone (denote Context (Term.uncheckedMoving (Γm := listMonoid Entry)
          (fun e' => [e']) List.isEmpty 0 true))) :=
  ⟨row1_witness_nondegenerate, row2_witness_nondegenerate hnt e, row3_witness_nondegenerate e,
    row4_witness_nondegenerate, row5_witness_nondegenerate hnt e, row6_witness_nondegenerate e⟩

/-! ## ADEQUACY, assembled

**The grammar's terms are adequate for the six-row cell table**, in the precise
sense the three legs above establish jointly:

* generative, forward (`denote_isFold_uniform`): every record-measure term
  (rows 1, 3, 4, 6) denotes a single fold uniform in the context — mechanized;
* generative, forward, refuted outside the fragment
  (`worldFixed_no_uniform_fold`/`worldMoving_no_uniform_fold`): the two
  world-measure rows (2, 5) genuinely need the ambient context, so the fragment
  restriction above is forced, not a convenience — mechanized;
* generative, backward ("every fold is denoted by some term"): the third
  homomorphism theorem (Gibbons 1996) — **cited**, not mechanized (see the module
  doc above; no Lean statement stands in for it);
* nominative (`adequacy_nominative`): every one of the six rows is genuinely
  realized — its full D/M signature discharged from actual fold behavior at a
  concrete non-degenerate witness, not merely from which constructor built the
  term — mechanized, and false as an unconditional universal
  (`degenerate_row5_witness_determined_and_monotone` mechanizes the
  counterexample), true for the genuine instantiations `adequacy_nominative`
  exhibits.

Scoped out: the claim connectives (`∧`/`∨`/`| k`) and the closure judgment
(`∴ c ∵ ⟨Σ|B⟩`) — `Term`'s own module doc explains why extending `Term` to them
is future work this file does not claim. -/

/-! ## CONTEXT-BLIND AT THE EMPTY RECORD — no term expresses "the world is this one"

The paper's trichotomy section answers a reviewer's attack — "three axes from
three parameters of a query is definitional" — by exhibiting a claim no query
expresses: `EonEalm.exists_undetermined_claim`'s own witness, `fun _ ξ => ξ =
ξ₁`, the claim "the ambient context *is* `ξ₁`" verbatim,
with no reference to the record at all. This section mechanizes why: every
`Term`'s denotation, restricted to the empty record, is the same `Prop` in
every context. `denote`'s six equations at `w := []` either never mention `ξ`
to begin with (`checkedFixed`/`uncheckedFixed`/`checkedMoving`/
`uncheckedMoving` — see `denote` above, each right-hand side is `fun w _ =>
…`), or fold over `([] : Record Entry).take b |>.drop a` / `([] :
Record Entry).drop a`, both `[]` for any `a`/`b`, collapsing `rangeFold`/
`foldAll` to the monoid unit `Γm.e` (`foldAll_nil`) regardless of which
measure `fun e => μ e ξ` was supplied — so `worldFixed`/`worldMoving` are
context-blind there too, even though they are genuinely context-*dependent*
at a nonempty record (`row2_witness_nondegenerate`/`row5_witness_nondegenerate`
above already exhibit that, concretely, at `[e]`).

This is a fact about the **term language's** denotations specifically — the
empty-record collapse is a property of `rangeFold`/`foldAll` at `[]`, not a
claim that no `Claim Entry Context` whatsoever can read `ξ` at the empty
record: `fun _ ξ => ξ = ξ₁` itself is such a claim, and is exactly the point
— it is a claim the term language cannot express. -/

/-- **Context-blind at the empty record.** Every term's denotation at the
    empty record is the same `Prop` in every context — the six-case content
    behind the module doc's claim above. The four record-measure rows never
    mention `ξ` in `denote`'s defining equation at all, at any `w` (`Iff.rfl`,
    not merely at `[]`); the two world-measure rows do mention `ξ`, but
    `rangeFold`/`foldAll` collapse to `Γm.e` at `[]` (`foldAll_nil`, after
    `[].take b = []` / `[].drop a = []`) whatever measure was folded, so each
    side reduces to a `ξ`-independent proposition. -/
theorem denote_context_blind_empty {M V : Type} {Γm : FoldMonoid M}
    (t : @Term Entry Context M Γm V) (ξ ξ' : Context) :
    denote Context t [] ξ ↔ denote Context t [] ξ' := by
  cases t with
  | checkedFixed μ finalize a b v => exact Iff.rfl
  | uncheckedFixed μ finalize a b v => exact Iff.rfl
  | checkedMoving μ finalize a v => exact Iff.rfl
  | uncheckedMoving μ finalize a v => exact Iff.rfl
  | worldFixed μ finalize a b v =>
      have h : ∀ ζ : Context, rangeFold Γm (fun e => μ e ζ) [] a b = Γm.e := by
        intro ζ
        show foldAll Γm (fun e => μ e ζ) ((([] : Record Entry).take b).drop a) = Γm.e
        simp [foldAll_nil]
      show (b ≤ ([] : Record Entry).length ∧
              finalize (rangeFold Γm (fun e => μ e ξ) [] a b) = v) ↔
           (b ≤ ([] : Record Entry).length ∧
              finalize (rangeFold Γm (fun e => μ e ξ') [] a b) = v)
      rw [h ξ, h ξ']
  | worldMoving μ finalize a v =>
      have h : ∀ ζ : Context,
          foldAll Γm (fun e => μ e ζ) (([] : Record Entry).drop a) = Γm.e := by
        intro ζ
        simp [foldAll_nil]
      show finalize (foldAll Γm (fun e => μ e ξ) (([] : Record Entry).drop a)) = v ↔
           finalize (foldAll Γm (fun e => μ e ξ') (([] : Record Entry).drop a)) = v
      rw [h ξ, h ξ']

/-- **No term expresses "the world is this one."** For any separating pair
    `ξ₁ ≠ ξ₂`, no term of the language — at any `M`, `Γm`, `V` the language
    admits — denotes the claim `fun _ ξ => ξ = ξ₁`
    (the witness of `EonEalm.exists_undetermined_claim`).
    That claim is undetermined already at the empty record (`ξ₁ = ξ₁` holds
    there, `ξ₂ = ξ₁` does not, since `ξ₁ ≠ ξ₂`), while
    `denote_context_blind_empty` says every term's denotation is determined
    at the empty record — so no term can equal it. This is a statement about
    the **term language's** denotations, not about claims in general: it
    rules out one function `Claim Entry Context` from arising as some
    `⟦t⟧`, not that context-reading claims cannot be written down at all. -/
theorem no_term_denotes_context_claim {M V : Type} {Γm : FoldMonoid M}
    (ξ₁ ξ₂ : Context) (hne : ξ₁ ≠ ξ₂) :
    ¬ ∃ t : @Term Entry Context M Γm V, denote Context t = fun _ ξ => ξ = ξ₁ := by
  rintro ⟨t, ht⟩
  have hiff := denote_context_blind_empty t ξ₁ ξ₂
  rw [ht] at hiff
  have h2 : ξ₂ = ξ₁ := hiff.mp rfl
  exact hne h2.symm

/-! ## WINDOWS — a bounded scheme reaching `checkedFixed`'s own claim

`Instance.Window.prefixScheme` is bounded (`≤ Nat.log2 b + 1` certificate
entries) but reaches only `[0, b)`; `checkedFixed`'s own claim (`rangeClaim`,
via `denote`) ranges over `[a, b)` (see `Instance.Window`'s own module doc for
the full argument). `Instance.Window.windowScheme` at `Instance.Window.
binaryCover` is the bounded construction that reaches it; the two declarations
below carry it over to `denote`'s own claim — first by identity of the
underlying fold (`windowFold_eq_rangeFold`), then as the coverage theorem
itself (`checkedFixed_bounded_scheme`). The bridge is stated from this side
because `Instance.Window` cannot import `Witness.Grammar` (see this file's own
"Mathlib-free" section). -/

/-- **The bridging lemma.** `Instance.Window.windowFold` and `rangeFold` are
    the identical fold, `foldAll Γm μ ((w.take b).drop a)` stated verbatim in
    each of two modules that cannot import one another (`Instance.Window`
    sits below `Witness.Grammar` in the import order, by design — see both
    modules' doc comments) — this identifies them by name so `checkedFixed_
    bounded_scheme` can transport `Instance.Window.windowScheme`'s certificate
    across the boundary. `rfl`: both sides share one definition, unfolded. -/
theorem windowFold_eq_rangeFold {M : Type} (Γm : Instance.QueryProof.FoldMonoid M)
    (μ : Entry → M) (w : Record Entry) (a b : Nat) :
    Instance.Window.windowFold Γm μ w a b = rangeFold Γm μ w a b := rfl

/-- **Coverage of the calculus's own window terms, sound and bounded.** A
    `checkedFixed` term's denotation is exactly `Instance.Window.windowClaim`
    (via `windowFold_eq_rangeFold`, since `rangeClaim` and `windowClaim` are
    the identical `b ≤ w.length ∧ finalize (· w a b) = v` shape over the same
    fold under different names). `Instance.Window.windowScheme` at
    `Instance.Window.binaryCover` is `EnduringSound` for it under
    `H : OpeningSound` (`Instance.Window.windowScheme_enduringSound`), and its
    accepted certificates have length `≤ 2 * Nat.log2 (b - a) + 2`
    (`Instance.Window.windowScheme_certLen` plus `binaryCover`'s own `bound`).
    The bound alone would say nothing about what an accepted certificate
    proves; `Instance.Window.prefixScheme` supplies soundness and a bound
    together for `[0, b)`, and this is the same pairing for every `[a, b)`.
    Stated as a conjunction over `Instance.Window`'s own concrete types
    (rather than an existential over an abstract `Scheme`) because
    `Scheme.Proof` is not fixed to `List (Block × M)` for an arbitrary scheme
    — quantifying `∀ c : List (Block × M), S.V h c → …` for an abstract `S`
    would not type-check; naming `windowScheme … binaryCover …` concretely
    sidesteps that. -/
theorem checkedFixed_bounded_scheme [Nonempty Context] {M V Comm : Type}
    (Γm : Instance.QueryProof.FoldMonoid M) (Γ : Commitment Entry Comm)
    (Op : Instance.Window.BlockOpener Comm M) (μ : Entry → M) (finalize : M → V)
    (a b : Nat) (v : V)
    (hc : Instance.Window.OpeningCompleteOn Γm Γ Op μ Instance.Window.Aligned)
    (H : Instance.Window.OpeningSound Γm Γ Op μ) :
    (denote Context (Term.checkedFixed (Γm := Γm) μ finalize a b v)
        = Instance.Window.windowClaim Γm Context μ finalize a b v) ∧
      EnduringSound (Instance.Window.windowScheme Γm Γ Op Instance.Window.binaryCover Context μ
        finalize a b v Instance.Window.Aligned hc Instance.Window.binaryCover_aligned) ∧
      (∀ h (c : List (Instance.Window.Block × M)),
          (Instance.Window.windowScheme Γm Γ Op Instance.Window.binaryCover Context μ finalize a b v
              Instance.Window.Aligned hc Instance.Window.binaryCover_aligned).V h c →
            c.length ≤ 2 * Nat.log2 (b - a) + 2) := by
  refine ⟨?_, ?_, ?_⟩
  · funext w ξ
    show (b ≤ w.length ∧ finalize (rangeFold Γm μ w a b) = v)
        = (b ≤ w.length ∧ finalize (Instance.Window.windowFold Γm μ w a b) = v)
    rw [windowFold_eq_rangeFold]
  · exact Instance.Window.windowScheme_enduringSound Γm Γ Op Instance.Window.binaryCover Context μ
      finalize a b v Instance.Window.Aligned hc Instance.Window.binaryCover_aligned H
  · intro h c hacc
    exact Instance.Window.windowScheme_certLen Γm Γ Op Instance.Window.binaryCover Context μ
      finalize a b v Instance.Window.Aligned hc Instance.Window.binaryCover_aligned h c hacc

/-! `Entry`/`Context`/`M`/`V`/`Comm` are parameters (`Core.lean`'s own module
doc), so this proof should add no axiom of its own — `#guard_msgs`
(`Checks.lean`'s own idiom) fails the build the moment the printed axiom list
stops matching the exact text recorded below. -/

/--
info: 'Witness.Grammar.checkedFixed_bounded_scheme' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms checkedFixed_bounded_scheme

end Grammar
end Witness
