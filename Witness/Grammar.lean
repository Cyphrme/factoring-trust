import Instance.QueryProof

/-!
# Witness.Grammar — Q4: the query term language, its denotation, and honesty

Mechanizes the grammar's syntax (`.ledger/state/grammar-syntax.md` §1–§2, "G0",
authored in conversation with the head) as a Lean term language, over the shape
that ruling fixed: **one core judgment**, `⊢⁺`/`⊨` as sugar rather than separate
constructors, and the closure/basis calculus (`∴ c ∵ ⟨Σ|B⟩`) left entirely out of
scope — a second calculus over different objects (dependency closures paired with
evidence), never unified with this one.

## What `Term` is, precisely

The grammar's `c ::= Q = v | c ∧ c | c ∨ c | c | k` and its three judgments
`R ⊨ c`, `R ⊢ c ◁ π`, `R ⊢⁺ c ◁ π` are **not** re-mechanized here. The judgments
already exist — `EonEalm.Determined`/`Scheme`/`SnapshotSound`/`EnduringSound` (
`Core.Schemes`) are exactly `⊨`/`⊢`/`⊢⁺` under other names, per the ruling's own
citation of `EnduringSound` vs `SnapshotSound`. What did not exist is the atomic
query `Q = ⟨μ ; M ; f⟩ˢ ρ` as syntax with a denotation — `Term` below is that,
and only that: the fold triple (measure, monoid, finalizer) plus a range, tagged
by the three modes the cell table's six rows are built from. The claim
connectives (`∧`, `∨`, `| k`) and the closure judgment are genuinely different
content (finite conjunction/disjunction of `Claim`s is definable in one line from
`Prop`'s own connectives with no new theory, and closure is the out-of-scope
second calculus) — extending `Term` to them is future work this node does not
claim, not an oversight.

## Six constructors, not eight, and why that is not a well-formedness side condition

A world-read measure and a declared checker never coexist: `EonEalm.
determination_gate` forbids a snapshot-sound scheme for *any* claim that is not
record-determined, checker or no, so "checked" is not a coordinate a world-read
term could honestly carry. Rather than declare all eight `(read, checker,
window)` combinations and add a well-formedness predicate ruling two out, `Term`
below simply has no constructor for them — the excluded pair is not
constructible, not merely disallowed. This is the minimality ruling applied
directly: a redundant constructor would force `Term.cell` (deliverable 4) to be
a surjection quotiented down to six classes rather than a total function onto a
six-constructor type, and every metatheorem below would carry two dead cases.

## Base case reused, not re-derived

`Instance.QueryProof.foldAll` and the proof technique behind `queryClaim`'s
three theorems (`_determined`, `_monotone`, `_hnp`) plus
`queryClaim_enduring_exists` are the "base case [...] already proved" the
dispatch names. `Instance.QueryProof` itself stays a **prefix** instance
(`Σ_μ [0, b)`, `blockScheme` included) by design — generalizing its own scheme
is out of scope here, and would blur the line between "the grammar's window"
and "the one concrete verification scheme `Witness.Cells` exhibits for it."
So the fixed-window rows below fold over `[a, b)` via a small range-fold
family (`rangeFold`/`rangeClaim`) local to this file, built the same way
`queryClaim` is — `foldAll` plus `endurance_construction`/`hasChecker_trivial`
— rather than by editing `Instance.QueryProof`. The moving-window cases still
reuse `foldAll` directly (no truncation, matching `movingAbsenceClaim`'s own
shape); the world-read cases reuse `rangeFold`/`foldAll` at the measure
`fun e => μ e ξ`, holding `ξ` fixed for one fold. No new `induction`: every
proof below is the same shape `queryClaim_monotone` already used, one extra
rewrite for the added lower bound.

## The window is `[a, b)`, matching `grammar-syntax.md`

The design record's range is general, `ρ ::= [a,b) | [a,now)` — a lower bound
`a` as well as an upper one. The three fixed-window constructors carry both:
`rangeFold Γm μ w a b := foldAll Γm μ ((w.take b).drop a)` — take the record's
first `b` entries, then drop the first `a` of those, leaving exactly `[a,b)`.
Framing it this way (rather than `(w.drop a).take (b - a)`) is what keeps the
monotonicity proof a one-line extension of `queryClaim_monotone`'s own:
`(w ++ u).take b = w.take b` (for `b ≤ w.length`) is the whole argument
already, and `List.drop a` applied to an equal pair of lists needs nothing
further — extending the record past `b` cannot touch entries below `b`,
identically for any `a`, so the argument that made `[0, b)` monotone makes
`[a, b)` monotone for the same reason.

## Mathlib-free: `Witness`, unchanged

This file lives in the existing `Witness` `lean_lib` (already Mathlib-free, and
already in `lakefile.toml`'s `defaultTargets`) rather than a new one — the
campaign DAG's own `file_surface` for this node names `Witness/Grammar.lean`,
`Witness/Cells.lean`, `Witness.lean` directly, and `import Instance.QueryProof`
only reaches `Core` transitively (`Instance/QueryProof.lean` imports `Core`
alone), so `Witness`'s Mathlib-freedom is preserved, not merely unbroken by
accident.
-/

namespace Witness
namespace Grammar

open EonEalm
open Instance.QueryProof

/-- A query term: the fold triple `⟨μ ; M ; f⟩` at a range, tagged by exactly the
    six combinations the cell table's determination gate leaves realizable — see
    the module doc for why there is no seventh or eighth constructor.

    - `checkedFixed`/`uncheckedFixed` — record measure, fixed window `[a, b)`;
      differ only in the declared checker tag (Row 1 / Row 4).
    - `checkedMoving`/`uncheckedMoving` — record measure, moving window
      `[0, now)` (Row 3 / Row 6).
    - `worldFixed`/`worldMoving` — world measure (`Entry → Context → M`,
      curried in place of the design's `E × Ξ → M`), fixed window `[a, b)` /
      moving window `[0, now)` (Row 2 / Row 5); no checked/unchecked split,
      since the checker coordinate is not free here at all. -/
inductive Term {M : Type} (Γm : FoldMonoid M) {V : Type} : Type where
  /-- Row 1 — the verifiable cell. -/
  | checkedFixed (μ : Entry → M) (finalize : M → V) (a b : Nat) (v : V) : Term Γm
  /-- Row 3 — "trust the liveness-holder." -/
  | checkedMoving (μ : Entry → M) (finalize : M → V) (v : V) : Term Γm
  /-- Row 4 — "trust the voucher." -/
  | uncheckedFixed (μ : Entry → M) (finalize : M → V) (a b : Nat) (v : V) : Term Γm
  /-- Row 6 — the voucher, restated on staleness. -/
  | uncheckedMoving (μ : Entry → M) (finalize : M → V) (v : V) : Term Γm
  /-- Row 2 — "trust the witness-of-history," fixed window. -/
  | worldFixed (μ : Entry → Context → M) (finalize : M → V) (a b : Nat) (v : V) : Term Γm
  /-- Row 5 — witness-of-history, moving window. -/
  | worldMoving (μ : Entry → Context → M) (finalize : M → V) (v : V) : Term Γm

/-! ## The range fold `[a, b)`, local to this file

`Instance.QueryProof` stays a prefix (`[0, b)`) instance by design (see the
module doc) — the range-fold family below is `Term`'s own, built the same way
`queryClaim` is (`foldAll` plus `endurance_construction`/`hasChecker_trivial`),
never by editing `Instance.QueryProof`. -/

/-- `[a, b)` of `w`, via `μ`: take the first `b` entries, then drop the first
    `a` of those. Framed this way (rather than `(w.drop a).take (b - a)`) so
    that `rangeClaim_monotone` extends `queryClaim_monotone`'s own proof by one
    rewrite — see the module doc. -/
def rangeFold {M : Type} (Γm : FoldMonoid M) (μ : Entry → M) (w : Record) (a b : Nat) :
    M :=
  foldAll Γm μ ((w.take b).drop a)

variable {M : Type} (Γm : FoldMonoid M) {V : Type}

/-- The range-query claim: the fold over `w[a, b)`, finalized, equals `v` — and
    `b` is actually available (`b ≤ w.length`). Ignores `ξ` (`Determined`) by
    construction, exactly as `queryClaim` does. -/
def rangeClaim (μ : Entry → M) (finalize : M → V) (a b : Nat) (v : V) : Claim :=
  fun w _ => b ≤ w.length ∧ finalize (rangeFold Γm μ w a b) = v

theorem rangeClaim_determined (μ : Entry → M) (finalize : M → V) (a b : Nat) (v : V) :
    Determined (rangeClaim Γm μ finalize a b v) :=
  fun _ _ _ => Iff.rfl

/-- `w ⊑ w'` leaves `w'[a, b) = w[a, b)` for `b ≤ w.length`: extending the
    record cannot touch entries below `b`, for any `a` — the one-rewrite
    extension of `queryClaim_monotone` the module doc promises. -/
theorem rangeClaim_monotone (μ : Entry → M) (finalize : M → V) (a b : Nat) (v : V) :
    Monotone (rangeClaim Γm μ finalize a b v) := by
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
theorem rangeClaim_hnp (μ : Entry → M) (finalize : M → V) (a b : Nat) (v : V) :
    HasChecker (determinedProj (rangeClaim Γm μ finalize a b v)
      (rangeClaim_determined Γm μ finalize a b v)) :=
  hasChecker_trivial _

/-- The scheme, obtained the same way `queryClaim_enduring_exists` is —
    `endurance_construction` applied to `rangeClaim`'s `Determined`/`Monotone`/
    `HasChecker` facts, no new induction. -/
theorem rangeClaim_enduring_exists {Comm : Type} (μ : Entry → M) (finalize : M → V)
    (Γ : Commitment Comm) (a b : Nat) (v : V) :
    ∃ S : Scheme Γ (rangeClaim Γm μ finalize a b v), EnduringSound S :=
  endurance_construction Γ (rangeClaim Γm μ finalize a b v)
    (rangeClaim_determined Γm μ finalize a b v) (rangeClaim_monotone Γm μ finalize a b v)
    (rangeClaim_hnp Γm μ finalize a b v)

/-! ## The denotation `⟦·⟧` -/

/-- `⟦·⟧` — a term's denotation, folding over the record (and, for a world-read
    term, over the record at a fixed ambient context). `checkedFixed`/
    `uncheckedFixed` unfold to `rangeClaim` verbatim, on purpose: it is what
    lets `checkedFixed_sound` below reuse `rangeClaim_enduring_exists` with no
    rewriting. -/
def denote {M V : Type} {Γm : FoldMonoid M} : @Term M Γm V → Claim
  | .checkedFixed μ finalize a b v => rangeClaim Γm μ finalize a b v
  | .uncheckedFixed μ finalize a b v => rangeClaim Γm μ finalize a b v
  | .checkedMoving μ finalize v => fun w _ => finalize (foldAll Γm μ w) = v
  | .uncheckedMoving μ finalize v => fun w _ => finalize (foldAll Γm μ w) = v
  | .worldFixed μ finalize a b v =>
      fun w ξ => b ≤ w.length ∧ finalize (rangeFold Γm (fun e => μ e ξ) w a b) = v
  | .worldMoving μ finalize v =>
      fun w ξ => finalize (foldAll Γm (fun e => μ e ξ) w) = v

/-! ## SOUNDNESS — Row 1's declared modes are honest -/

/-- **SOUNDNESS (deliverable 3).** A term tagged `checkedFixed` (Row 1) denotes a
    claim that is `Determined` and `Monotone`, and — `HasChecker` being
    trivially satisfiable at the oracle stratum this Mathlib-free package works
    at (`hasChecker_trivial`, consumed inside `rangeClaim_enduring_exists`) —
    admits an enduring-sound scheme over *any* commitment. `denote` unfolds a
    `checkedFixed` term to `rangeClaim` by definition (see `denote` above), so
    this is `rangeClaim_{determined,monotone,enduring_exists}` applied at the
    term's own fields — no new induction, exactly "the general statement over
    the term structure" the already-proved base case licenses. -/
theorem checkedFixed_sound {M V Comm : Type} (Γm : FoldMonoid M) (Γ : Commitment Comm)
    (μ : Entry → M) (finalize : M → V) (a b : Nat) (v : V) :
    Determined (denote (Term.checkedFixed (Γm := Γm) μ finalize a b v)) ∧
      Monotone (denote (Term.checkedFixed (Γm := Γm) μ finalize a b v)) ∧
      ∃ S : Scheme Γ (denote (Term.checkedFixed (Γm := Γm) μ finalize a b v)), EnduringSound S :=
  ⟨rangeClaim_determined Γm μ finalize a b v, rangeClaim_monotone Γm μ finalize a b v,
    rangeClaim_enduring_exists Γm μ finalize Γ a b v⟩

/-- **Caveat, not a contradiction of the settled shape.** At this Mathlib-free,
    oracle-stratum package, `uncheckedFixed` (Row 4) reaches the *identical*
    conclusion, by the identical proof: `rangeClaim_determined`/`_monotone`
    never inspect a "checked" intent at all, and `rangeClaim_enduring_exists`
    needs only `HasChecker`, trivially available for every predicate here
    (`EonEalm.hasChecker_trivial`). This mechanizes, rather than contradicts,
    `grammar-syntax.md` §2's own caveat — "the grammar cannot detect a lie about
    computability; it makes the lie checkable" — and it is exactly why
    `checkedFixed_sound` is stated about the `checkedFixed` tag specifically and
    never claimed as "Row 1 is the only tag reaching this conclusion." The
    checker tag becomes load-bearing only once a genuine, non-trivial checker
    replaces `hasChecker_trivial` at a computable stratum — `Effective/`,
    outside this Mathlib-free package by construction (`AGENTS.md`). -/
theorem uncheckedFixed_also_sound {M V Comm : Type} (Γm : FoldMonoid M) (Γ : Commitment Comm)
    (μ : Entry → M) (finalize : M → V) (a b : Nat) (v : V) :
    Determined (denote (Term.uncheckedFixed (Γm := Γm) μ finalize a b v)) ∧
      Monotone (denote (Term.uncheckedFixed (Γm := Γm) μ finalize a b v)) ∧
      ∃ S : Scheme Γ (denote (Term.uncheckedFixed (Γm := Γm) μ finalize a b v)), EnduringSound S :=
  ⟨rangeClaim_determined Γm μ finalize a b v, rangeClaim_monotone Γm μ finalize a b v,
    rangeClaim_enduring_exists Γm μ finalize Γ a b v⟩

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
term's abstract fields — the witness must be supplied because nothing in
`Entry`/`Context`'s own axioms manufactures one (`Core.Model` grants no inhabitant
of either beyond `Context.inhabited`, which is not enough to separate two values).

**This is the reportable gap the dispatch asked for**: `Term` as built admits
tag-dishonest instantiations — nothing in the type forces a `checkedMoving` term's
fold to actually depend on the window, or a `worldFixed` term's measure to actually
depend on the context. The theorems below are the strongest *true* statement the
abstractness of `μ`/`finalize` allows: honest, hypothesis-carrying tag soundness,
not a weaker restatement chosen for convenience. -/

/-! ### Row 3 / Row 6 — `Determined` unconditionally (the moving-window claim never
inspects `ξ`, exactly as the fixed-window rows don't). -/

theorem checkedMoving_determined {M V : Type} (Γm : FoldMonoid M)
    (μ : Entry → M) (finalize : M → V) (v : V) :
    Determined (denote (Term.checkedMoving (Γm := Γm) μ finalize v)) :=
  fun _ _ _ => Iff.rfl

theorem uncheckedMoving_determined {M V : Type} (Γm : FoldMonoid M)
    (μ : Entry → M) (finalize : M → V) (v : V) :
    Determined (denote (Term.uncheckedMoving (Γm := Γm) μ finalize v)) :=
  fun _ _ _ => Iff.rfl

/-- **Row 3, the ¬M half, honestly.** A `checkedMoving` term fails `Monotone` given a
    *separating entry*: a record `w` at which the term's claim holds, extended by one
    entry `e` at which it fails — the `Instance.QueryProof.isTip_not_monotone` /
    `movingAbsence_not_monotone` idiom, transported from those concrete claims to the
    abstract fold. -/
theorem checkedMoving_not_monotone_of_separating {M V : Type} (Γm : FoldMonoid M)
    (μ : Entry → M) (finalize : M → V) (v : V) (w : Record) (e : Entry) (ξ : Context)
    (heq : finalize (foldAll Γm μ w) = v) (hne : finalize (foldAll Γm μ (w ++ [e])) ≠ v) :
    ¬ Monotone (denote (Term.checkedMoving (Γm := Γm) μ finalize v)) := by
  intro hmono
  have h0 : denote (Term.checkedMoving (Γm := Γm) μ finalize v) w ξ := heq
  exact hne (hmono w (w ++ [e]) ξ h0 ⟨[e], rfl⟩)

/-- Row 6's ¬M half, the identical proof (`denote` unfolds `uncheckedMoving` to the
    same shape as `checkedMoving`, differing only in the tag). -/
theorem uncheckedMoving_not_monotone_of_separating {M V : Type} (Γm : FoldMonoid M)
    (μ : Entry → M) (finalize : M → V) (v : V) (w : Record) (e : Entry) (ξ : Context)
    (heq : finalize (foldAll Γm μ w) = v) (hne : finalize (foldAll Γm μ (w ++ [e])) ≠ v) :
    ¬ Monotone (denote (Term.uncheckedMoving (Γm := Γm) μ finalize v)) := by
  intro hmono
  have h0 : denote (Term.uncheckedMoving (Γm := Γm) μ finalize v) w ξ := heq
  exact hne (hmono w (w ++ [e]) ξ h0 ⟨[e], rfl⟩)

/-! ### Row 2 / Row 5 — world-measure terms

Row 2's window is fixed, so it is `Monotone` unconditionally — `rangeClaim_monotone`'s
own proof, transported to the ξ-fixed measure `fun e => μ e ξ` (no new induction) —
and fails `Determined` only given a separating context pair. Row 5's window moves, so
it fails *both* axes, each given its own separating witness. -/

theorem worldFixed_monotone {M V : Type} (Γm : FoldMonoid M)
    (μ : Entry → Context → M) (finalize : M → V) (a b : Nat) (v : V) :
    Monotone (denote (Term.worldFixed (Γm := Γm) μ finalize a b v)) := by
  intro w w' ξ hφ hext
  exact rangeClaim_monotone Γm (fun e => μ e ξ) finalize a b v w w' ξ hφ hext

/-- **Row 2, the ¬D half, honestly.** A `worldFixed` term fails `Determined` given a
    *separating context pair* at some record `w`: two contexts whose ξ-fixed measures
    disagree on whether the claim holds at `w`. A `μ` that ignores `ξ` entirely makes
    `worldFixed` `Determined`, contradicting Row 2's own tag — exactly the gap the
    section doc names, so this hypothesis cannot be dropped. -/
theorem worldFixed_not_determined_of_separating {M V : Type} (Γm : FoldMonoid M)
    (μ : Entry → Context → M) (finalize : M → V) (a b : Nat) (v : V)
    (w : Record) (ξ₁ ξ₂ : Context)
    (hsep : ¬ (b ≤ w.length ∧ finalize (rangeFold Γm (fun e => μ e ξ₁) w a b) = v ↔
               b ≤ w.length ∧ finalize (rangeFold Γm (fun e => μ e ξ₂) w a b) = v)) :
    ¬ Determined (denote (Term.worldFixed (Γm := Γm) μ finalize a b v)) :=
  fun hdet => hsep (hdet w ξ₁ ξ₂)

/-- Row 5 fails `Determined` by the identical argument, at the moving-window
    denotation (no `b ≤ w.length` conjunct to carry). -/
theorem worldMoving_not_determined_of_separating {M V : Type} (Γm : FoldMonoid M)
    (μ : Entry → Context → M) (finalize : M → V) (v : V)
    (w : Record) (ξ₁ ξ₂ : Context)
    (hsep : ¬ (finalize (foldAll Γm (fun e => μ e ξ₁) w) = v ↔
               finalize (foldAll Γm (fun e => μ e ξ₂) w) = v)) :
    ¬ Determined (denote (Term.worldMoving (Γm := Γm) μ finalize v)) :=
  fun hdet => hsep (hdet w ξ₁ ξ₂)

/-- **Row 5, the ¬M half, honestly.** Row 5's window is moving, so — unlike Row 2 —
    it also fails `Monotone`, given a separating entry at a *fixed* context: the same
    shape as `checkedMoving_not_monotone_of_separating`, transported to the ξ-fixed
    measure. -/
theorem worldMoving_not_monotone_of_separating {M V : Type} (Γm : FoldMonoid M)
    (μ : Entry → Context → M) (finalize : M → V) (v : V)
    (w : Record) (e : Entry) (ξ : Context)
    (heq : finalize (foldAll Γm (fun e' => μ e' ξ) w) = v)
    (hne : finalize (foldAll Γm (fun e' => μ e' ξ) (w ++ [e])) ≠ v) :
    ¬ Monotone (denote (Term.worldMoving (Γm := Γm) μ finalize v)) := by
  intro hmono
  have h0 : denote (Term.worldMoving (Γm := Γm) μ finalize v) w ξ := heq
  exact hne (hmono w (w ++ [e]) ξ h0 ⟨[e], rfl⟩)

/-! ## The mode-vector ↔ inhabited-cell bijection -/

/-- The six inhabited cells, named to match `Witness.Cells`' six rows in the same
    order. Not eight: see the module doc and `Term`'s own doc comment for why a
    world-read/checked combination has no representative to map from. -/
inductive Cell where
  | row1 | row2 | row3 | row4 | row5 | row6
  deriving DecidableEq, Repr

/-- **Deliverable 4, the term-to-cell half.** The mode a term carries, read off
    its constructor — total by construction, and definitional in the sense the
    dispatch anticipated ("close to definitional once (1) is fixed"): every case
    is a one-line tag, no proof obligation. -/
def Term.cell {M V : Type} {Γm : FoldMonoid M} : @Term M Γm V → Cell
  | .checkedFixed .. => .row1
  | .worldFixed .. => .row2
  | .checkedMoving .. => .row3
  | .uncheckedFixed .. => .row4
  | .worldMoving .. => .row5
  | .uncheckedMoving .. => .row6

/-- **Deliverable 4, generativity.** Every one of the six inhabited cells is
    realized by some term — "terms surject onto vectors" (`grammar-syntax.md`
    §2) — made concrete by the trivial witnessing terms (`μ` constant at the
    monoid's own unit, `finalize` constant at a supplied `v₀`). Together with
    `Term.cell`'s totality and `Cell`'s six named constructors matching
    `Witness.Cells`' six rows one-for-one, this is the bijection: `Cell` (six
    inhabitants) is exactly the image of `Term.cell`, and no eighth or seventh
    class exists on either side to quotient away. -/
theorem Term.cell_surjective {M V : Type} (Γm : FoldMonoid M) (v₀ : V) :
    ∀ c : Cell, ∃ t : @Term M Γm V, t.cell = c
  | .row1 => ⟨.checkedFixed (fun _ => Γm.e) (fun _ => v₀) 0 0 v₀, rfl⟩
  | .row2 => ⟨.worldFixed (fun _ _ => Γm.e) (fun _ => v₀) 0 0 v₀, rfl⟩
  | .row3 => ⟨.checkedMoving (fun _ => Γm.e) (fun _ => v₀) v₀, rfl⟩
  | .row4 => ⟨.uncheckedFixed (fun _ => Γm.e) (fun _ => v₀) 0 0 v₀, rfl⟩
  | .row5 => ⟨.worldMoving (fun _ _ => Γm.e) (fun _ => v₀) v₀, rfl⟩
  | .row6 => ⟨.uncheckedMoving (fun _ => Γm.e) (fun _ => v₀) v₀, rfl⟩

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
def Cell.positiveSignature : Cell → Claim → Prop
  | .row1 => fun φ => Determined φ ∧ Monotone φ
  | .row2 => fun φ => Monotone φ
  | .row3 => fun φ => Determined φ
  | .row4 => fun φ => Determined φ ∧ Monotone φ
  | .row5 => fun _ => True
  | .row6 => fun φ => Determined φ

/-- **Deliverable 2, the positive half, assembled.** Every term's denotation
    satisfies the positive signature its own tag names — proved by cases on `t`,
    each case discharged by a SOUNDNESS-section lemma (or, for Rows 1/4, directly by
    `rangeClaim`'s own theorems, as `checkedFixed_sound`/`uncheckedFixed_also_sound`
    already establish). No new proof content: this is (1) assembled, as the
    dispatch asked. -/
theorem term_cell_positive_sound {M V : Type} {Γm : FoldMonoid M} (t : @Term M Γm V) :
    Cell.positiveSignature t.cell (denote t) := by
  cases t with
  | checkedFixed μ finalize a b v =>
      exact ⟨rangeClaim_determined Γm μ finalize a b v, rangeClaim_monotone Γm μ finalize a b v⟩
  | uncheckedFixed μ finalize a b v =>
      exact ⟨rangeClaim_determined Γm μ finalize a b v, rangeClaim_monotone Γm μ finalize a b v⟩
  | checkedMoving μ finalize v => exact checkedMoving_determined Γm μ finalize v
  | uncheckedMoving μ finalize v => exact uncheckedMoving_determined Γm μ finalize v
  | worldFixed μ finalize a b v => exact worldFixed_monotone Γm μ finalize a b v
  | worldMoving _ _ _ => trivial

/-! ## GENERATIVE, FORWARD — every term denotes a fold over the record

Two readings of "denotes a fold over the record" are possible, and they are **not**
equivalent for a world-measure term — this divergence is the finding the dispatch
asked to be reported rather than papered over:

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

/-- **Deliverable 3, the weak/context-indexed reading, assembled over the term
    structure.** At every fixed context `ξ`, a term's denotation restricted to `w`
    is exactly a fold: the `b`-bounded prefix fold for the two fixed-window row
    families (checked/unchecked-fixed, world-fixed) or the whole-record fold for the
    two moving-window families. Each case is `denote`'s own defining equation
    (`rfl`/`Iff.rfl`) — no new fold lemma, exactly as the module doc promises. -/
theorem denote_isFold {M V : Type} {Γm : FoldMonoid M} (t : @Term M Γm V) (ξ : Context) :
    (∃ (μ' : Entry → M) (finalize' : M → V) (a b : Nat) (v' : V),
        ∀ w, denote t w ξ ↔ b ≤ w.length ∧ finalize' (rangeFold Γm μ' w a b) = v') ∨
    (∃ (μ' : Entry → M) (finalize' : M → V) (v' : V),
        ∀ w, denote t w ξ ↔ finalize' (foldAll Γm μ' w) = v') := by
  cases t with
  | checkedFixed μ finalize a b v => exact Or.inl ⟨μ, finalize, a, b, v, fun _ => Iff.rfl⟩
  | uncheckedFixed μ finalize a b v => exact Or.inl ⟨μ, finalize, a, b, v, fun _ => Iff.rfl⟩
  | checkedMoving μ finalize v => exact Or.inr ⟨μ, finalize, v, fun _ => Iff.rfl⟩
  | uncheckedMoving μ finalize v => exact Or.inr ⟨μ, finalize, v, fun _ => Iff.rfl⟩
  | worldFixed μ finalize a b v =>
      exact Or.inl ⟨fun e => μ e ξ, finalize, a, b, v, fun _ => Iff.rfl⟩
  | worldMoving μ finalize v => exact Or.inr ⟨fun e => μ e ξ, finalize, v, fun _ => Iff.rfl⟩

/-- **Deliverable 3, the strong reading refuted for Row 2.** No single,
    context-independent `(μ', finalize', a', b', v')` can represent a `worldFixed`
    term's denotation at *every* context at once, given a separating context pair:
    such a representation would make the term `Determined` (a fold over `w` alone
    never mentions `ξ`), contradicting `worldFixed_not_determined_of_separating`. -/
theorem worldFixed_no_uniform_fold {M V : Type} (Γm : FoldMonoid M)
    (μ : Entry → Context → M) (finalize : M → V) (a b : Nat) (v : V)
    (w : Record) (ξ₁ ξ₂ : Context)
    (hsep : ¬ (b ≤ w.length ∧ finalize (rangeFold Γm (fun e => μ e ξ₁) w a b) = v ↔
               b ≤ w.length ∧ finalize (rangeFold Γm (fun e => μ e ξ₂) w a b) = v)) :
    ¬ ∃ (μ' : Entry → M) (finalize' : M → V) (a' b' : Nat) (v' : V), ∀ w' ξ,
        denote (Term.worldFixed (Γm := Γm) μ finalize a b v) w' ξ
          ↔ b' ≤ w'.length ∧ finalize' (rangeFold Γm μ' w' a' b') = v' := by
  rintro ⟨μ', finalize', a', b', v', hrep⟩
  have hdet : Determined (denote (Term.worldFixed (Γm := Γm) μ finalize a b v)) :=
    fun w' ξ ξ' => (hrep w' ξ).trans (hrep w' ξ').symm
  exact worldFixed_not_determined_of_separating Γm μ finalize a b v w ξ₁ ξ₂ hsep hdet

/-- Row 5's analogue: no context-independent whole-record fold represents a
    `worldMoving` term's denotation, given a separating context pair. -/
theorem worldMoving_no_uniform_fold {M V : Type} (Γm : FoldMonoid M)
    (μ : Entry → Context → M) (finalize : M → V) (v : V)
    (w : Record) (ξ₁ ξ₂ : Context)
    (hsep : ¬ (finalize (foldAll Γm (fun e => μ e ξ₁) w) = v ↔
               finalize (foldAll Γm (fun e => μ e ξ₂) w) = v)) :
    ¬ ∃ (μ' : Entry → M) (finalize' : M → V) (v' : V), ∀ w' ξ,
        denote (Term.worldMoving (Γm := Γm) μ finalize v) w' ξ
          ↔ finalize' (foldAll Γm μ' w') = v' := by
  rintro ⟨μ', finalize', v', hrep⟩
  have hdet : Determined (denote (Term.worldMoving (Γm := Γm) μ finalize v)) :=
    fun w' ξ ξ' => (hrep w' ξ).trans (hrep w' ξ').symm
  exact worldMoving_not_determined_of_separating Γm μ finalize v w ξ₁ ξ₂ hsep hdet

end Grammar
end Witness
