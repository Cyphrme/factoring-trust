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

`Instance.QueryProof.queryClaim`/`foldAll`/`prefixFold` and their three theorems
(`_determined`, `_monotone`, `_hnp`) plus `queryClaim_enduring_exists` are the
"base case [...] already proved" the dispatch names — `denote` below unfolds to
`queryClaim` verbatim on the fixed-window, record-read cases, so their
`Determined`/`Monotone`/enduring-scheme facts transport with no new induction.
The moving-window cases reuse `foldAll` directly (no truncation, matching
`movingAbsenceClaim`'s own shape); the world-read cases reuse `foldAll`/
`prefixFold` at the measure `fun e => μ e ξ`, holding `ξ` fixed for one fold —
again no new fold lemma. This file adds no `induction` beyond what
`Instance.QueryProof` already carries.

## Where this disagrees with `grammar-syntax.md`'s own syntax, and why

The design record's range is general, `ρ ::= [a,b) | [a,now)` — a lower bound
`a` as well as an upper one. `Term`'s fixed window is `[0, b)` only, exactly
`queryClaim`'s own shape, with no `a`. This is a genuine narrowing, reported
rather than silently chosen: generalizing to `[a,b)` is routine (`(w.drop
a).take (b - a)`) but was **not attempted**, because doing so would require
re-deriving `Determined`/`Monotone`/`queryClaim_enduring_exists` for the
generalized shape rather than reusing them verbatim — exactly the "base case
already proved" instruction warns against. If a future node needs `[a,b)`
generality, it is a `Instance.QueryProof` extension (a new `prefixFold`
variant with its own monotonicity lemma), not a `Term` change.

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

    - `checkedFixed`/`uncheckedFixed` — record measure, fixed window `[0, b)`;
      differ only in the declared checker tag (Row 1 / Row 4).
    - `checkedMoving`/`uncheckedMoving` — record measure, moving window
      `[0, now)` (Row 3 / Row 6).
    - `worldFixed`/`worldMoving` — world measure (`Entry → Context → M`,
      curried in place of the design's `E × Ξ → M`), fixed / moving window
      (Row 2 / Row 5); no checked/unchecked split, since the checker coordinate
      is not free here at all. -/
inductive Term {M : Type} (Γm : FoldMonoid M) {V : Type} : Type where
  /-- Row 1 — the verifiable cell. -/
  | checkedFixed (μ : Entry → M) (finalize : M → V) (b : Nat) (v : V) : Term Γm
  /-- Row 3 — "trust the liveness-holder." -/
  | checkedMoving (μ : Entry → M) (finalize : M → V) (v : V) : Term Γm
  /-- Row 4 — "trust the voucher." -/
  | uncheckedFixed (μ : Entry → M) (finalize : M → V) (b : Nat) (v : V) : Term Γm
  /-- Row 6 — the voucher, restated on staleness. -/
  | uncheckedMoving (μ : Entry → M) (finalize : M → V) (v : V) : Term Γm
  /-- Row 2 — "trust the witness-of-history," fixed window. -/
  | worldFixed (μ : Entry → Context → M) (finalize : M → V) (b : Nat) (v : V) : Term Γm
  /-- Row 5 — witness-of-history, moving window. -/
  | worldMoving (μ : Entry → Context → M) (finalize : M → V) (v : V) : Term Γm

/-! ## The denotation `⟦·⟧` -/

/-- `⟦·⟧` — a term's denotation, folding over the record (and, for a world-read
    term, over the record at a fixed ambient context) via `Instance.QueryProof`'s
    own fold directly. `checkedFixed`/`uncheckedFixed` unfold to `queryClaim`
    verbatim, on purpose: it is what lets `checkedFixed_sound` below reuse
    `queryClaim_enduring_exists` with no rewriting. -/
def denote {M V : Type} {Γm : FoldMonoid M} : @Term M Γm V → Claim
  | .checkedFixed μ finalize b v => queryClaim Γm μ finalize b v
  | .uncheckedFixed μ finalize b v => queryClaim Γm μ finalize b v
  | .checkedMoving μ finalize v => fun w _ => finalize (foldAll Γm μ w) = v
  | .uncheckedMoving μ finalize v => fun w _ => finalize (foldAll Γm μ w) = v
  | .worldFixed μ finalize b v =>
      fun w ξ => b ≤ w.length ∧ finalize (prefixFold Γm (fun e => μ e ξ) w b) = v
  | .worldMoving μ finalize v =>
      fun w ξ => finalize (foldAll Γm (fun e => μ e ξ) w) = v

/-! ## SOUNDNESS — Row 1's declared modes are honest -/

/-- **SOUNDNESS (deliverable 3).** A term tagged `checkedFixed` (Row 1) denotes a
    claim that is `Determined` and `Monotone`, and — `NPMembership` being
    trivially satisfiable at the oracle stratum this Mathlib-free package works
    at (`npMembership_trivial`, consumed inside `queryClaim_enduring_exists`) —
    admits an enduring-sound scheme over *any* commitment. `denote` unfolds a
    `checkedFixed` term to `queryClaim` by definition (see `denote` above), so
    this is `Instance.QueryProof.queryClaim_{determined,monotone,enduring_exists}`
    applied at the term's own fields — no new induction, exactly "the general
    statement over the term structure" the already-proved base case licenses. -/
theorem checkedFixed_sound {M V Comm : Type} (Γm : FoldMonoid M) (Γ : Commitment Comm)
    (μ : Entry → M) (finalize : M → V) (b : Nat) (v : V) :
    Determined (denote (Term.checkedFixed (Γm := Γm) μ finalize b v)) ∧
      Monotone (denote (Term.checkedFixed (Γm := Γm) μ finalize b v)) ∧
      ∃ S : Scheme Γ (denote (Term.checkedFixed (Γm := Γm) μ finalize b v)), EnduringSound S :=
  ⟨queryClaim_determined Γm μ finalize b v, queryClaim_monotone Γm μ finalize b v,
    queryClaim_enduring_exists Γm μ finalize Γ b v⟩

/-- **Caveat, not a contradiction of the settled shape.** At this Mathlib-free,
    oracle-stratum package, `uncheckedFixed` (Row 4) reaches the *identical*
    conclusion, by the identical proof: `queryClaim_determined`/`_monotone`
    never inspect a "checked" intent at all, and `queryClaim_enduring_exists`
    needs only `NPMembership`, trivially available for every predicate here
    (`EonEalm.npMembership_trivial`). This mechanizes, rather than contradicts,
    `grammar-syntax.md` §2's own caveat — "the grammar cannot detect a lie about
    computability; it makes the lie checkable" — and it is exactly why
    `checkedFixed_sound` is stated about the `checkedFixed` tag specifically and
    never claimed as "Row 1 is the only tag reaching this conclusion." The
    checker tag becomes load-bearing only once a genuine, non-trivial checker
    replaces `npMembership_trivial` at a computable stratum — `Effective/`,
    outside this Mathlib-free package by construction (`AGENTS.md`). -/
theorem uncheckedFixed_also_sound {M V Comm : Type} (Γm : FoldMonoid M) (Γ : Commitment Comm)
    (μ : Entry → M) (finalize : M → V) (b : Nat) (v : V) :
    Determined (denote (Term.uncheckedFixed (Γm := Γm) μ finalize b v)) ∧
      Monotone (denote (Term.uncheckedFixed (Γm := Γm) μ finalize b v)) ∧
      ∃ S : Scheme Γ (denote (Term.uncheckedFixed (Γm := Γm) μ finalize b v)), EnduringSound S :=
  ⟨queryClaim_determined Γm μ finalize b v, queryClaim_monotone Γm μ finalize b v,
    queryClaim_enduring_exists Γm μ finalize Γ b v⟩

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
  | .row1 => ⟨.checkedFixed (fun _ => Γm.e) (fun _ => v₀) 0 v₀, rfl⟩
  | .row2 => ⟨.worldFixed (fun _ _ => Γm.e) (fun _ => v₀) 0 v₀, rfl⟩
  | .row3 => ⟨.checkedMoving (fun _ => Γm.e) (fun _ => v₀) v₀, rfl⟩
  | .row4 => ⟨.uncheckedFixed (fun _ => Γm.e) (fun _ => v₀) 0 v₀, rfl⟩
  | .row5 => ⟨.worldMoving (fun _ _ => Γm.e) (fun _ => v₀) v₀, rfl⟩
  | .row6 => ⟨.uncheckedMoving (fun _ => Γm.e) (fun _ => v₀) v₀, rfl⟩

end Grammar
end Witness
