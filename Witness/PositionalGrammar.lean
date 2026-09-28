import Witness.Coverage
import Instance.Consistency

/-!
# Witness.PositionalGrammar — the query term language over positional summaries

`Witness.Grammar.Term` is the atomic query `⟨μ ; M ; f⟩ ρ` over a
`FoldMonoid`: one carrier `M`, a measure `Entry → M`, a finalizer `M → V`. The
class of claims the development is about was widened from position-free folds
to *positional* summaries (`Witness.Positional`: a carrier `M : Nat → Nat →
Type` indexed by the window's endpoints, composed only along adjacent
windows), so that a Certificate-Transparency-style consistency claim is a
member (`Instance.Consistency.compactPrefixClaim`). The term language was not
widened with it: no `Term` denotes a positional claim, and the adequacy
results of `Witness.Grammar`/`Witness.Coverage` cover the position-free
fragment of the class. This module is the term language over a
`PositionalMonoid`, with the flat grammar recovered as its one-object case.

## What `PositionalTerm` is

The same six rows, over a positional monoid: the measure is a
`PositionalMeasure` (an entry's summary *at its own position*, `M i (i + 1)`),
the finalizer answers at every window, `∀ {a b}, M a b → V`, and the
world-read rows carry a measure that also reads the ambient context,
`(i : Nat) → Entry → Context → M i (i + 1)`. The finalizer's shape is forced
rather than chosen: a moving-window term finalizes the summary of
`[a, now)`, whose end is the record's length and is not known when the term
is formed, so a finalizer typed at one window could not be applied. It is
also the shape `Instance.PositionalWindow.positionalWindowClaim` already
takes, which is what the fixed rows denote.

**Six constructors, not eight, still.** In `Witness.Grammar` the
`(world-read, checked)` pair has no constructor rather than a side condition
ruling it out: `EonEalm.determination_gate` forbids a snapshot-sound scheme
for any claim that is not record-determined, so "checked" is not a coordinate
a world-read term can honestly carry. That argument is about the
context axis alone — whether the denotation reads `ξ` — and the widening is
along the position axis alone — what type the summary of `[a, b)` has. The
two never meet: a positional world-read term reads `ξ` exactly as a flat one
does (`denote` fixes `ξ` and folds the record-measure claim at the
context-fixed measure), and its position-indexed carrier gives it no way to
avoid doing so. So the pair is excluded for the same reason, and by the same
device: it is not constructible.

## The denotation, and the windows that are windows

The fixed-window rows denote `positionalWindowClaim`: the summary of `[a, b)`
exists only under `a ≤ b ≤ w.length`, and both bounds are existential
witnesses in the claim. The moving-window rows denote `positionalMovingClaim`,
the same at `[a, now)`: the summary of `[a, w.length)` exists only under
`a ≤ w.length`. The flat grammar's `rangeFold`/`foldAll` have no such scope —
an inverted window `[a, b)` with `b < a` folds the empty slice to the unit,
and so does `[a, now)` with `w.length < a` (`List.drop` past the end is `[]`).
`Witness.Positional`'s stance ("Bounds-scoped, not total") is that a
positional monoid supplies no value for a window that is not one, and
`Instance.PositionalWindow.positionalWindowClaim_flat_iff` recovers the flat
window claim at exactly the scope where a window is a window. The
conservativity statements below inherit that scope, named `Ordered`, and
state the two sides of the boundary as well: on a non-window the positional
term denotes nothing (`denote_ofFlat_not_ordered`), and the flat term's
denotation reads no entry of the record
(`flatDenote_blind_of_not_ordered`) — it is the unit, finalized, and nothing
about `w` beyond its length.

## Conservativity — the flat grammar is the one-object case

`ofFlat` reads a `Witness.Grammar.Term` over `Γflat` as a `PositionalTerm`
over `Witness.Positional.flat Γflat`, measure and finalizer ignoring the
position. It preserves the row (`ofFlat_cell`, against
`Witness.Grammar.Cell`, reused rather than redeclared: the six rows are the
same six) and the denotation wherever the term's window is a window
(`denote_ofFlat`). `Witness.Coverage.coverage`, the flat backward generative
leg, comes back at `coverage_flat`, and the `example` after it checks the
statement recovered is the original's, binder for binder — **as** a
corollary of `coverage_moving`, not an independent construction.

The route exists because `coverage` and `coverage_moving` do not conclude an
existential. `Exists` lives in `Prop`: eliminating `∃ t, …` into another goal
returns an opaque bound variable, not the specific term the proof built —
proof irrelevance erases which witness discharged it, so nothing obtained by
destructuring it could be shown equal to an independently-built term (not a
missing tactic, the semantics of `Prop`-valued `Exists`). Both theorems
instead state their property of the *named* term the proof constructs — `PositionalTerm.checkedFixed`/`checkedMoving` at
`measureOf hh` — the same shape `adequacy_nominative`'s sources
(`Witness.Grammar.row1_witness_nondegenerate` and its five siblings) always
had, which is what let *their* witnesses route through `ofFlat` by `rfl` all
along. This is strictly stronger than the existential: a caller who only
wants "some term denotes this" recovers it in one line, `⟨_, coverage hhh ..⟩`,
but nothing downstream in this development needs that weaker form, so no
such corollary is declared.

`coverage_flat`'s proof takes that route. `coverage_moving` at
`flat Γm` over `hh := ofListHom h` names
`PositionalTerm.checkedMoving (measureOf (ofListHom h)) finalize 0 v`, which
takes the same shape `ofFlat` produces for
`Term.checkedMoving (fun e => h [e]) id 0 v`: the constructor and the
finalizer agree definitionally, through `ofFlat`'s and `denote`'s own
pattern-match equations, and the measures are identified by
`measureOf_ofListHom`, which is a propositional equality proved by
`funext` — hence the `rw` the proof performs, rather than a `rfl`. So
`denote_ofFlat`, at `a := 0`
where `Ordered` is `0 ≤ w.length` and hence unconditional, carries the
positional claim `coverage_moving` supplies back to the flat one;
`measureOf_ofListHom` identifies the measure it names with `fun e => h [e]`;
and unfolding `ofListHom` at the whole record (`slice_full`) collapses the
leftover `0 ≤ w.length` witness — always available — against `h w`. No
induction of its own: `Witness.Positional.foldAll_eq_of_isListHom`'s
induction lives inside `positionalFold_measureOf`, which `coverage_moving`
already discharges, and the proof still never cites
`Witness.Coverage.coverage`, the theorem being recovered.

## Adequacy, restated positionally — what each leg does and does not claim

**Coverage** (`coverage`, `coverage_moving`): every claim that is a local
positional homomorphism's window claim — `finalize (hh a b w) = v`, for `hh`
satisfying `Witness.Positional.IsLocalPositionalHom` and any finalizer — is
the denotation of the named term `checkedFixed`/`checkedMoving` at
`measureOf hh`, at a fixed window and at a moving one. The target class is
`IsLocalPositionalHom`, stated in `Witness.Positional` with no reference to
any term language, exactly as `Witness.Coverage.IsListHom` is for the flat
leg; the content is `Witness.Positional.isLocalHom_iff_fold`, which supplies
the term's measure (`measureOf hh`). Composed with
`Instance.PositionalWindow.positionalWindow_representation`, this says that
the query of any sound, complete, non-over-revealing window scheme is a
term's denotation. It does **not** claim that every `PositionalTerm` row is
reached this way — the world-read rows are not, since a `Summary` reads no
context — nor that `measureOf hh` names the only term whose denotation
agrees.

**Nominative** (`adequacy_nominative`): each of the six rows is realized by a
term whose denotation carries the full two-sided signature its tag names
(`Determined`/`Monotone` where the row asserts them, their negations where it
denies them), discharged from fold behaviour and not from which constructor
built the term. The witnesses are `Witness.Grammar.adequacy_nominative`'s own,
read through `ofFlat` — the leg is about the rows, which the widening does
not change, and it does **not** claim the witnesses read their position. That
the positional class is strictly wider is a separate fact about summaries,
`Witness.PositionalBoundary.parity_not_induced`, not a fact about rows.

## Context-blindness

`denote_context_blind_empty` and `no_term_denotes_context_claim` are the
flat grammar's facts of the same names, restated positionally: over the empty
record every window is empty, so no term's denotation reads the context
there, and no term denotes "the context is this one". The flat grammar's
`worldFixed_no_uniform_fold` needs no positional counterpart: that a
denotation representable without the context is determined is
`EonEalm.determined_iff_factors`, read at a term.

## The member

`Instance.Consistency.compactPrefixClaim` — the first `n` entries commit to
the compact summary `v` — is the denotation of a Row 1 term over
`Witness.PositionalBoundary.compactMonoid` with `compactMeasure` and the
peak-list finalizer (`compactPrefixClaim_denoted`), and so is the root claim a
Certificate Transparency verifier holds (`compactRootClaim_denoted`). Both
are definitional: the claim *is* `positionalWindowClaim` at `a := 0`, which
is what `denote` sends a `checkedFixed` term to. Row 1 is the tag because the
claim is determined, monotone, and carries a bounded scheme
(`Instance.Consistency.compactPrefixScheme`), which is the verifiable cell.

## Layering

This module imports `Instance.Consistency`, hence
`Instance.PositionalWindow`, from under `Witness`. `Instance.PositionalWindow`
already imports `Witness.Positional` — the one deliberate relaxation of the
`Witness`-over-`Instance` layering, recorded in its module doc — and the
denotation here has to land on that module's `positionalWindowClaim` and name
that module's member, so the import is the same relaxation read from the
other side. No cycle: nothing under `Instance` imports this module. Every
module reached is Mathlib-free, so `Witness` stays Mathlib-free.
-/

namespace Witness
namespace PositionalGrammar

open EonEalm
open Instance.QueryProof
open Instance.Window (Block)
open Instance.PositionalWindow (positionalWindowClaim compactFinalize)
open Witness.Positional
open Witness.PositionalBoundary (compactMonoid compactMeasure)
open Witness.Grammar (Term Cell)

variable {Entry Context : Type}

/-- A positional query term: the six rows of `Witness.Grammar.Term` over a
    positional monoid. The measure places an entry's summary at its own
    position; the finalizer answers at every window (see the module doc for
    why that shape is forced); the world-read rows' measure also reads the
    ambient context. There is no `(world-read, checked)` constructor, for the
    reason the module doc gives. -/
inductive PositionalTerm {M : Nat → Nat → Type} (Γm : PositionalMonoid M) {V : Type} : Type where
  /-- Row 1 — the verifiable cell, fixed window `[a, b)`. -/
  | checkedFixed (μ : PositionalMeasure M Entry) (finalize : ∀ {a b : Nat}, M a b → V)
      (a b : Nat) (v : V) : PositionalTerm Γm
  /-- Row 3 — record measure, moving window `[a, now)`. -/
  | checkedMoving (μ : PositionalMeasure M Entry) (finalize : ∀ {a b : Nat}, M a b → V)
      (a : Nat) (v : V) : PositionalTerm Γm
  /-- Row 4 — Row 1 without the declared checker. -/
  | uncheckedFixed (μ : PositionalMeasure M Entry) (finalize : ∀ {a b : Nat}, M a b → V)
      (a b : Nat) (v : V) : PositionalTerm Γm
  /-- Row 6 — Row 3 without the declared checker. -/
  | uncheckedMoving (μ : PositionalMeasure M Entry) (finalize : ∀ {a b : Nat}, M a b → V)
      (a : Nat) (v : V) : PositionalTerm Γm
  /-- Row 2 — world measure, fixed window `[a, b)`. -/
  | worldFixed (μ : (i : Nat) → Entry → Context → M i (i + 1))
      (finalize : ∀ {a b : Nat}, M a b → V) (a b : Nat) (v : V) : PositionalTerm Γm
  /-- Row 5 — world measure, moving window `[a, now)`. -/
  | worldMoving (μ : (i : Nat) → Entry → Context → M i (i + 1))
      (finalize : ∀ {a b : Nat}, M a b → V) (a : Nat) (v : V) : PositionalTerm Γm

variable {M : Nat → Nat → Type} (Γm : PositionalMonoid M) {V : Type}

/-- The moving-window claim `[a, now)`: the summary of `[a, w.length)`,
    finalized, equals `v` — and that window exists, `a ≤ w.length`. The bound
    is an existential witness, as both of `positionalWindowClaim`'s are: the
    fold has no value without it. Ignores `ξ` by construction. -/
def positionalMovingClaim (Context : Type) (μ : PositionalMeasure M Entry)
    (finalize : ∀ {a b : Nat}, M a b → V) (a : Nat) (v : V) : Claim Entry Context :=
  fun w _ => ∃ ha : a ≤ w.length, finalize (positionalFold Γm μ w a w.length ha (Nat.le_refl _)) = v

/-- `⟦·⟧` — a term's denotation. The fixed rows are `positionalWindowClaim`
    verbatim and the moving rows `positionalMovingClaim` verbatim, so that
    the theorems about those claims apply to a term's denotation with no
    rewriting; a world-read row fixes `ξ` and denotes the record-measure
    claim at the context-fixed measure `fun i e => μ i e ξ`. -/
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

/-- The row a term carries, read off its constructor — into
    `Witness.Grammar.Cell`, the same six rows. -/
def PositionalTerm.cell {M : Nat → Nat → Type} {V : Type} {Γm : PositionalMonoid M} :
    @PositionalTerm Entry Context M Γm V → Cell
  | .checkedFixed .. => .row1
  | .worldFixed .. => .row2
  | .checkedMoving .. => .row3
  | .uncheckedFixed .. => .row4
  | .worldMoving .. => .row5
  | .uncheckedMoving .. => .row6

/-! ## SOUNDNESS — Row 1's declared modes are honest -/

/-- **SOUNDNESS.** A `checkedFixed` term denotes a claim that is
    `Determined` and `Monotone` and admits an enduring-sound scheme over any
    commitment — `Witness.Grammar.checkedFixed_sound`, positionally. `denote`
    unfolds the term to `positionalWindowClaim`, so this is
    `Instance.PositionalWindow.positionalWindowClaim_determined`/`_monotone`
    and `EonEalm.endurance_construction` at `hasChecker_trivial`, the route
    the flat theorem takes through `rangeClaim`. -/
theorem checkedFixed_sound [Nonempty Context] {Comm : Type} (Γ : Commitment Entry Comm)
    (μ : PositionalMeasure M Entry) (finalize : ∀ {a b : Nat}, M a b → V) (a b : Nat) (v : V) :
    Determined (denote Context (PositionalTerm.checkedFixed (Γm := Γm) μ finalize a b v)) ∧
      Monotone (denote Context (PositionalTerm.checkedFixed (Γm := Γm) μ finalize a b v)) ∧
      ∃ S : Scheme Γ (denote Context (PositionalTerm.checkedFixed (Γm := Γm) μ finalize a b v)),
        EnduringSound S :=
  ⟨Instance.PositionalWindow.positionalWindowClaim_determined Γm Context μ finalize a b v,
    Instance.PositionalWindow.positionalWindowClaim_monotone Γm Context μ finalize a b v,
    endurance_construction Γ (denote Context (PositionalTerm.checkedFixed (Γm := Γm) μ finalize a b v))
      (Instance.PositionalWindow.positionalWindowClaim_determined Γm Context μ finalize a b v)
      (Instance.PositionalWindow.positionalWindowClaim_monotone Γm Context μ finalize a b v)
      (hasChecker_trivial _)⟩

/-! ## CONSERVATIVITY — the flat grammar is the one-object case -/

section Conservativity

variable {M' : Type} {Γflat : FoldMonoid M'}

/-- A flat term read as a positional term over `flat Γflat`: the measure
    ignores the position, the finalizer ignores the window. Every field is
    carried literally — an inverted window stays inverted, and
    `denote_ofFlat` says at which windows the two denotations agree. -/
def ofFlat : @Term Entry Context M' Γflat V → @PositionalTerm Entry Context (fun _ _ => M') (flat Γflat) V
  | .checkedFixed μ f a b v => .checkedFixed (fun _ e => μ e) (fun {_ _} x => f x) a b v
  | .checkedMoving μ f a v => .checkedMoving (fun _ e => μ e) (fun {_ _} x => f x) a v
  | .uncheckedFixed μ f a b v => .uncheckedFixed (fun _ e => μ e) (fun {_ _} x => f x) a b v
  | .uncheckedMoving μ f a v => .uncheckedMoving (fun _ e => μ e) (fun {_ _} x => f x) a v
  | .worldFixed μ f a b v => .worldFixed (fun _ e ξ => μ e ξ) (fun {_ _} x => f x) a b v
  | .worldMoving μ f a v => .worldMoving (fun _ e ξ => μ e ξ) (fun {_ _} x => f x) a v

/-- `ofFlat` preserves the row: the same constructor on both sides. -/
theorem ofFlat_cell (t : @Term Entry Context M' Γflat V) :
    (ofFlat t).cell = t.cell := by
  cases t <;> rfl

/-- A flat term's window, at the record `w`, is a window: `a ≤ b` for the
    fixed rows, `a ≤ w.length` for the moving rows `[a, now)`. Outside this
    the flat fold truncates to the unit and the positional summary does not
    exist — the scope at which the two grammars agree, and the only one at
    which agreement is a meaningful claim. -/
def Ordered : @Term Entry Context M' Γflat V → Record Entry → Prop
  | .checkedFixed _ _ a b _, _ => a ≤ b
  | .uncheckedFixed _ _ a b _, _ => a ≤ b
  | .worldFixed _ _ a b _, _ => a ≤ b
  | .checkedMoving _ _ a _, w => a ≤ w.length
  | .uncheckedMoving _ _ a _, w => a ≤ w.length
  | .worldMoving _ _ a _, w => a ≤ w.length

/-- Shared shape of `denote_ofFlat`'s three moving-row cases (`checkedMoving`,
    `uncheckedMoving`, `worldMoving`): each reduces to the same equivalence
    at whichever entry-measure `μ'` the row supplies (`μ` itself, or `fun e =>
    μ e ξ` for the world-read row), so the row-specific case bodies differ
    only in which measure they pass here. -/
private theorem denote_ofFlat_moving {μ' : Entry → M'} (f : M' → V) (a : Nat) (v : V)
    (w : Record Entry) (hord : a ≤ w.length) :
    (∃ ha : a ≤ w.length,
        f (positionalFold (flat Γflat) (fun _ e => μ' e) w a w.length ha (Nat.le_refl _)) = v)
      ↔ f (foldAll Γflat μ' (w.drop a)) = v := by
  have hslice : slice w a w.length = w.drop a := by simp [slice]
  have hstep : ∀ ha : a ≤ w.length,
      positionalFold (flat Γflat) (fun _ e => μ' e) w a w.length ha (Nat.le_refl _)
        = foldAll Γflat μ' (w.drop a) := by
    intro ha
    rw [positionalFold_flat, rangeFold_eq_foldAll_slice, hslice]
  constructor
  · rintro ⟨ha, heq⟩
    rw [← hstep ha]; exact heq
  · intro heq
    exact ⟨hord, by rw [hstep hord]; exact heq⟩

/-- **The flat grammar comes back.** Wherever a flat term's window is a
    window, its positional reading denotes the same claim. The fixed rows are
    `Instance.PositionalWindow.positionalWindowClaim_flat_iff` under
    `denote`'s two defining equations; the moving rows are the same argument
    at `[a, w.length)`, through `Witness.Positional.positionalFold_flat` and
    `slice w a w.length = w.drop a` (`denote_ofFlat_moving`, shared across the
    three moving rows). -/
theorem denote_ofFlat (t : @Term Entry Context M' Γflat V) (w : Record Entry) (ξ : Context)
    (hord : Ordered t w) :
    denote Context (ofFlat t) w ξ ↔ Witness.Grammar.denote Context t w ξ := by
  cases t with
  | checkedFixed μ f a b v =>
      exact Instance.PositionalWindow.positionalWindowClaim_flat_iff Γflat μ f hord v w ξ
  | uncheckedFixed μ f a b v =>
      exact Instance.PositionalWindow.positionalWindowClaim_flat_iff Γflat μ f hord v w ξ
  | worldFixed μ f a b v =>
      exact Instance.PositionalWindow.positionalWindowClaim_flat_iff Γflat (fun e => μ e ξ) f hord v w ξ
  | checkedMoving μ f a v => exact denote_ofFlat_moving f a v w hord
  | uncheckedMoving μ f a v => exact denote_ofFlat_moving f a v w hord
  | worldMoving μ f a v => exact denote_ofFlat_moving (μ' := fun e => μ e ξ) f a v w hord

private theorem denote_ofFlat_determined {t : @Term Entry Context M' Γflat V}
    (hdet : Determined (Witness.Grammar.denote Context t))
    (hordAll : ∀ w : Record Entry, Ordered t w) :
    Determined (denote Context (ofFlat t)) := by
  intro w ξ ξ'
  rw [denote_ofFlat t w ξ (hordAll w), denote_ofFlat t w ξ' (hordAll w)]
  exact hdet w ξ ξ'

private theorem denote_ofFlat_monotone {t : @Term Entry Context M' Γflat V}
    (hmono : Monotone (Witness.Grammar.denote Context t))
    (hordAll : ∀ w : Record Entry, Ordered t w) :
    Monotone (denote Context (ofFlat t)) := by
  intro w w' ξ hφ hext
  rw [denote_ofFlat t w ξ (hordAll w)] at hφ
  rw [denote_ofFlat t w' ξ (hordAll w')]
  exact hmono w w' ξ hφ hext

private theorem denote_ofFlat_not_determined {t : @Term Entry Context M' Γflat V}
    (hndet : ¬ Determined (Witness.Grammar.denote Context t))
    (hordAll : ∀ w : Record Entry, Ordered t w) :
    ¬ Determined (denote Context (ofFlat t)) := by
  intro hdet
  apply hndet
  intro w ξ ξ'
  have h1 := denote_ofFlat t w ξ (hordAll w)
  have h2 := denote_ofFlat t w ξ' (hordAll w)
  exact h1.symm.trans ((hdet w ξ ξ').trans h2)

private theorem denote_ofFlat_not_monotone {t : @Term Entry Context M' Γflat V}
    (hnmono : ¬ Monotone (Witness.Grammar.denote Context t))
    (hordAll : ∀ w : Record Entry, Ordered t w) :
    ¬ Monotone (denote Context (ofFlat t)) := by
  intro hmono
  apply hnmono
  intro w w' ξ hφ hext
  have hφ2 := (denote_ofFlat t w ξ (hordAll w)).mpr hφ
  have hφ2' := hmono w w' ξ hφ2 hext
  exact (denote_ofFlat t w' ξ (hordAll w')).mp hφ2'

/-- **The boundary, positional side.** On a non-window the positional
    reading denotes nothing: no bound witness exists. -/
theorem denote_ofFlat_not_ordered (t : @Term Entry Context M' Γflat V) (w : Record Entry)
    (ξ : Context) (hord : ¬ Ordered t w) :
    ¬ denote Context (ofFlat t) w ξ := by
  cases t with
  | checkedFixed μ f a b v => rintro ⟨hab, _, _⟩; exact hord hab
  | uncheckedFixed μ f a b v => rintro ⟨hab, _, _⟩; exact hord hab
  | worldFixed μ f a b v => rintro ⟨hab, _, _⟩; exact hord hab
  | checkedMoving μ f a v => rintro ⟨ha, _⟩; exact hord ha
  | uncheckedMoving μ f a v => rintro ⟨ha, _⟩; exact hord ha
  | worldMoving μ f a v => rintro ⟨ha, _⟩; exact hord ha

/-- Shared shape of `flatDenote_blind_of_not_ordered`'s three fixed-row cases
    (`checkedFixed`, `uncheckedFixed`, `worldFixed`): outside the window,
    `rangeFold` at either record folds to the unit, so the row-specific case
    bodies differ only in which entry-measure `μ'` they pass here. -/
private theorem flatDenote_blind_fixed {μ' : Entry → M'} (f : M' → V) (a b : Nat) (v : V)
    (w w' : Record Entry) (hord : ¬ a ≤ b) (hlen : w.length = w'.length) :
    (b ≤ w.length ∧ f (Witness.Grammar.rangeFold Γflat μ' w a b) = v)
      ↔ (b ≤ w'.length ∧ f (Witness.Grammar.rangeFold Γflat μ' w' a b) = v) := by
  have he : ∀ ww : Record Entry, Witness.Grammar.rangeFold Γflat μ' ww a b = Γflat.e := by
    intro ww
    show foldAll Γflat μ' ((ww.take b).drop a) = Γflat.e
    rw [List.drop_eq_nil_of_le (by rw [List.length_take]; omega), foldAll_nil]
  rw [he w, he w', hlen]

/-- Shared shape of `flatDenote_blind_of_not_ordered`'s three moving-row cases
    (`checkedMoving`, `uncheckedMoving`, `worldMoving`): outside the window,
    `foldAll` at either record's drop folds to the unit. -/
private theorem flatDenote_blind_moving {μ' : Entry → M'} (f : M' → V) (a : Nat) (v : V)
    (w w' : Record Entry) (hord : ¬ a ≤ w.length) (hlen : w.length = w'.length) :
    f (foldAll Γflat μ' (w.drop a)) = v ↔ f (foldAll Γflat μ' (w'.drop a)) = v := by
  have he : ∀ ww : Record Entry, ww.length < a → foldAll Γflat μ' (ww.drop a) = Γflat.e := by
    intro ww hww
    rw [List.drop_eq_nil_of_le (by omega), foldAll_nil]
  rw [he w (by omega), he w' (by omega)]

/-- **The boundary, flat side.** On a non-window the flat term reads no entry
    of the record: two records of the same length are indistinguishable to it.
    `rangeFold`/`foldAll` fold the empty slice there, so the denotation is the
    unit finalized, plus (for the fixed rows) `b ≤ w.length`, which the
    length fixes. This is what the flat grammar says where the positional one
    declines to speak, stated so that the difference between the two is a
    theorem and not a description (`flatDenote_blind_fixed`/`_moving`, shared
    across the three rows on each side). -/
theorem flatDenote_blind_of_not_ordered (t : @Term Entry Context M' Γflat V) (w w' : Record Entry)
    (ξ : Context) (hord : ¬ Ordered t w) (hlen : w.length = w'.length) :
    Witness.Grammar.denote Context t w ξ ↔ Witness.Grammar.denote Context t w' ξ := by
  cases t with
  | checkedFixed μ f a b v => exact flatDenote_blind_fixed f a b v w w' hord hlen
  | uncheckedFixed μ f a b v => exact flatDenote_blind_fixed f a b v w w' hord hlen
  | worldFixed μ f a b v => exact flatDenote_blind_fixed (μ' := fun e => μ e ξ) f a b v w w' hord hlen
  | checkedMoving μ f a v => exact flatDenote_blind_moving f a v w w' hord hlen
  | uncheckedMoving μ f a v => exact flatDenote_blind_moving f a v w w' hord hlen
  | worldMoving μ f a v => exact flatDenote_blind_moving (μ' := fun e => μ e ξ) f a v w w' hord hlen

end Conservativity

/-! ## CONTEXT-BLINDNESS — no term reads the context at the empty record

A world-read row folds a measure that reads the context, but over the empty
record every window is empty and its fold is the unit whatever the measure
(`Witness.Positional.positionalFold_nil`). So every term's denotation is
determined at the empty record, and no term denotes a claim that reads the
context there, such as "the context is this one". -/

/-- **Context-blind at the empty record.** Every term's denotation at the empty
    record is the same `Prop` in every context: the four record-measure rows
    never mention `ξ`, and the two world-read rows fold an empty window, whose
    summary no measure reaches. -/
theorem denote_context_blind_empty {M : Nat → Nat → Type} {Γm : PositionalMonoid M} {V : Type}
    (t : @PositionalTerm Entry Context M Γm V) (ξ ξ' : Context) :
    denote Context t [] ξ ↔ denote Context t [] ξ' := by
  cases t with
  | checkedFixed => exact Iff.rfl
  | uncheckedFixed => exact Iff.rfl
  | checkedMoving => exact Iff.rfl
  | uncheckedMoving => exact Iff.rfl
  | worldFixed μ finalize a b v =>
      show (∃ (hab : a ≤ b) (hb : b ≤ ([] : Record Entry).length),
              finalize (positionalFold Γm (fun i e => μ i e ξ) [] a b hab hb) = v) ↔
           (∃ (hab : a ≤ b) (hb : b ≤ ([] : Record Entry).length),
              finalize (positionalFold Γm (fun i e => μ i e ξ') [] a b hab hb) = v)
      constructor <;> rintro ⟨hab, hb, h⟩ <;> refine ⟨hab, hb, ?_⟩ <;>
        rw [positionalFold_nil] <;> exact h
  | worldMoving μ finalize a v =>
      show (∃ ha : a ≤ ([] : Record Entry).length,
              finalize (positionalFold Γm (fun i e => μ i e ξ) [] a _ ha (Nat.le_refl _)) = v) ↔
           (∃ ha : a ≤ ([] : Record Entry).length,
              finalize (positionalFold Γm (fun i e => μ i e ξ') [] a _ ha (Nat.le_refl _)) = v)
      constructor <;> rintro ⟨ha, h⟩ <;> refine ⟨ha, ?_⟩ <;>
        rw [positionalFold_nil] <;> exact h

/-- **No term expresses "the context is this one."** For a separating pair
    `ξ₁ ≠ ξ₂`, no term denotes `fun _ ξ => ξ = ξ₁`: that claim reads the context
    at the empty record, and no term's denotation does
    (`denote_context_blind_empty`). A statement about the term language's
    denotations, not about claims in general. -/
theorem no_term_denotes_context_claim {M : Nat → Nat → Type} {Γm : PositionalMonoid M} {V : Type}
    (ξ₁ ξ₂ : Context) (hne : ξ₁ ≠ ξ₂) :
    ¬ ∃ t : @PositionalTerm Entry Context M Γm V, denote Context t = fun _ ξ => ξ = ξ₁ := by
  rintro ⟨t, ht⟩
  have h := denote_context_blind_empty t ξ₁ ξ₂
  rw [ht] at h
  exact hne (h.mp rfl).symm

/-! ## COVERAGE — every local positional homomorphism's window claim is denoted -/

/-- **COVERAGE, fixed window.** For a local positional homomorphism `hh`, any
    finalizer, any window `[a, b)` and any value `v`, the claim "the window
    exists and `finalize (hh a b w) = v`" — stated with no reference to
    `PositionalTerm` — is the denotation of the *named* `checkedFixed` term at
    `measureOf hh`: not merely of *some* term, but of this one, so that a
    caller can go on to compute with it (`rfl`, `denote_ofFlat`, …) rather
    than eliminate an opaque bound variable. The content is
    `Witness.Positional.positionalFold_measureOf` (the forward half of
    `isLocalHom_iff_fold`), which is what identifies the term's fold with `hh`
    at every record and window. -/
theorem coverage {hh : Summary M Entry} (hhh : IsLocalPositionalHom Γm hh)
    (finalize : ∀ {a b : Nat}, M a b → V) (a b : Nat) (v : V) :
    ∀ (w : Record Entry) (ξ : Context),
      denote Context (PositionalTerm.checkedFixed (Γm := Γm) (measureOf hh) finalize a b v) w ξ
        ↔ ∃ (hab : a ≤ b) (hb : b ≤ w.length), finalize (hh a b w hab hb) = v := by
  intro w ξ
  show (∃ (hab : a ≤ b) (hb : b ≤ w.length),
      finalize (positionalFold Γm (measureOf hh) w a b hab hb) = v)
    ↔ ∃ (hab : a ≤ b) (hb : b ≤ w.length), finalize (hh a b w hab hb) = v
  refine exists_congr fun hab => exists_congr fun hb => ?_
  rw [positionalFold_measureOf Γm hhh w hab hb]

/-- **COVERAGE, moving window.** The same at `[a, now)`, and named the same
    way: the claim "`a ≤ w.length` and `finalize (hh a w.length w) = v`" is
    the denotation of the specific `checkedMoving` term at `measureOf hh` —
    not an existential witness, so `coverage_flat` below can build the flat
    grammar's own term, invoke this at `flat` over `ofListHom h`, and
    recognize the positional term it names as `ofFlat` of that flat term
    (`denote_ofFlat`), rather than being handed an opaque one it cannot
    relate to anything. This is the positional form of
    `Witness.Coverage.coverage`, whose `h : Record → M` is the whole-record
    summary `[0, now)`. -/
theorem coverage_moving {hh : Summary M Entry} (hhh : IsLocalPositionalHom Γm hh)
    (finalize : ∀ {a b : Nat}, M a b → V) (a : Nat) (v : V) :
    ∀ (w : Record Entry) (ξ : Context),
      denote Context (PositionalTerm.checkedMoving (Γm := Γm) (measureOf hh) finalize a v) w ξ
        ↔ ∃ ha : a ≤ w.length, finalize (hh a w.length w ha (Nat.le_refl _)) = v := by
  intro w ξ
  show (∃ ha : a ≤ w.length,
      finalize (positionalFold Γm (measureOf hh) w a w.length ha (Nat.le_refl _)) = v)
    ↔ ∃ ha : a ≤ w.length, finalize (hh a w.length w ha (Nat.le_refl _)) = v
  refine exists_congr fun ha => ?_
  rw [positionalFold_measureOf Γm hhh w ha (Nat.le_refl _)]

/-- **`Witness.Coverage.coverage`, recovered — through `coverage_moving`.**
    The flat coverage leg, binder for binder, *as* a corollary of
    `coverage_moving` (the module doc's "Conservativity" section) rather
    than an independent construction: `coverage_moving` names its
    witness term, `PositionalTerm.checkedMoving (measureOf hh) finalize a v`,
    so `flat Γm` over `hh := ofListHom h` names a term of the shape `ofFlat`
    builds from `Term.checkedMoving (fun e => h [e]) id 0 v`: constructor and
    finalizer agree definitionally (`ofFlat` and `denote` both unfold by
    pattern match) and the measures by `measureOf_ofListHom`, where an
    existential's witness would be opaque. The route: `coverage_moving`
    at `flat Γm` gives the positional claim; `denote_ofFlat` at `a := 0`
    (`Ordered` there is `0 ≤ w.length`, unconditional) brings it back to the
    flat one; `measureOf_ofListHom` identifies the measure `coverage_moving`
    supplies with `fun e => h [e]`; and unfolding `ofListHom` at the whole
    record (`slice_full`) collapses the leftover `0 ≤ w.length` witness, which
    is always available, against `h w`. No step cites
    `Witness.Coverage.coverage` or reproves the induction —
    `Witness.Positional.foldAll_eq_of_isListHom`, the induction itself, lives
    inside `positionalFold_measureOf`, which `coverage_moving` already
    discharges. The `example` below checks the statement is the original's. -/
theorem coverage_flat {M : Type} {h : Record Entry → M} (hh : Witness.Coverage.IsListHom h) (v : M) :
    ∃ (Γm : FoldMonoid M) (t : @Term Entry Context M Γm M),
      ∀ w (ξ : Context), Witness.Grammar.denote Context t w ξ ↔ h w = v := by
  obtain ⟨Γm, h0, happ⟩ := hh
  refine ⟨Γm, Term.checkedMoving (Γm := Γm) (fun e => h [e]) id 0 v, fun w ξ => ?_⟩
  have hloc : IsLocalPositionalHom (flat Γm) (ofListHom h) := ofListHom_isLocalHom Γm h h0 happ
  have hord : Ordered (Context := Context) (Term.checkedMoving (Γm := Γm) (fun e => h [e]) id 0 v) w :=
    Nat.zero_le _
  have hflat := (denote_ofFlat (Term.checkedMoving (Γm := Γm) (fun e => h [e]) id 0 v) w ξ hord).symm
  have hcov := coverage_moving (flat Γm) hloc (fun {_ _} (x : M) => x) 0 v w ξ
  rw [measureOf_ofListHom] at hcov
  refine hflat.trans (hcov.trans ?_)
  show (∃ _ : (0 : Nat) ≤ w.length, h (slice w 0 w.length) = v) ↔ h w = v
  rw [slice_full]
  exact ⟨fun ⟨_, heq⟩ => heq, fun heq => ⟨Nat.zero_le _, heq⟩⟩

/-- The recovered statement is the original's: an equation between two proofs
    typechecks only when their propositions agree, so this is a check on the
    *statement*, closed by proof irrelevance. -/
example : @Witness.Coverage.coverage = @Witness.PositionalGrammar.coverage_flat := rfl

/-! ## NOMINATIVE — every row is genuinely realized -/

/-- **NOMINATIVE.** Each of the six rows is realized by a term whose
    denotation carries the row's full two-sided signature, from fold
    behaviour: the witnesses of `Witness.Grammar.adequacy_nominative`, read
    through `ofFlat` (each term below is `ofFlat` of the flat witness, by
    `rfl`). Rows 1/4 embed the record into `listMonoid Entry` and read it back
    with `isEmpty`; rows 3/6 do the same at `[0, now)` and flip at the first
    appended entry; rows 2/5 read the ambient context into `listMonoid
    Context` and are separated by `hnt`. `e` is supplied, never manufactured:
    `Entry` carries no inhabitant. -/
theorem adequacy_nominative [Nonempty Context] (hnt : ∃ ξ ξ' : Context, ξ ≠ ξ') (e : Entry) :
    (PositionalTerm.cell (Context := Context) (PositionalTerm.checkedFixed (Γm := flat (listMonoid Entry))
          (fun _ e' => [e']) (fun {_ _} l => List.isEmpty l) 0 1 false) = .row1 ∧
        Determined (denote Context (PositionalTerm.checkedFixed (Γm := flat (listMonoid Entry))
          (fun _ e' => [e']) (fun {_ _} l => List.isEmpty l) 0 1 false)) ∧
        Monotone (denote Context (PositionalTerm.checkedFixed (Γm := flat (listMonoid Entry))
          (fun _ e' => [e']) (fun {_ _} l => List.isEmpty l) 0 1 false))) ∧
    (∃ ξ₁ : Context,
        PositionalTerm.cell (Context := Context) (PositionalTerm.worldFixed (Γm := flat (listMonoid Context))
            (fun _ (_ : Entry) ξ => [ξ]) (fun {_ _} l => l) 0 1 [ξ₁]) = .row2 ∧
        Monotone (denote Context (PositionalTerm.worldFixed (Γm := flat (listMonoid Context))
            (fun _ (_ : Entry) ξ => [ξ]) (fun {_ _} l => l) 0 1 [ξ₁])) ∧
        ¬ Determined (denote Context (PositionalTerm.worldFixed (Γm := flat (listMonoid Context))
            (fun _ (_ : Entry) ξ => [ξ]) (fun {_ _} l => l) 0 1 [ξ₁]))) ∧
    (PositionalTerm.cell (Context := Context) (PositionalTerm.checkedMoving (Γm := flat (listMonoid Entry))
          (fun _ e' => [e']) (fun {_ _} l => List.isEmpty l) 0 true) = .row3 ∧
        Determined (denote Context (PositionalTerm.checkedMoving (Γm := flat (listMonoid Entry))
          (fun _ e' => [e']) (fun {_ _} l => List.isEmpty l) 0 true)) ∧
        ¬ Monotone (denote Context (PositionalTerm.checkedMoving (Γm := flat (listMonoid Entry))
          (fun _ e' => [e']) (fun {_ _} l => List.isEmpty l) 0 true))) ∧
    (PositionalTerm.cell (Context := Context) (PositionalTerm.uncheckedFixed (Γm := flat (listMonoid Entry))
          (fun _ e' => [e']) (fun {_ _} l => List.isEmpty l) 0 1 false) = .row4 ∧
        Determined (denote Context (PositionalTerm.uncheckedFixed (Γm := flat (listMonoid Entry))
          (fun _ e' => [e']) (fun {_ _} l => List.isEmpty l) 0 1 false)) ∧
        Monotone (denote Context (PositionalTerm.uncheckedFixed (Γm := flat (listMonoid Entry))
          (fun _ e' => [e']) (fun {_ _} l => List.isEmpty l) 0 1 false))) ∧
    (∃ ξ₁ : Context,
        PositionalTerm.cell (Context := Context) (PositionalTerm.worldMoving (Γm := flat (listMonoid Context))
            (fun _ (_ : Entry) ξ => [ξ]) (fun {_ _} l => l) 0 [ξ₁]) = .row5 ∧
        ¬ Determined (denote Context (PositionalTerm.worldMoving (Γm := flat (listMonoid Context))
            (fun _ (_ : Entry) ξ => [ξ]) (fun {_ _} l => l) 0 [ξ₁])) ∧
        ¬ Monotone (denote Context (PositionalTerm.worldMoving (Γm := flat (listMonoid Context))
            (fun _ (_ : Entry) ξ => [ξ]) (fun {_ _} l => l) 0 [ξ₁]))) ∧
    (PositionalTerm.cell (Context := Context) (PositionalTerm.uncheckedMoving (Γm := flat (listMonoid Entry))
          (fun _ e' => [e']) (fun {_ _} l => List.isEmpty l) 0 true) = .row6 ∧
        Determined (denote Context (PositionalTerm.uncheckedMoving (Γm := flat (listMonoid Entry))
          (fun _ e' => [e']) (fun {_ _} l => List.isEmpty l) 0 true)) ∧
        ¬ Monotone (denote Context (PositionalTerm.uncheckedMoving (Γm := flat (listMonoid Entry))
          (fun _ e' => [e']) (fun {_ _} l => List.isEmpty l) 0 true))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨hcell, hdet, hmono⟩ := Witness.Grammar.row1_witness_nondegenerate (Context := Context)
    exact ⟨rfl, denote_ofFlat_determined hdet (fun w => Nat.zero_le _),
      denote_ofFlat_monotone hmono (fun w => Nat.zero_le _)⟩
  · obtain ⟨ξ₁, hcell, hmono, hndet⟩ :=
      Witness.Grammar.row2_witness_nondegenerate (Context := Context) hnt e
    exact ⟨ξ₁, rfl, denote_ofFlat_monotone hmono (fun w => Nat.zero_le _),
      denote_ofFlat_not_determined hndet (fun w => Nat.zero_le _)⟩
  · obtain ⟨hcell, hdet, hnmono⟩ := Witness.Grammar.row3_witness_nondegenerate (Context := Context) e
    exact ⟨rfl, denote_ofFlat_determined hdet (fun w => Nat.zero_le _),
      denote_ofFlat_not_monotone hnmono (fun w => Nat.zero_le _)⟩
  · obtain ⟨hcell, hdet, hmono⟩ := Witness.Grammar.row4_witness_nondegenerate (Context := Context)
    exact ⟨rfl, denote_ofFlat_determined hdet (fun w => Nat.zero_le _),
      denote_ofFlat_monotone hmono (fun w => Nat.zero_le _)⟩
  · obtain ⟨ξ₁, hcell, hndet, hnmono⟩ :=
      Witness.Grammar.row5_witness_nondegenerate (Context := Context) hnt e
    exact ⟨ξ₁, rfl, denote_ofFlat_not_determined hndet (fun w => Nat.zero_le _),
      denote_ofFlat_not_monotone hnmono (fun w => Nat.zero_le _)⟩
  · obtain ⟨hcell, hdet, hnmono⟩ := Witness.Grammar.row6_witness_nondegenerate (Context := Context) e
    exact ⟨rfl, denote_ofFlat_determined hdet (fun w => Nat.zero_le _),
      denote_ofFlat_not_monotone hnmono (fun w => Nat.zero_le _)⟩

/-! ## THE MEMBER — the consistency claim is a Row 1 term's denotation -/

/-- **The consistency claim is denoted.** `compactPrefixClaim` — the first
    `n` entries commit to the compact summary `v` — is the denotation of the
    `checkedFixed` term over `compactMonoid comb` at `compactMeasure leafOf`,
    finalized to the peak list, window `[0, n)`. Definitional: the claim is
    `positionalWindowClaim` at `a := 0` by its own definition, and `denote`
    sends a `checkedFixed` term to `positionalWindowClaim` by its own. -/
theorem compactPrefixClaim_denoted {Dg : Type} (comb : Dg → Dg → Dg) (leafOf : Entry → Dg)
    (n : Nat) (v : List (Block × Dg)) :
    Instance.Consistency.compactPrefixClaim Context comb leafOf n v
      = denote Context (PositionalTerm.checkedFixed (Γm := compactMonoid comb)
          (compactMeasure leafOf) compactFinalize 0 n v) :=
  rfl

/-- **The root claim is denoted.** The same term at the root finalizer
    `Instance.Consistency.compactRoot` — the single digest a Certificate
    Transparency verifier holds — denotes `compactRootClaim`. -/
theorem compactRootClaim_denoted {Dg : Type} (comb : Dg → Dg → Dg) (emptyRoot : Dg)
    (leafOf : Entry → Dg) (n : Nat) (r : Dg) :
    Instance.Consistency.compactRootClaim Context comb emptyRoot leafOf n r
      = denote Context (PositionalTerm.checkedFixed (Γm := compactMonoid comb)
          (compactMeasure leafOf) (Instance.Consistency.compactRoot comb emptyRoot) 0 n r) :=
  rfl

end PositionalGrammar
end Witness
