import Log.Positional
import Log.Consistency

/-!
# Log.PositionalGrammar — the query term language

A query term is the atomic query `⟨μ ; M ; f⟩ ρ` over a positional monoid
(`Log.Positional`): a carrier `M : Nat → Nat → Type` indexed by the
window's endpoints, composed only along adjacent windows, so that a
Certificate-Transparency-style consistency claim is a member
(`Log.Consistency.compactPrefixClaim`). The connectives `∧`, `∨` and
`¬` are not constructors: they are `Prop`'s own, applied pointwise
(`Factoring.Claim.and`, `Claim.or`, `Claim.not`), and a compound's profile is
computed by part 3's rule (`Factoring.holdsG_and`, `holdsG_or`,
`holdsG_not`).

## What `PositionalTerm` is

The measure is a `PositionalMeasure` (an entry's summary at its own position,
`M i (i + 1)`); the finalizer answers at every window,
`∀ {a b}, M a b → V`; a world read's measure also reads the ambient context,
`(i : Nat) → Entry → Context → M i (i + 1)`. The finalizer's shape is forced
rather than chosen: a moving-window term finalizes the summary of
`[a, now)`, whose end is the record's length and is not known when the term
is formed, so a finalizer typed at one window could not be applied.

## A term's kind declares a profile

Each kind is three choices, and each choice declares one coordinate of the
cube (`PositionalTerm.profile`): reading the record declares determination,
a declared checker certifiability given the context, a fixed window
monotonicity. A world read reads the context, so it declares no
determination; it carries no declared checker yet, so it declares no
certifiability given the context either. The kinds are six: record reads in
four (checked or not, fixed or moving), world reads in two (fixed or
moving). That the declaration is honest is `Effective.PositionalHonest`'s:
the positive coordinates hold of every term's denotation, and a declared
checker is a proof obligation.

## The denotation, and the windows that are windows

The fixed-window kinds denote `positionalWindowClaim`: the summary of
`[a, b)` exists only under `a ≤ b ≤ w.length`, and both bounds are
existential witnesses in the claim. The moving-window kinds denote
`positionalMovingClaim`, the same at `[a, now)`: the summary of
`[a, w.length)` exists only under `a ≤ w.length`. A positional monoid
supplies no value for a window that is not one. Over a monoid that forgets
positions, a window claim is the fold of the window's slice
(`Log.PositionalWindow.positionalWindowClaim_flat_iff`,
`positionalMovingClaim_flat_iff`).

## Adequacy, and what each leg does and does not claim

**Coverage** (`coverage`, `coverage_moving`): every claim that is a local
positional homomorphism's window claim — `finalize (hh a b w) = v`, for `hh`
satisfying `Log.Positional.IsLocalPositionalHom` and any finalizer — is
the denotation of the named term `checkedFixed`/`checkedMoving` at
`measureOf hh`, at a fixed window and at a moving one. The target class is
stated in `Log.Positional` with no reference to any term language; the
content is `Log.Positional.isLocalHom_iff_fold`, which supplies the term's
measure. Both theorems name the term the proof constructs rather than
concluding an existential, so that a caller can compute with it; a caller
who wants only "some term denotes this" recovers it in one line. Composed
with `Log.PositionalBoundary.representation`, the query of any sound,
complete, non-over-revealing window scheme is a term's denotation. It does
**not** claim that every kind is reached this way — the world reads are not,
since a `Summary` reads no context.

**Nominative** (`adequacy_nominative`): each of the six kinds is realized by
a term whose denotation is determined, and monotone, exactly where its
kind's profile says, discharged from fold behaviour and not from which
constructor built the term: a constant measure sits in a kind by
constructor alone (`degenerate_determined_and_monotone`). It does **not** claim the witnesses read their
position: that the positional class is strictly wider than the flat one is
a fact about summaries (`Log.PositionalBoundary.peak_count_not_flat`).

## Context-blindness

Over the empty record every window is empty, so no term's denotation reads
the context there (`denote_context_blind_empty`), and no term denotes "the
context is this one" (`no_term_denotes_context_claim`). That a denotation
representable without the context is determined is
`Factoring.determined_iff_factors`, read at a term.

## The member

`Log.Consistency.compactPrefixClaim` — the first `n` entries commit to
the compact summary `v` — is the denotation of a checked fixed term over
`Log.PositionalBoundary.compactMonoid` with `compactMeasure` and the
peak-list finalizer (`compactPrefixClaim_denoted`), and so is the root claim
a Certificate Transparency verifier holds (`compactRootClaim_denoted`). Both
are definitional. The claim is determined, monotone, and carries a bounded
scheme (`Log.Consistency.compactPrefixScheme`).

## Layering

This module imports `Log.Consistency`, hence
`Log.PositionalWindow`, from under `Monimic`. `Log.PositionalWindow`
already imports `Log.Positional` — the one deliberate relaxation of the
`Monimic`-over-`Instance` layering, recorded in its module doc — and the
denotation here has to land on that module's `positionalWindowClaim` and name
that module's member, so the import is the same relaxation read from the
other side. No cycle: nothing under `Instance` imports this module. Every
module reached is Mathlib-free, so `Monimic` stays Mathlib-free.
-/

namespace Log
namespace PositionalGrammar

open Factoring
open Log.QueryProof
open Log.Window (Block)
open Log.PositionalWindow (positionalWindowClaim compactFinalize)
open Log.Positional
open Log (foldAll_singleton)
open Log.PositionalBoundary (compactMonoid compactMeasure)

variable {Entry Context : Type}

/-- A positional query term, of eight kinds: a record read or a world read,
    checked or not, over a fixed or a moving window. The measure places an
    entry's summary at its own position; the finalizer answers at every
    window (see the module doc for why that shape is forced); a world read's
    measure also reads the ambient context. -/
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
  /-- Unchecked world read, fixed window `[a, b)`. -/
  | worldFixed (μ : (i : Nat) → Entry → Context → M i (i + 1))
      (finalize : ∀ {a b : Nat}, M a b → V) (a b : Nat) (v : V) : PositionalTerm Γm
  /-- Unchecked world read, moving window `[a, now)`. -/
  | worldMoving (μ : (i : Nat) → Entry → Context → M i (i + 1))
      (finalize : ∀ {a b : Nat}, M a b → V) (a : Nat) (v : V) : PositionalTerm Γm
  /-- Checked world read, fixed window `[a, b)`. -/
  | checkedWorldFixed (μ : (i : Nat) → Entry → Context → M i (i + 1))
      (finalize : ∀ {a b : Nat}, M a b → V) (a b : Nat) (v : V) : PositionalTerm Γm
  /-- Checked world read, moving window `[a, now)`. -/
  | checkedWorldMoving (μ : (i : Nat) → Entry → Context → M i (i + 1))
      (finalize : ∀ {a b : Nat}, M a b → V) (a : Nat) (v : V) : PositionalTerm Γm

variable {M : Nat → Nat → Type} (Γm : PositionalMonoid M) {V : Type}

/-- The moving-window claim `[a, now)`: the summary of `[a, w.length)`,
    finalized, equals `v` — and that window exists, `a ≤ w.length`. The bound
    is an existential witness, as both of `positionalWindowClaim`'s are: the
    fold has no value without it. Ignores `ξ` by construction. -/
def positionalMovingClaim (Context : Type) (μ : PositionalMeasure M Entry)
    (finalize : ∀ {a b : Nat}, M a b → V) (a : Nat) (v : V) : Claim Entry Context :=
  fun w _ => ∃ ha : a ≤ w.length, finalize (positionalFold Γm μ w a w.length ha (Nat.le_refl _)) = v

/-- `⟦·⟧` — a term's denotation. The fixed kinds are `positionalWindowClaim`
    verbatim and the moving kinds `positionalMovingClaim` verbatim, so that
    the theorems about those claims apply to a term's denotation with no
    rewriting; a world read fixes `ξ` and denotes the record-measure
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
  | .checkedWorldFixed μ finalize a b v =>
      fun w ξ => positionalWindowClaim Γm Context (fun i e => μ i e ξ) finalize a b v w ξ
  | .checkedWorldMoving μ finalize a v =>
      fun w ξ => positionalMovingClaim Γm Context (fun i e => μ i e ξ) finalize a v w ξ

/-- The profile a term's kind declares, one bit per choice: a record read
    declares determination, a checked term certifiability given the context,
    a fixed window monotonicity. The eight kinds declare the eight
    profiles. -/
def PositionalTerm.profile {M : Nat → Nat → Type} {V : Type} {Γm : PositionalMonoid M} :
    @PositionalTerm Entry Context M Γm V → Profile
  | .checkedFixed .. => ⟨true, true, true⟩
  | .uncheckedFixed .. => ⟨true, false, true⟩
  | .checkedMoving .. => ⟨true, true, false⟩
  | .uncheckedMoving .. => ⟨true, false, false⟩
  | .worldFixed .. => ⟨false, false, true⟩
  | .worldMoving .. => ⟨false, false, false⟩
  | .checkedWorldFixed .. => ⟨false, true, true⟩
  | .checkedWorldMoving .. => ⟨false, true, false⟩

/-- The moving-window claim over a flat monoid, with a measure that ignores
    the position, is the fold of the record past `a`, wherever `a` is within
    the record. -/
theorem positionalMovingClaim_flat_iff {M' : Type} (Γflat : FoldMonoid M') (μ' : Entry → M')
    (f : M' → V) (a : Nat) (v : V) (w : Record Entry) (ξ : Context) :
    positionalMovingClaim (flat Γflat) Context (fun _ e => μ' e) (fun {_ _} x => f x) a v w ξ ↔
      a ≤ w.length ∧ f (foldAll Γflat μ' (w.drop a)) = v := by
  have hslice : slice w a w.length = w.drop a := by simp [slice]
  have hstep : ∀ ha : a ≤ w.length,
      positionalFold (flat Γflat) (fun _ e => μ' e) w a w.length ha (Nat.le_refl _)
        = foldAll Γflat μ' (w.drop a) := by
    intro ha
    rw [positionalFold_flat, rangeFold_eq_foldAll_slice, hslice]
  exact ⟨fun ⟨ha, heq⟩ => ⟨ha, hstep ha ▸ heq⟩, fun ⟨ha, heq⟩ => ⟨ha, (hstep ha).symm ▸ heq⟩⟩

/-! ## SOUNDNESS — a checked fixed term's claim is verifiable for good -/

/-- **SOUNDNESS.** A `checkedFixed` term denotes a claim that is
    `Determined` and `Monotone` and admits an enduring-sound scheme over any
    commitment, positionally. `denote`
    unfolds the term to `positionalWindowClaim`, so this is
    `Log.PositionalWindow.positionalWindowClaim_determined`/`_monotone`
    and `Log.endurance_construction`, the route `Log`'s
    `rangeClaim_enduring_exists` takes for the fixed window's fold. -/
theorem checkedFixed_sound {Comm : Type} (Γ : Factoring.Commitment (prefixGrowth Entry) Comm)
    (μ : PositionalMeasure M Entry) (finalize : ∀ {a b : Nat}, M a b → V) (a b : Nat) (v : V) :
    Factoring.Determined (denote Context (PositionalTerm.checkedFixed (Γm := Γm) μ finalize a b v)) ∧
      Factoring.Monotone (prefixGrowth Entry) (denote Context (PositionalTerm.checkedFixed (Γm := Γm) μ finalize a b v)) ∧
      Verifiable oracle () Γ.C (prefixGrowth Entry).grow
        (denote Context (PositionalTerm.checkedFixed (Γm := Γm) μ finalize a b v)) :=
  ⟨Log.PositionalWindow.positionalWindowClaim_determined Γm Context μ finalize a b v,
    Log.PositionalWindow.positionalWindowClaim_monotone Γm Context μ finalize a b v,
    endurance_construction Γ (denote Context (PositionalTerm.checkedFixed (Γm := Γm) μ finalize a b v))
      (Log.PositionalWindow.positionalWindowClaim_determined Γm Context μ finalize a b v)
      (Log.PositionalWindow.positionalWindowClaim_monotone Γm Context μ finalize a b v)⟩

/-! ## CONTEXT-BLINDNESS — no term reads the context at the empty record

A world read folds a measure that reads the context, but over the empty
record every window is empty and its fold is the unit whatever the measure
(`Log.Positional.positionalFold_nil`). So every term's denotation is
determined at the empty record, and no term denotes a claim that reads the
context there, such as "the context is this one". -/

/-- **Context-blind at the empty record.** Every term's denotation at the empty
    record is the same `Prop` in every context: the four record reads
    never mention `ξ`, and the four world reads fold an empty window, whose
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
  | checkedWorldFixed μ finalize a b v =>
      show (∃ (hab : a ≤ b) (hb : b ≤ ([] : Record Entry).length),
              finalize (positionalFold Γm (fun i e => μ i e ξ) [] a b hab hb) = v) ↔
           (∃ (hab : a ≤ b) (hb : b ≤ ([] : Record Entry).length),
              finalize (positionalFold Γm (fun i e => μ i e ξ') [] a b hab hb) = v)
      constructor <;> rintro ⟨hab, hb, h⟩ <;> refine ⟨hab, hb, ?_⟩ <;>
        rw [positionalFold_nil] <;> exact h
  | checkedWorldMoving μ finalize a v =>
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
    caller can go on to compute with it rather than eliminate an opaque
    bound variable. The content is
    `Log.Positional.positionalFold_measureOf` (the forward half of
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
    the denotation of the specific `checkedMoving` term at `measureOf hh`,
    not an existential witness. Over `flat` and `ofListHom h`, for a list
    homomorphism `h` (`Log.Positional.IsListHom`), it reads the whole
    record's summary `[0, now)`. -/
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

/-! ## NOMINATIVE — every kind is genuinely realized -/

/-- The record read into the list monoid and folded back is the record. -/
theorem foldAll_list_id (w : Record Entry) :
    foldAll (listMonoid Entry) (fun e' => [e']) w = w := by
  induction w with
  | nil => rfl
  | cons e es ih =>
      show foldAll (listMonoid Entry) (fun e' => [e']) ([e] ++ es) = e :: es
      rw [foldAll_append, ih]
      rfl

/-- **NOMINATIVE.** Every profile is the declared profile of a term whose
    denotation is determined, and monotone, exactly where the profile says,
    from fold behaviour and not from which constructor built the term. The
    record reads embed the record into `listMonoid Entry` and read it back
    with `isEmpty`, over `[0, 1)` and over `[0, now)`, where the first
    appended entry flips it; the world reads read the context into
    `listMonoid Context`, separated by `hnt`. `e` is supplied, never
    manufactured: `Entry` carries no inhabitant. The middle bit, certifiability
    given the context, is a fact of a stratum: at the computable stratum every
    profile is realized exactly by an honest term
    (`Effective.PositionalHonest.terms_realize_profiles`). -/
theorem adequacy_nominative (hnt : ∃ ξ ξ' : Context, ξ ≠ ξ') (e : Entry) (p : Profile) :
    ∃ (M : Nat → Nat → Type) (Γm : PositionalMonoid M) (V : Type)
      (t : @PositionalTerm Entry Context M Γm V),
      t.profile = p ∧ (Factoring.Determined (denote Context t) ↔ p.det = true) ∧
        (Factoring.Monotone (prefixGrowth Entry) (denote Context t) ↔ p.mono = true) := by
  obtain ⟨ξ₁, ξ₂, hne⟩ := hnt
  -- The record reads: `isEmpty` of the record's embedding into the list monoid.
  have hfix : Factoring.Monotone (prefixGrowth Entry)
      (positionalWindowClaim (flat (listMonoid Entry)) Context (fun _ e' => [e'])
        (fun {_ _} l => List.isEmpty l) 0 1 false) :=
    Log.PositionalWindow.positionalWindowClaim_monotone (flat (listMonoid Entry)) Context
      (fun _ e' => [e']) (fun {_ _} l => List.isEmpty l) 0 1 false
  -- The moving record read holds at the empty record and fails once `e` is appended.
  have hmov : ¬ Factoring.Monotone (prefixGrowth Entry)
      (positionalMovingClaim (flat (listMonoid Entry)) Context (fun _ e' => [e'])
        (fun {_ _} l => List.isEmpty l) 0 true) := fun hm => by
    have h0 := (positionalMovingClaim_flat_iff (listMonoid Entry) (fun e' => [e']) List.isEmpty 0 true
      ([] : Record Entry) ξ₁).mpr ⟨Nat.le_refl _, rfl⟩
    have h1 := ((positionalMovingClaim_flat_iff (listMonoid Entry) (fun e' => [e']) List.isEmpty 0
      true [e] ξ₁).mp (hm [] [e] ξ₁ h0 ⟨[e], rfl⟩)).2
    rw [List.drop_zero, foldAll_list_id] at h1
    simp at h1
  -- The world reads read the context into the list monoid; at `[e]` they read `[ξ]`.
  let wf : Claim Entry Context := fun w ξ => positionalWindowClaim (flat (listMonoid Context)) Context
    (fun _ (_ : Entry) => [ξ]) (fun {_ _} l => l) 0 1 [ξ₁] w ξ
  let wm : Claim Entry Context := fun w ξ => positionalMovingClaim (flat (listMonoid Context)) Context
    (fun _ (_ : Entry) => [ξ]) (fun {_ _} l => l) 0 [ξ₁] w ξ
  have hwf : ∀ ξ, wf [e] ξ ↔ ξ = ξ₁ := fun ξ => by
    have hf : ∀ (hab : 0 ≤ 1) (hb : 1 ≤ [e].length),
        positionalFold (flat (listMonoid Context)) (fun _ (_ : Entry) => [ξ]) [e] 0 1 hab hb = [ξ] :=
      fun hab hb => by
        rw [positionalFold_flat (listMonoid Context) (fun _ => [ξ]) [e] hab hb, rangeFold_singleton]
    show (∃ (hab : 0 ≤ 1) (hb : 1 ≤ [e].length),
      positionalFold (flat (listMonoid Context)) (fun _ (_ : Entry) => [ξ]) [e] 0 1 hab hb = [ξ₁])
        ↔ ξ = ξ₁
    constructor
    · rintro ⟨hab, hb, h⟩
      rw [hf hab hb] at h
      exact (List.cons.inj h).1
    · rintro rfl
      exact ⟨Nat.zero_le 1, Nat.le_refl 1, hf _ _⟩
  have hwm : ∀ ξ (w : Record Entry), wm w ξ ↔ foldAll (listMonoid Context) (fun _ => [ξ]) w = [ξ₁] :=
    fun ξ w => by
      show positionalMovingClaim (flat (listMonoid Context)) Context (fun _ _ => [ξ])
        (fun {_ _} l => l) 0 [ξ₁] w ξ ↔ _
      rw [positionalMovingClaim_flat_iff (listMonoid Context) (fun _ => [ξ]) (fun l => l) 0 [ξ₁],
        List.drop_zero]
      exact ⟨fun h => h.2, fun h => ⟨Nat.zero_le _, h⟩⟩
  have hwfDet : ¬ Factoring.Determined wf := fun hd =>
    hne ((hwf ξ₂).mp ((hd [e] ξ₁ ξ₂).mp ((hwf ξ₁).mpr rfl))).symm
  have hwfMono : Factoring.Monotone (prefixGrowth Entry) wf := fun w w' ξ hφ hext =>
    Log.PositionalWindow.positionalWindowClaim_monotone (flat (listMonoid Context)) Context
      (fun _ (_ : Entry) => [ξ]) (fun {_ _} l => l) 0 1 [ξ₁] w w' ξ hφ hext
  have hwmDet : ¬ Factoring.Determined wm := fun hd => by
    have h := (hwm ξ₂ [e]).mp ((hd [e] ξ₁ ξ₂).mp ((hwm ξ₁ [e]).mpr (foldAll_singleton _ _ e)))
    rw [foldAll_singleton] at h
    exact hne (List.cons.inj h).1.symm
  have hwmMono : ¬ Factoring.Monotone (prefixGrowth Entry) wm := fun hm => by
    have h := (hwm ξ₁ [e, e]).mp (hm [e] [e, e] ξ₁ ((hwm ξ₁ [e]).mpr (foldAll_singleton _ _ e))
      ⟨[e], rfl⟩)
    have hlen := congrArg List.length h
    rw [show ([e, e] : Record Entry) = [e] ++ [e] from rfl, foldAll_append, foldAll_singleton] at hlen
    simp [listMonoid] at hlen
  have hdet : ∀ (φ : Claim Entry Context), (∀ w ξ ξ', φ w ξ ↔ φ w ξ') → Factoring.Determined φ :=
    fun _ h => h
  obtain ⟨d, g, m⟩ := p
  cases d <;> cases g <;> cases m
  · exact ⟨_, _, _, .worldMoving (Γm := flat (listMonoid Context)) (fun _ (_ : Entry) ξ => [ξ]) (fun {_ _} l => l) 0 [ξ₁], rfl,
      iff_of_false hwmDet Bool.false_ne_true, iff_of_false hwmMono Bool.false_ne_true⟩
  · exact ⟨_, _, _, .worldFixed (Γm := flat (listMonoid Context)) (fun _ (_ : Entry) ξ => [ξ]) (fun {_ _} l => l) 0 1 [ξ₁], rfl,
      iff_of_false hwfDet Bool.false_ne_true, iff_of_true hwfMono rfl⟩
  · exact ⟨_, _, _, .checkedWorldMoving (Γm := flat (listMonoid Context)) (fun _ (_ : Entry) ξ => [ξ]) (fun {_ _} l => l) 0 [ξ₁], rfl,
      iff_of_false hwmDet Bool.false_ne_true, iff_of_false hwmMono Bool.false_ne_true⟩
  · exact ⟨_, _, _, .checkedWorldFixed (Γm := flat (listMonoid Context)) (fun _ (_ : Entry) ξ => [ξ]) (fun {_ _} l => l) 0 1 [ξ₁], rfl,
      iff_of_false hwfDet Bool.false_ne_true, iff_of_true hwfMono rfl⟩
  · exact ⟨_, _, _, .uncheckedMoving (Γm := flat (listMonoid Entry)) (fun _ e' => [e'])
      (fun {_ _} l => List.isEmpty l) 0 true, rfl,
      iff_of_true (hdet _ fun _ _ _ => Iff.rfl) rfl, iff_of_false hmov Bool.false_ne_true⟩
  · exact ⟨_, _, _, .uncheckedFixed (Γm := flat (listMonoid Entry)) (fun _ e' => [e'])
      (fun {_ _} l => List.isEmpty l) 0 1 false, rfl,
      iff_of_true (hdet _ fun _ _ _ => Iff.rfl) rfl, iff_of_true hfix rfl⟩
  · exact ⟨_, _, _, .checkedMoving (Γm := flat (listMonoid Entry)) (fun _ e' => [e'])
      (fun {_ _} l => List.isEmpty l) 0 true, rfl,
      iff_of_true (hdet _ fun _ _ _ => Iff.rfl) rfl, iff_of_false hmov Bool.false_ne_true⟩
  · exact ⟨_, _, _, .checkedFixed (Γm := flat (listMonoid Entry)) (fun _ e' => [e'])
      (fun {_ _} l => List.isEmpty l) 0 1 false, rfl,
      iff_of_true (hdet _ fun _ _ _ => Iff.rfl) rfl, iff_of_true hfix rfl⟩

/-- **A constant measure sits in a kind by constructor alone.** A moving world
    read whose measure and finalizer are constant denotes "the window
    `[a, now)` exists", determined and monotone, though its kind declares
    neither: the kind is a declaration about the term, and the nominative leg
    is discharged from fold behaviour, never from the constructor. -/
theorem degenerate_determined_and_monotone {M' V : Type} (Γflat : FoldMonoid M') (a : Nat)
    (v₀ : V) :
    Factoring.Determined (denote (Entry := Entry) Context
      (PositionalTerm.worldMoving (Γm := flat Γflat) (fun _ _ _ => Γflat.e) (fun {_ _} _ => v₀) a v₀)) ∧
    Factoring.Monotone (prefixGrowth Entry) (denote (Entry := Entry) Context
      (PositionalTerm.worldMoving (Γm := flat Γflat) (fun _ _ _ => Γflat.e) (fun {_ _} _ => v₀) a v₀)) :=
  ⟨fun _ _ _ => Iff.rfl, fun w w' _ ⟨ha, _⟩ ⟨u, hu⟩ =>
    ⟨by rw [hu, List.length_append]; omega, rfl⟩⟩

/-! ## THE MEMBER — the consistency claim is a checked fixed term's denotation -/

/-- **The consistency claim is denoted.** `compactPrefixClaim` — the first
    `n` entries commit to the compact summary `v` — is the denotation of the
    `checkedFixed` term over `compactMonoid comb` at `compactMeasure leafOf`,
    finalized to the peak list, window `[0, n)`. Definitional: the claim is
    `positionalWindowClaim` at `a := 0` by its own definition, and `denote`
    sends a `checkedFixed` term to `positionalWindowClaim` by its own. -/
theorem compactPrefixClaim_denoted {Dg : Type} (comb : Dg → Dg → Dg) (leafOf : Entry → Dg)
    (n : Nat) (v : List (Block × Dg)) :
    Log.Consistency.compactPrefixClaim Context comb leafOf n v
      = denote Context (PositionalTerm.checkedFixed (Γm := compactMonoid comb)
          (compactMeasure leafOf) compactFinalize 0 n v) :=
  rfl

/-- **The root claim is denoted.** The same term at the root finalizer
    `Log.Consistency.compactRoot` — the single digest a Certificate
    Transparency verifier holds — denotes `compactRootClaim`. -/
theorem compactRootClaim_denoted {Dg : Type} (comb : Dg → Dg → Dg) (emptyRoot : Dg)
    (leafOf : Entry → Dg) (n : Nat) (r : Dg) :
    Log.Consistency.compactRootClaim Context comb emptyRoot leafOf n r
      = denote Context (PositionalTerm.checkedFixed (Γm := compactMonoid comb)
          (compactMeasure leafOf) (Log.Consistency.compactRoot comb emptyRoot) 0 n r) :=
  rfl

end PositionalGrammar
end Log
