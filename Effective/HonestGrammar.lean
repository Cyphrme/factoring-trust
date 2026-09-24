import Effective.Trichotomy
import Effective.Cells
import Effective.NonCertifiable
import Witness.Grammar
import Witness.Connectives

/-!
# Effective.HonestGrammar — tags that cannot overclaim

`Witness.Grammar.Term`'s `checkedFixed`/`uncheckedFixed` (and their moving twins)
`denote` to the *identical* claim (`Witness/Grammar.lean`'s `denote` equations): at
the oracle stratum, where `HasChecker` is trivially satisfiable for every predicate
(`EonEalm.hasChecker_trivial`), the "checked" tag is a label a term's own `denote`
never inspects, so nothing in the term's structure can make it a lie either —
`uncheckedFixed_also_sound` proves the *identical* soundness conclusion for the row
the tag calls untrusted. This module is the load-bearing use of that tag, at the
computable stratum (`TrichotomyComp.ComputableMembership` in place of `HasChecker`),
where certifiability genuinely differs from one instantiation of a term's fields to
another — an arbitrary `μ`/`finalize` need not be `ComputablePred`-checkable at all.

## What a tag may claim, and what it need not

Whether an arbitrary claim admits a computable checker is undecidable (Rice's
theorem): an "unchecked" tag that had to carry a proof of *non*-certifiability
would be unusable for practically every real claim, and "not determined"/"not
monotone" are semantic facts about the measure, not obligations any term's fields
can discharge in general.

The two kinds of error a tag can make are not symmetric, and that asymmetry is
this module's whole design. A tag that claims MORE verifiability than its
denotation has — "checked" over a claim with no computable checker, say — is the
unsafe error: a verifier trusting that claim is trusting something false. A tag
that asks for MORE TRUST than its denotation needs — "unchecked" over a claim that
happens to be certifiable, or "not monotone" over a claim that happens to be
monotone — is conservative: falsifiable by exhibiting the stronger property,
never dishonest.

`CTerm` below rules out only the unsafe direction. Its one proof obligation,
`certSignature`, demands a certifiability witness precisely where the tag says
"checked" (Rows 1 and 3): a `ComputableMembership` proof of the term's own
determined projection. Every other row (2, 4, 5, 6) carries no certifiability
requirement at all — a term may be tagged any of them regardless of what its
denotation actually is, and still type-check as a `CTerm`. `Cell.positiveSignature`/
`term_cell_positive_sound` (`Witness.Grammar`, unchanged) already give the same
one-directional guarantee on determination and monotonicity, unconditionally, for
every term: a tag can never *overclaim* determined-ness or monotonicity either,
though nothing rules out under-claiming it. `CTerm_no_overclaim` below assembles
both halves into the one theorem this module exists to state; `row1_cannot_overclaim`/
`row3_cannot_overclaim` are the evaluator showing the unsafe direction is genuinely
foreclosed, not merely unexercised.

## The representation

`CTerm` (below) is `Witness.Grammar.Term` refined by one extra proof field: a term
plus a proof that its own tag's cell (`Term.cell`, unchanged) agrees with
`certSignature` at its denotation's certifiability. This is the "refinement
subtype" option, chosen over the other two for one reason: `Term`'s own six
constructors, `denote`, and every existing D/M theorem (`checkedFixed_sound`,
`rangeClaim_monotone`, `Term.cell`, `term_cell_positive_sound`, …) are reused
**verbatim** — `CTerm.term : Term` is literally a `Term`, so `denote Context
t.term` unfolds exactly as it always did, and `term_cell_positive_sound t.term`
closes the D/M half of the no-overclaiming theorem with zero new proof content. A
fresh six-constructor inductive would duplicate every one of those theorems' case
splits (exactly the cost `Witness.Grammar`'s own module doc gives for rejecting a
redundant `Term` constructor); proof-carrying constructors *inside* `Term` are
unavailable without editing `Witness.Grammar` itself, outside this module's
surface. Refinement costs one field and reuses everything else.
-/

namespace Effective.HonestGrammar

open EonEalm Witness.Grammar TrichotomyComp Instance.QueryProof

variable {Entry Context : Type} [Nonempty Context]

/-! ## The record-reading embedding folds to the identity

`Witness.Grammar.foldAll_singleton` proves this at a one-entry record; every
honest witness below needs it at an *arbitrary* one (each row's window/whole
record collapses to this fold), so it is proved once here by list induction,
one step beyond `foldAll_singleton`, using nothing but `foldAll_append`. This
is `Primcodable`-free (a fact about `listMonoid`'s fold alone), so it is
proved before `[Primcodable Entry]` enters scope below — needed by every
section that follows, including the two (`StuckWindow`/`UnsettledRow`) that
derive it from `[Denumerable Entry]` instead of hypothesizing it separately
(mixing both would diamond the instance `Effective.NonCertifiable`'s own
Alphabet-section witnesses were built against). -/

theorem foldAll_id (w : Record Entry) :
    foldAll (listMonoid Entry) (fun e' => [e']) w = w := by
  induction w with
  | nil => rfl
  | cons e es ih =>
      show foldAll (listMonoid Entry) (fun e' => [e']) ([e] ++ es) = e :: es
      rw [foldAll_append, ih]
      rfl

section CTermCore

variable [Primcodable Entry]

/-! ## A transport lemma `ComputableMembership` travels along

Neither direction needs the two predicates to be the *same* function — only
pointwise equivalent, which is all `foldAll_id`'s rewriting above ever produces
(an `= True`-wrapped equation, not a literal `Claim` equality) — so both
directions are stated once here rather than reproved at each row. -/

/-- `Witness.Connectives.certifiable_congr` at the computable stratum. -/
theorem computableMembership_congr {ψ ψ' : Record Entry → Prop} (h : ∀ w, ψ w ↔ ψ' w)
    (hc : ComputableMembership ψ') : ComputableMembership ψ :=
  Witness.Connectives.certifiable_congr (S := computable) h hc

theorem not_computableMembership_congr {ψ ψ' : Record Entry → Prop} (h : ∀ w, ψ w ↔ ψ' w)
    (hc : ¬ ComputableMembership ψ') : ¬ ComputableMembership ψ :=
  fun hm => hc (computableMembership_congr (fun w => (h w).symm) hm)

/-! ## The per-cell certifiability signature: a requirement only where "checked" -/

/-- The certifiability half of each row's signature at the computable stratum:
    `ComputableMembership` of the term's own determined projection where the tag
    says "checked" (Rows 1, 3) — the one certifiability claim a tag can overclaim,
    hence the one this file demands a proof for. Every other row (2, 4, 5, 6)
    carries `True`: an "unchecked" tag and the two `¬D` rows ask for no
    certifiability guarantee, so none is required — demanding one would be both
    unnecessary (a term may honestly ask for more trust than it needs) and, for
    the `¬D` rows, undischargeable in general (Rice's theorem). -/
def certSignature : Cell → Claim Entry Context → Prop
  | .row1 => fun φ => ∃ hd : Determined φ, ComputableMembership (determinedProj φ hd)
  | .row2 => fun _ => True
  | .row3 => fun φ => ∃ hd : Determined φ, ComputableMembership (determinedProj φ hd)
  | .row4 => fun _ => True
  | .row5 => fun _ => True
  | .row6 => fun _ => True

/-! ## `CTerm` — a term whose tag cannot overclaim -/

/-- A `Witness.Grammar.Term`, refined by a proof that its own tag's cell agrees
    with `certSignature` at its denotation — the certifiability half of
    no-overclaiming that `checkedFixed`/`uncheckedFixed` cannot carry on their own
    (see the note on `uncheckedFixed_also_sound`, `Witness/Grammar.lean`), now
    closed by construction: no `CTerm` tagged "checked" can be built without
    discharging a genuine computable-membership proof. -/
structure CTerm {M V : Type} (Γm : FoldMonoid M) : Type where
  /-- The underlying term — `denote`, `Term.cell`, and every D/M theorem about
      it are `Witness.Grammar`'s own, unchanged. -/
  term : @Term Entry Context M Γm V
  /-- The proof obligation "checked" carries: a genuine computable-membership
      proof on Rows 1 and 3, none at all on every other row (`certSignature`). -/
  honest : certSignature term.cell (denote Context term)

variable {M V : Type} {Γm : FoldMonoid M}

/-- **No-overclaiming, all three axes.** A `CTerm`'s tag never asserts more
    verifiability than its denotation has: if the tag says "determined," the
    denotation is determined; if it says "monotone," the denotation is monotone
    (`Cell.positiveSignature`/`term_cell_positive_sound`, `Witness.Grammar`'s own,
    unconditional for every term, whatever its tag); if it says "checked," the
    denotation's determined projection genuinely has a computable-membership
    checker (`certSignature`, this module's — `t.honest`, the proof obligation
    every `CTerm` already discharges at construction).

    What this deliberately leaves open: a tag's "no" is never required to hold.
    A term may be tagged ¬determined, ¬monotone, or "unchecked" while its
    denotation is in fact determined, monotone, or certifiable — asking for more
    trust than a claim needs is conservative and falsifiable, not dishonest, and
    nothing here rules it out (`row2CTerm`/`row4CTerm`/`row5CTerm`/`row6CTerm`
    below need no such proof). `row1_cannot_overclaim`/`row3_cannot_overclaim`
    are the results ruling out the other direction: a claim genuinely lacking a
    computable checker cannot be honestly tagged "checked" at all. -/
theorem CTerm_no_overclaim (t : CTerm (V := V) Γm) :
    Cell.positiveSignature t.term.cell (denote Context t.term) ∧
      certSignature (Entry := Entry) (Context := Context) t.term.cell (denote Context t.term) :=
  ⟨term_cell_positive_sound t.term, t.honest⟩

end CTermCore

/-! ## The six honest inhabitants

Every row's witness is exhibited at `M := Record Entry`, `Γm := listMonoid
Entry`, `V := Prop` (`Prop : Type`, so a legal `V`) with `μ := fun e' =>
[e']` — the same non-degenerate embedding `Witness.Grammar`'s own
`row1_witness_nondegenerate`/`row3`/`row4`/`row6` already use — so that
`foldAll_id` collapses the fold back to the record (or its window)
verbatim, and the term's denotation is exactly (up to the unavoidable
`_ = True` wrapping `finalize`-as-a-`Prop`-test introduces) the claim whose
certifiability is either cited or proved below. -/

section Row1

variable [Primcodable Entry]

/-- **Row 1's honest witness.** Whether entry `e` lies in the fixed window
    `[a, b)` of the record. Reusing `TrichotomyComp.inclusionClaim_computableMembership`
    directly would need `inclusionClaim` itself (reading the whole, unboundedly
    long record) to BE some `checkedFixed` term's denotation — `checkedFixed`'s
    `a`/`b` are term FIELDS, fixed before any `w` is supplied, so tracking `w`'s
    own length needs at least two distinct `Entry` values (at a subsingleton
    `Entry`, membership collapses to non-emptiness, which a fixed window does
    see, so the two coincide there). This file does not need that identification
    either way: the fixed-window analogue below is built directly, from the
    identical primitive (`TrichotomyComp.entryMemComputable`)
    `inclusionClaim_computableMembership` itself is built from. -/
def row1Term (e : Entry) (a b : Nat) : @Term Entry Context (Record Entry) (listMonoid Entry) Prop :=
  Term.checkedFixed (Γm := listMonoid Entry) (fun e' => [e']) (fun l => e ∈ l) a b True

omit [Nonempty Context] [Primcodable Entry] in
theorem row1_det (e : Entry) (a b : Nat) : Determined (denote Context (row1Term e a b)) :=
  rangeClaim_determined (listMonoid Entry) Context (fun e' => [e']) (fun l => e ∈ l) a b True

omit [Primcodable Entry] in
theorem row1_proj_iff (e : Entry) (a b : Nat) (w : Record Entry) :
    determinedProj (denote Context (row1Term e a b)) (row1_det e a b) w ↔
      b ≤ w.length ∧ e ∈ (w.take b).drop a := by
  have hfold : rangeFold (listMonoid Entry) (fun e' => [e']) w a b = (w.take b).drop a := by
    show foldAll (listMonoid Entry) (fun e' => [e']) ((w.take b).drop a) = (w.take b).drop a
    exact foldAll_id _
  show (b ≤ w.length ∧ (e ∈ rangeFold (listMonoid Entry) (fun e' => [e']) w a b) = True) ↔ _
  rw [hfold]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, of_eq_true h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, eq_true h2⟩

/-- The windowed membership predicate is `ComputableMembership`: compose
    `entryMemComputable` (the same primitive `inclusionClaim`'s own proof
    uses) with the `Computable` window slice `w ↦ (w.take b).drop a`
    (`Primrec.list_take`/`Primrec.list_drop`, the primitives `extComputable`
    already uses), and conjoin the `b ≤ w.length` guard, `ComputablePred` via
    `Primrec.nat_le` composed with `Primrec.list_length`. -/
theorem row1_computableMembership (e : Entry) (a b : Nat) :
    ComputableMembership (fun w : Record Entry => b ≤ w.length ∧ e ∈ (w.take b).drop a) := by
  refine ⟨Unit, inferInstance, fun w _ => b ≤ w.length ∧ e ∈ (w.take b).drop a, ?_,
    fun _ => ⟨fun h => ⟨(), h⟩, fun ⟨_, h⟩ => h⟩⟩
  have hLenMap : Computable (fun p : Record Entry × Unit => (b, p.1.length)) :=
    Computable.pair (Computable.const b) (Primrec.list_length.to_comp.comp Computable.fst)
  have hLenPred := ComputablePred.comp (PrimrecPred.computablePred Primrec.nat_le) hLenMap
  have hTake : Computable (fun p : Record Entry × Unit => p.1.take b) :=
    Computable₂.comp Primrec.list_take.to_comp (Computable.const b) Computable.fst
  have hSlice : Computable (fun p : Record Entry × Unit => ((p.1.take b).drop a, ())) :=
    Computable.pair (Computable₂.comp Primrec.list_drop.to_comp (Computable.const a) hTake)
      (Computable.const ())
  have hMemPred := ComputablePred.comp (entryMemComputable e) hSlice
  exact ComputablePred.and hLenPred hMemPred

theorem row1_honest (e : Entry) (a b : Nat) :
    certSignature (Entry := Entry) (Context := Context) .row1 (denote Context (row1Term e a b)) :=
  ⟨row1_det e a b,
    computableMembership_congr (row1_proj_iff e a b) (row1_computableMembership e a b)⟩

def row1CTerm (e : Entry) (a b : Nat) :
    @CTerm Entry Context _ _ (Record Entry) Prop (listMonoid Entry) where
  term := row1Term e a b
  honest := row1_honest e a b

end Row1

section Row3

variable [Primcodable Entry]

/-- **Row 3's honest witness**, reusing `Effective.Cells.
    absenceClaim_computableMembership` directly: unlike Row 1, `absenceClaim`
    (`e ∉ w`, unwindowed) IS a `checkedMoving` term's denotation — the moving
    window `[0, now)` reaches the whole record, matching `absenceClaim`'s own
    shape exactly. -/
def row3Term (e : Entry) : @Term Entry Context (Record Entry) (listMonoid Entry) Prop :=
  Term.checkedMoving (Γm := listMonoid Entry) (fun e' => [e']) (fun l => e ∉ l) 0 True

omit [Nonempty Context] [Primcodable Entry] in
theorem row3_det (e : Entry) : Determined (denote Context (row3Term e)) :=
  checkedMoving_determined (listMonoid Entry) (fun e' => [e']) (fun l => e ∉ l) 0 True

omit [Primcodable Entry] in
theorem row3_proj_iff (e : Entry) (w : Record Entry) :
    determinedProj (denote Context (row3Term e)) (row3_det e) w ↔ e ∉ w := by
  have hfold : foldAll (listMonoid Entry) (fun e' => [e']) (w.drop 0) = w := by
    rw [List.drop_zero]; exact foldAll_id w
  show (e ∉ foldAll (listMonoid Entry) (fun e' => [e']) (w.drop 0)) = True ↔ e ∉ w
  rw [hfold]
  constructor
  · exact of_eq_true
  · exact eq_true

theorem row3_honest (e : Entry) :
    certSignature (Entry := Entry) (Context := Context) .row3 (denote Context (row3Term e)) :=
  ⟨row3_det e,
    computableMembership_congr (row3_proj_iff e) (Effective.Cells.absenceClaim_computableMembership e)⟩

def row3CTerm (e : Entry) : @CTerm Entry Context _ _ (Record Entry) Prop (listMonoid Entry) where
  term := row3Term e
  honest := row3_honest e

end Row3

section StuckWindow

variable [Denumerable Entry]

/-- **Row 4's honest witness**: divergence restricted to the single-entry
    window `[0, 1)`. `Effective.NonCertifiable.stuckClaim` (`∃ e ∈ w, Diverges
    e`, unwindowed) has the same shape mismatch against a fixed window that
    `inclusionClaim` does (`row1Term`'s doc comment above). This is the
    fixed-window analogue instead: reusing `Effective.NonCertifiable.Diverges`
    directly, with its non-certifiability proved by the identical
    halting-problem restriction `stuckClaim_not_computableMembership` uses, now
    against the single-entry window rather than the whole record. -/
def row4Term : @Term Entry Context (Record Entry) (listMonoid Entry) Prop :=
  Term.uncheckedFixed (Γm := listMonoid Entry) (fun e' => [e'])
    (fun l => ∃ e ∈ l, Effective.NonCertifiable.Diverges e) 0 1 True

omit [Nonempty Context] in
theorem row4_det : Determined (denote Context (row4Term (Entry := Entry))) :=
  rangeClaim_determined (listMonoid Entry) Context (fun e' => [e'])
    (fun l => ∃ e ∈ l, Effective.NonCertifiable.Diverges e) 0 1 True

theorem row4_proj_iff (w : Record Entry) :
    determinedProj (denote Context (row4Term (Entry := Entry))) row4_det w ↔
      1 ≤ w.length ∧ ∃ e ∈ w.take 1, Effective.NonCertifiable.Diverges e := by
  have hfold : rangeFold (listMonoid Entry) (fun e' => [e']) w 0 1 = w.take 1 := by
    show foldAll (listMonoid Entry) (fun e' => [e']) ((w.take 1).drop 0) = w.take 1
    rw [List.drop_zero]
    exact foldAll_id _
  show (1 ≤ w.length ∧ (∃ e ∈ rangeFold (listMonoid Entry) (fun e' => [e']) w 0 1,
      Effective.NonCertifiable.Diverges e) = True) ↔ _
  rw [hfold]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, of_eq_true h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, eq_true h2⟩

theorem row4_not_computableMembership :
    ¬ ComputableMembership (fun w : Record Entry =>
      1 ≤ w.length ∧ ∃ e ∈ w.take 1, Effective.NonCertifiable.Diverges e) := by
  intro h
  refine ComputablePred.halting_problem_not_re 0 ?_
  refine REPred.of_eq
    (Effective.NonCertifiable.rePred_comp (Effective.NonCertifiable.computableMembership_rePred h)
      (Effective.NonCertifiable.singletonRecord_computable (Entry := Entry))) fun c => ?_
  simp [Effective.NonCertifiable.Diverges, Effective.NonCertifiable.entryCode_codeEntry]

/-- Row 4's tag asks for no certifiability proof (`certSignature .row4 = True`),
    but the fact still holds of this particular witness: reused by
    `row1_cannot_overclaim` below (the same denotation, tagged "checked" instead)
    and by `Checks.lean`'s demonstration that Rows 1 and 4 are not trivially
    interchangeable. -/
theorem row4_not_certifiable :
    ∃ hd : Determined (denote Context (row4Term (Entry := Entry))),
      ¬ ComputableMembership (determinedProj _ hd) :=
  ⟨row4_det, not_computableMembership_congr row4_proj_iff row4_not_computableMembership⟩

def row4CTerm : @CTerm Entry Context _ _ (Record Entry) Prop (listMonoid Entry) where
  term := row4Term (Entry := Entry)
  honest := trivial

end StuckWindow

section UnsettledRow

variable [Denumerable Entry]

/-- **Row 6's honest witness**, reusing `Effective.NonCertifiable.
    unsettledClaim` directly: like Row 3, its whole-record `∀` shape matches
    the moving window `[0, now)` exactly, so no windowing gap arises here. -/
def row6Term : @Term Entry Context (Record Entry) (listMonoid Entry) Prop :=
  Term.uncheckedMoving (Γm := listMonoid Entry) (fun e' => [e'])
    (fun l => ∀ e ∈ l, Effective.NonCertifiable.Diverges e) 0 True

omit [Nonempty Context] in
theorem row6_det : Determined (denote Context (row6Term (Entry := Entry))) :=
  uncheckedMoving_determined (listMonoid Entry) (fun e' => [e'])
    (fun l => ∀ e ∈ l, Effective.NonCertifiable.Diverges e) 0 True

theorem row6_proj_iff (w : Record Entry) :
    determinedProj (denote Context (row6Term (Entry := Entry))) row6_det w ↔
      determinedProj (Effective.NonCertifiable.unsettledClaim Context)
        (Effective.NonCertifiable.unsettledClaim_determined Context) w := by
  have hfold : foldAll (listMonoid Entry) (fun e' => [e']) (w.drop 0) = w := by
    rw [List.drop_zero]; exact foldAll_id w
  show (∀ e ∈ foldAll (listMonoid Entry) (fun e' => [e']) (w.drop 0),
      Effective.NonCertifiable.Diverges e) = True ↔
      (∀ e ∈ w, Effective.NonCertifiable.Diverges e)
  rw [hfold]
  constructor
  · exact of_eq_true
  · exact eq_true

/-- Row 6's tag asks for no certifiability proof either, but the fact still
    holds of this witness — reused by `row3_cannot_overclaim` below. -/
theorem row6_not_certifiable :
    ∃ hd : Determined (denote Context (row6Term (Entry := Entry))),
      ¬ ComputableMembership (determinedProj _ hd) :=
  ⟨row6_det, not_computableMembership_congr row6_proj_iff
    (Effective.NonCertifiable.unsettledClaim_not_computableMembership Context)⟩

def row6CTerm : @CTerm Entry Context _ _ (Record Entry) Prop (listMonoid Entry) where
  term := row6Term (Entry := Entry)
  honest := trivial

end UnsettledRow

section Overclaiming

variable [Denumerable Entry]

/-- A `checkedFixed` term (Row 1's tag) built from `row4Term`'s own fields.
    `denote` folds `checkedFixed` and `uncheckedFixed` to the identical
    `rangeClaim` (`Witness/Grammar.lean`'s `denote` equations), so this term's
    denotation is `row4Term`'s, unchanged — only the tag is swapped to
    "checked". -/
def row1OverclaimAttempt : @Term Entry Context (Record Entry) (listMonoid Entry) Prop :=
  Term.checkedFixed (Γm := listMonoid Entry) (fun e' => [e'])
    (fun l => ∃ e ∈ l, Effective.NonCertifiable.Diverges e) 0 1 True

omit [Nonempty Context] in
theorem row1OverclaimAttempt_denote :
    denote Context (row1OverclaimAttempt (Entry := Entry)) =
      denote Context (row4Term (Entry := Entry)) := rfl

/-- **No-overclaiming, exhibited.** `row1OverclaimAttempt` is syntactically
    tagged "checked" (Row 1), but its denotation is `row4_not_computableMembership`'s
    — a claim genuinely lacking a computable checker. `certSignature .row1` is
    false there, so no `CTerm` can carry this term at Row 1: the "checked" tag
    cannot be forced to overclaim by construction, only refused. -/
theorem row1_cannot_overclaim :
    ¬ certSignature (Entry := Entry) (Context := Context) .row1
      (denote Context (row1OverclaimAttempt (Entry := Entry))) := by
  rw [row1OverclaimAttempt_denote]
  rintro ⟨hd, hcm⟩
  exact row4_not_computableMembership
    (computableMembership_congr (fun w => (row4_proj_iff w).symm) hcm)

/-- The moving-window counterpart: a `checkedMoving` term (Row 3's tag) built
    from `row6Term`'s own fields, by the identical `denote` identification. -/
def row3OverclaimAttempt : @Term Entry Context (Record Entry) (listMonoid Entry) Prop :=
  Term.checkedMoving (Γm := listMonoid Entry) (fun e' => [e'])
    (fun l => ∀ e ∈ l, Effective.NonCertifiable.Diverges e) 0 True

omit [Nonempty Context] in
theorem row3OverclaimAttempt_denote :
    denote Context (row3OverclaimAttempt (Entry := Entry)) =
      denote Context (row6Term (Entry := Entry)) := rfl

/-- The Row-3 counterpart of `row1_cannot_overclaim`: `row3OverclaimAttempt`'s
    denotation is `row6Term`'s, and `unsettledClaim_not_computableMembership`
    refutes `certSignature .row3` there the same way. -/
theorem row3_cannot_overclaim :
    ¬ certSignature (Entry := Entry) (Context := Context) .row3
      (denote Context (row3OverclaimAttempt (Entry := Entry))) := by
  rw [row3OverclaimAttempt_denote]
  rintro ⟨hd, hcm⟩
  exact Effective.NonCertifiable.unsettledClaim_not_computableMembership Context
    (computableMembership_congr (fun w => (row6_proj_iff w).symm) hcm)

end Overclaiming

section WorldRows

variable [Primcodable Entry]

/-- **Rows 2 and 5's honest witnesses.** Certifiability is not a free
    coordinate for either row (both `¬D`, fibered exactly as `Witness.Cells`
    fibers it), so `certSignature` demands nothing beyond `True` here — these
    reuse `Term.cell_surjective`'s own row-2/row-5 witnesses verbatim, since no
    non-degeneracy is needed to discharge `trivial`. -/
def row2CTerm {M V : Type} (Γm : FoldMonoid M) (v₀ : V) :
    @CTerm Entry Context _ _ M V Γm where
  term := Term.worldFixed (Γm := Γm) (fun _ _ => Γm.e) (fun _ => v₀) 0 0 v₀
  honest := trivial

def row5CTerm {M V : Type} (Γm : FoldMonoid M) (v₀ : V) :
    @CTerm Entry Context _ _ M V Γm where
  term := Term.worldMoving (Γm := Γm) (fun _ _ => Γm.e) (fun _ => v₀) 0 v₀
  honest := trivial

end WorldRows

end Effective.HonestGrammar
