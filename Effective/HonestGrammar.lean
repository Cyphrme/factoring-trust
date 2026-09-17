import Effective.Trichotomy
import Effective.Cells
import Effective.NonCertifiable
import Witness.Grammar

/-!
# Effective.HonestGrammar — certifiability tags that cannot lie

`Witness.Grammar.Term`'s `checkedFixed`/`uncheckedFixed` (and their moving twins)
`denote` to the *identical* claim (`Witness/Grammar.lean:205-213`): at the oracle
stratum, where `HasChecker` is trivially satisfiable for every predicate
(`EonEalm.hasChecker_trivial`), the "checked" tag is a label a term's own
`denote` never inspects, so nothing in the term's structure can ever make it a
lie either — `uncheckedFixed_also_sound` (`:248-256`) proves the *identical*
soundness conclusion for the row the tag calls untrusted. This module is the
promised load-bearing use of that tag, at the computable stratum
(`TrichotomyComp.ComputableMembership` in place of `HasChecker`), where
certifiability genuinely differs from one instantiation of a term's fields to
another (an arbitrary `μ`/`finalize` need not be `ComputablePred`-checkable at
all), so a tag CAN be made to agree with it, and dishonesty becomes something
`CTerm` below actually rules out rather than merely fails to exploit.

## The representation

`CTerm` (below) is `Witness.Grammar.Term` refined by one extra proof field: a
term plus a proof that its own tag's cell (`Term.cell`, unchanged) matches the
truth about its denotation's certifiability at the computable stratum
(`certSignature`, this file's one new per-cell function). This is the
"refinement subtype" option the design brief names, chosen over the other two
for one reason: `Term`'s own six constructors, `denote`, and every existing D/M
theorem (`checkedFixed_sound`, `rangeClaim_monotone`, `Term.cell`,
`term_cell_positive_sound`, …) are reused **verbatim** — `CTerm.term : Term` is
literally a `Term`, so `denote Context t.term` unfolds exactly as it always did,
and `term_cell_positive_sound t.term` closes the D/M half of adequacy with zero
new proof content. A fresh six-constructor inductive would duplicate every one
of those theorems' case splits (exactly the cost `Witness.Grammar`'s own module
doc gives for rejecting a redundant `Term` constructor); proof-carrying
constructors *inside* `Term` are unavailable without editing `Witness.Grammar`
itself, outside this module's surface. Refinement costs one field and reuses
everything else.

## Certifiability is fibered exactly as `Witness.Cells` already fibers it

`certSignature` carries a certifiability conjunct only for the four rows that
are `Determined` unconditionally (1, 3, 4, 6); rows 2 and 5 (the two
`worldFixed`/`worldMoving`, `¬D`-tagged rows) carry `True`, mirroring
`Witness.Cells`' own convention that certifiability is not a free coordinate
once determination fails (`EonEalm.determination_gate`). Combined with
`Cell.positiveSignature` (`Witness.Grammar`'s own D/M half, unchanged), a
`CTerm`'s tag names its denotation's exact cell on **all three** axes — the
behavioral nominative adequacy the design brief asks for — without restating
that three booleans partition anything (`certSignature`/`positiveSignature`
are read off the row's own defining conditions, not an exhaustiveness lemma
about `Cell`).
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

theorem computableMembership_congr {ψ ψ' : Record Entry → Prop} (h : ∀ w, ψ w ↔ ψ' w)
    (hc : ComputableMembership ψ') : ComputableMembership ψ := by
  obtain ⟨W, hW, Chk, hChk, hiff⟩ := hc
  exact ⟨W, hW, Chk, hChk, fun w => (h w).trans (hiff w)⟩

theorem not_computableMembership_congr {ψ ψ' : Record Entry → Prop} (h : ∀ w, ψ w ↔ ψ' w)
    (hc : ¬ ComputableMembership ψ') : ¬ ComputableMembership ψ :=
  fun hm => hc (computableMembership_congr (fun w => (h w).symm) hm)

/-! ## The per-cell certifiability signature, fibered exactly as `Witness.Cells` -/

/-- The certifiability half of each row's signature at the computable stratum:
    `ComputableMembership` for the two "checked" rows (1, 3), its negation for
    the two "unchecked" rows (4, 6), and no conjunct at all for the two rows
    whose determination already fails (2, 5) — certifiability is not a free
    coordinate there (`Witness.Cells`' own module doc). Paired with
    `Cell.positiveSignature` (D/M, already proved, untouched), this names the
    exact cell a `CTerm`'s tag asserts, no more and no less. -/
def certSignature : Cell → Claim Entry Context → Prop
  | .row1 => fun φ => ∃ hd : Determined φ, ComputableMembership (determinedProj φ hd)
  | .row2 => fun _ => True
  | .row3 => fun φ => ∃ hd : Determined φ, ComputableMembership (determinedProj φ hd)
  | .row4 => fun φ => ∃ hd : Determined φ, ¬ ComputableMembership (determinedProj φ hd)
  | .row5 => fun _ => True
  | .row6 => fun φ => ∃ hd : Determined φ, ¬ ComputableMembership (determinedProj φ hd)

/-! ## `CTerm` — a term whose tag cannot lie -/

/-- A `Witness.Grammar.Term`, refined by a proof that its own tag's cell agrees
    with `certSignature` at its denotation — the honesty `checkedFixed`/
    `uncheckedFixed` cannot carry on their own (`Witness/Grammar.lean:235-247`),
    now closed by construction: no `CTerm` can be built without discharging it. -/
structure CTerm {M V : Type} (Γm : FoldMonoid M) : Type where
  /-- The underlying term — `denote`, `Term.cell`, and every D/M theorem about
      it are `Witness.Grammar`'s own, unchanged. -/
  term : @Term Entry Context M Γm V
  /-- The proof the tag cannot lie about: `term`'s cell names exactly the
      certifiability its denotation actually has. -/
  honest : certSignature term.cell (denote Context term)

variable {M V : Type} {Γm : FoldMonoid M}

/-- **Behavioral nominative adequacy, all three axes.** A `CTerm`'s tag names
    its denotation's exact cell: the D/M half is `Witness.Grammar`'s own
    `term_cell_positive_sound`, reused verbatim; the certifiability half is
    exactly `t.honest`, the proof obligation every `CTerm` already discharges
    at construction. Assembling them costs no new proof — which is the point:
    the load-bearing content lives in the six inhabitants below, not here. -/
theorem CTerm_adequate (t : CTerm (V := V) Γm) :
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
    `[a, b)` of the record. `TrichotomyComp.inclusionClaim_computableMembership`
    is NOT reusable here — `inclusionClaim` reads the whole, unboundedly long
    record, and no `checkedFixed` term can denote it: `checkedFixed`'s `a`/`b`
    are term FIELDS, fixed before any `w` is supplied, so they can never track
    `w`'s own length. This is the honest report of that gap and its fix: the
    fixed-window analogue, built from the identical primitive
    (`TrichotomyComp.entryMemComputable`) `inclusionClaim_computableMembership`
    itself is built from. -/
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
    window `[0, 1)`. `Effective.NonCertifiable.stuckClaim` itself (`∃ e ∈ w,
    Diverges e`, unwindowed) is NOT a `checkedFixed`/`uncheckedFixed` term's
    denotation for the same structural reason `inclusionClaim` is not — the
    report `row1Term`'s doc comment already makes. This is the honest
    fixed-window analogue: reusing `Effective.NonCertifiable.Diverges`
    directly, and its non-certifiability proved by the identical
    halting-problem restriction `stuckClaim_not_computableMembership` uses,
    now against the single-entry window rather than the whole record. -/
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

theorem row4_honest :
    certSignature (Entry := Entry) (Context := Context) .row4
      (denote Context (row4Term (Entry := Entry))) :=
  ⟨row4_det, not_computableMembership_congr row4_proj_iff row4_not_computableMembership⟩

def row4CTerm : @CTerm Entry Context _ _ (Record Entry) Prop (listMonoid Entry) where
  term := row4Term (Entry := Entry)
  honest := row4_honest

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

theorem row6_honest :
    certSignature (Entry := Entry) (Context := Context) .row6
      (denote Context (row6Term (Entry := Entry))) :=
  ⟨row6_det, not_computableMembership_congr row6_proj_iff
    (Effective.NonCertifiable.unsettledClaim_not_computableMembership Context)⟩

def row6CTerm : @CTerm Entry Context _ _ (Record Entry) Prop (listMonoid Entry) where
  term := row6Term (Entry := Entry)
  honest := row6_honest

end UnsettledRow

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
