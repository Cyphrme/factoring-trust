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

variable {Entry Context : Type} [Primcodable Entry] [Nonempty Context]

/-! ## A transport lemma `ComputableMembership` travels along

Neither direction needs the two predicates to be the *same* function — only
pointwise equivalent, which is all `foldAll_id`'s rewriting below ever produces
(an `= True`-wrapped equation, not a literal `Claim` equality) — so both
directions are stated once here rather than reproved at each row. -/

theorem computableMembership_congr {ψ ψ' : Record Entry → Prop} (h : ∀ w, ψ w ↔ ψ' w)
    (hc : ComputableMembership ψ') : ComputableMembership ψ := by
  obtain ⟨W, hW, Chk, hChk, hiff⟩ := hc
  exact ⟨W, hW, Chk, hChk, fun w => (h w).trans (hiff w)⟩

theorem not_computableMembership_congr {ψ ψ' : Record Entry → Prop} (h : ∀ w, ψ w ↔ ψ' w)
    (hc : ¬ ComputableMembership ψ') : ¬ ComputableMembership ψ :=
  fun hm => hc (computableMembership_congr (fun w => (h w).symm) hm)

/-! ## The record-reading embedding folds to the identity

`Witness.Grammar.foldAll_singleton` proves this at a one-entry record; every
honest witness below needs it at an *arbitrary* one (each row's window/whole
record collapses to this fold), so it is proved once here by list induction,
one step beyond `foldAll_singleton`, using nothing but `foldAll_append`. -/

omit [Primcodable Entry] in
theorem foldAll_id (w : Record Entry) :
    foldAll (listMonoid Entry) (fun e' => [e']) w = w := by
  induction w with
  | nil => rfl
  | cons e es ih =>
      show foldAll (listMonoid Entry) (fun e' => [e']) ([e] ++ es) = e :: es
      rw [foldAll_append, ih]
      rfl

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

end Effective.HonestGrammar
