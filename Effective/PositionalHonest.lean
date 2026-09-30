import Effective.HonestGrammar
import Monimic.PositionalGrammar

/-!
# Effective.PositionalHonest — positional tags cannot overclaim

`Effective.HonestGrammar` proves, for the position-free grammar
`Monimic.Grammar.Term`, that a tag never asserts more verifiability than its
denotation has: determination and monotonicity by construction
(`Monimic.Grammar.term_cell_positive_sound`), certifiability because a checked
term carries a computable certifiability proof (`HonestTerm`, `HonestTerm.no_overclaim`), and
over an alphabet that can name programs, a claim with no computable checker
cannot be *honestly* tagged "checked": the attempts `row1OverclaimAttempt`/
`row3OverclaimAttempt` carry the tag, and `row1_cannot_overclaim`/
`row3_cannot_overclaim` show no `HonestTerm` carries them.
This module states the same results for the positional grammar
`Monimic.PositionalGrammar.PositionalTerm`. The flat results are the
position-blind case, and the statements here have the flat ones' shape and
hypotheses.

## What is proved directly, and what comes through the bridge

The positive half (`term_cell_positive_sound`) is proved directly, by cases on
the term. It cannot come through the bridge, because a positional carrier
`M : Nat → Nat → Type` is in general no `ofFlat` image. The checked and
unchecked fixed rows denote `positionalWindowClaim`, whose `_determined`/
`_monotone` theorems close them; the world-read fixed row asks only
monotonicity, which `_monotone` gives at the context-fixed measure. The checked
and unchecked moving rows denote `positionalMovingClaim`, which ignores the
context by construction, so they are determined; the world-read moving row asks
nothing.

The certifiability half reuses `Effective.HonestGrammar.certSignature`
verbatim. It is a function of the row and the denotation only, so it has no
positional counterpart to declare. `HonestPositionalTerm` is the flat module's refinement
subtype over `PositionalTerm`, and `HonestPositionalTerm.no_overclaim` is again the two
halves paired.

The witnesses come through `Monimic.PositionalGrammar.ofFlat`. The positional
reading of a flat term denotes that term's window being a window (`Ordered`)
conjoined with the flat denotation (`denote_ofFlat_iff`). `Ordered` compares a
window's bounds, or a bound with the record's length, so it is computable
(`ordered_computable`). A computable conjunct preserves computable certifiability
(`certifiable_and_computable`), so every honest flat `HonestTerm` reads as an honest
positional one (`HonestPositionalTerm.ofFlat`), with no hypothesis beyond the flat term's own.
Rows 1 and 3 are the rows where `certSignature` demands a proof, and
`row1HonestTerm` is the flat module's witness at that row, read
this way. The other four rows ask for nothing, so any term inhabits them.

The overclaim attempts are the flat ones read through `ofFlat`. Their windows
are windows on every record (`[0, 1)` and `[0, now)`), so their positional
and flat denotations agree pointwise (`denote_ofFlat`). `certSignature`
transports along pointwise agreement (`certSignature_congr`), so the flat
refutations carry over unchanged.
-/

namespace Effective.PositionalHonest

open Factoring Effective Instance.QueryProof
open Monimic.Positional
open Monimic.Grammar (Term Cell)
open Monimic.PositionalGrammar (PositionalTerm denote ofFlat Ordered)
open Effective.HonestGrammar (certSignature)
open Monimic.Connectives (certifiable_congr)

variable {Entry Context : Type}

/-! ## The positive half, over the positional grammar -/

/-- **The positive half, positionally.** Every positional term's denotation
    satisfies the positive signature its own tag names
    (`Monimic.Grammar.Cell.positiveSignature`, the same six rows). This holds
    for every instantiation of the term's fields. It is the positional form of
    `Monimic.Grammar.term_cell_positive_sound`, which is the position-blind
    case. The fixed rows close by `positionalWindowClaim_determined` and
    `_monotone`, the world-read fixed row by the latter at the context-fixed
    measure, the checked and unchecked moving rows because
    `positionalMovingClaim` ignores the context, and the world-read moving row
    because its row asks nothing. -/
theorem term_cell_positive_sound {M : Nat → Nat → Type} {Γm : PositionalMonoid M} {V : Type}
    (t : @PositionalTerm Entry Context M Γm V) :
    Cell.positiveSignature t.cell (denote Context t) := by
  cases t with
  | checkedFixed μ finalize a b v =>
      exact ⟨Instance.PositionalWindow.positionalWindowClaim_determined Γm Context μ finalize a b v,
        Instance.PositionalWindow.positionalWindowClaim_monotone Γm Context μ finalize a b v⟩
  | uncheckedFixed μ finalize a b v =>
      exact ⟨Instance.PositionalWindow.positionalWindowClaim_determined Γm Context μ finalize a b v,
        Instance.PositionalWindow.positionalWindowClaim_monotone Γm Context μ finalize a b v⟩
  | checkedMoving μ finalize a v => exact fun _ _ _ => Iff.rfl
  | uncheckedMoving μ finalize a v => exact fun _ _ _ => Iff.rfl
  | worldFixed μ finalize a b v =>
      exact fun w w' ξ hφ hext =>
        Instance.PositionalWindow.positionalWindowClaim_monotone Γm Context
          (fun i e => μ i e ξ) finalize a b v w w' ξ hφ hext
  | worldMoving _ _ _ _ => trivial

/-! ## The flat bridge, at every record -/

section Bridge

variable {M' V : Type} {Γflat : FoldMonoid M'}

/-- The positional reading of a flat term denotes the flat claim restricted
    to records on which the term's window is a window. `denote_ofFlat` gives
    the agreement where `Ordered` holds and `denote_ofFlat_not_ordered` gives
    the empty denotation where it fails. -/
theorem denote_ofFlat_iff (t : @Term Entry Context M' Γflat V) (w : Record Entry) (ξ : Context) :
    denote Context (ofFlat t) w ξ ↔ Ordered t w ∧ Monimic.Grammar.denote Context t w ξ := by
  by_cases hord : Ordered t w
  · rw [Monimic.PositionalGrammar.denote_ofFlat t w ξ hord]
    exact ⟨fun h => ⟨hord, h⟩, fun h => h.2⟩
  · exact ⟨fun h => absurd h (Monimic.PositionalGrammar.denote_ofFlat_not_ordered t w ξ hord),
      fun h => absurd h.1 hord⟩

variable [Primcodable Entry]

/-- A flat term's window condition is computable in the record: a comparison
    of two constants for the fixed rows, and of a constant with the record's
    length for the moving rows. -/
theorem ordered_computable (t : @Term Entry Context M' Γflat V) :
    ComputablePred (fun w : Record Entry => Ordered t w) := by
  have hconst : ∀ a b : Nat, ComputablePred (fun _ : Record Entry => a ≤ b) := fun a b => by
    have h := ComputablePred.comp (PrimrecPred.computablePred Primrec.nat_le)
      (Computable.pair (Computable.const (α := Record Entry) a) (Computable.const b))
    exact h
  have hlen : ∀ a : Nat, ComputablePred (fun w : Record Entry => a ≤ w.length) := fun a => by
    have h := ComputablePred.comp (PrimrecPred.computablePred Primrec.nat_le)
      (Computable.pair (Computable.const a) (Primrec.list_length (α := Entry)).to_comp)
    exact h
  cases t with
  | checkedFixed _ _ a b _ => exact hconst a b
  | uncheckedFixed _ _ a b _ => exact hconst a b
  | worldFixed _ _ a b _ => exact hconst a b
  | checkedMoving _ _ a _ => exact hlen a
  | uncheckedMoving _ _ a _ => exact hlen a
  | worldMoving _ _ a _ => exact hlen a

/-- A computable conjunct preserves computable certifiability. The checker
    evaluates the conjunct beside the original checker, on the same
    certificate. -/
theorem certifiable_and_computable {X : Type} {χ : Record Entry → Prop}
    {ψ : Record Entry → X → Prop} (hχ : ComputablePred χ)
    (hψ : Factoring.Certifiable computable (inferInstance : Primcodable (Record Entry)) ψ) :
    Factoring.Certifiable computable (inferInstance : Primcodable (Record Entry))
      (fun w ξ => χ w ∧ ψ w ξ) := by
  obtain ⟨W, hW, Chk, hChk, hiff⟩ := hψ
  refine ⟨W, hW, fun w c => χ w ∧ Chk w c,
    ComputablePred.and (ComputablePred.comp hχ Computable.fst) hChk, fun w ξ => ?_⟩
  show χ w ∧ ψ w ξ ↔ ∃ c, χ w ∧ Chk w c
  rw [hiff w ξ]
  exact ⟨fun ⟨hx, c, hc⟩ => ⟨c, hx, hc⟩, fun ⟨c, hx, hc⟩ => ⟨hx, c, hc⟩⟩

/-- `certSignature` transports along pointwise agreement of denotations. -/
theorem certSignature_congr {c : Cell} {φ ψ : Claim Entry Context} (h : ∀ w ξ, φ w ξ ↔ ψ w ξ)
    (hs : certSignature c ψ) : certSignature c φ := by
  cases c
  case row1 | row3 => exact certifiable_congr h hs
  all_goals trivial

/-- **Honest flat tags stay honest positionally.** If a flat term's tag meets
    `certSignature` at its flat denotation, its positional reading's tag meets
    it at the positional denotation. The row is preserved (`ofFlat_cell`), and
    the positional denotation is the flat one under the computable conjunct
    `Ordered` (`denote_ofFlat_iff`, `ordered_computable`,
    `certifiable_and_computable`). -/
theorem certSignature_ofFlat (t : @Term Entry Context M' Γflat V)
    (hs : certSignature t.cell (Monimic.Grammar.denote Context t)) :
    certSignature (ofFlat t).cell (denote Context (ofFlat t)) := by
  rw [Monimic.PositionalGrammar.ofFlat_cell]
  revert hs
  cases t.cell
  case row1 | row3 =>
    exact fun hs => certifiable_congr (denote_ofFlat_iff t)
      (certifiable_and_computable (ordered_computable t) hs)
  all_goals exact fun _ => trivial

end Bridge

/-! ## `HonestPositionalTerm` — a positional term whose tag cannot overclaim -/

section HonestPositionalTermCore

variable [Primcodable Entry]

/-- A `Monimic.PositionalGrammar.PositionalTerm`, refined by a proof that its
    own tag's cell agrees with `certSignature` at its denotation. This is
    `Effective.HonestGrammar.HonestTerm` over the positional grammar, the same one
    field: no positional term tagged "checked" becomes a `HonestPositionalTerm` without a
    computable certifiability proof for its denotation. -/
structure HonestPositionalTerm {M : Nat → Nat → Type} (Γm : PositionalMonoid M) (V : Type) : Type where
  /-- The underlying positional term. -/
  term : @PositionalTerm Entry Context M Γm V
  /-- A computable certifiability proof on Rows 1 and 3, none on the others. -/
  honest : certSignature term.cell (denote Context term)

/-- **No-overclaiming, all three axes, positionally.** A positional `HonestPositionalTerm`'s
    tag never asserts more verifiability than its denotation has. Where it
    says "determined" or "monotone", the denotation is
    (`term_cell_positive_sound`). Where it says "checked", a computable checker
    decides the denotation (`t.honest`).
    A tag's "no" is not required to hold, exactly as for the flat grammar.
    `Effective.HonestGrammar.HonestTerm.no_overclaim` is the position-blind
    case. -/
theorem HonestPositionalTerm.no_overclaim {M : Nat → Nat → Type} {Γm : PositionalMonoid M} {V : Type}
    (t : HonestPositionalTerm (Entry := Entry) (Context := Context) Γm V) :
    Cell.positiveSignature t.term.cell (denote Context t.term) ∧
      certSignature (Entry := Entry) (Context := Context) t.term.cell (denote Context t.term) :=
  ⟨term_cell_positive_sound t.term, t.honest⟩

/-- Every honest flat `HonestTerm` read as an honest positional one, over
    `Monimic.Positional.flat`, with no hypothesis beyond the flat term's own
    (`certSignature_ofFlat`). -/
def HonestPositionalTerm.ofFlat {M' V : Type} {Γflat : FoldMonoid M'}
    (t : @Effective.HonestGrammar.HonestTerm Entry Context _ M' V Γflat) :
    HonestPositionalTerm (Entry := Entry) (Context := Context) (flat Γflat) V where
  term := Monimic.PositionalGrammar.ofFlat t.term
  honest := certSignature_ofFlat t.term t.honest

/-- **Row 1's honest witness, positionally.** Whether entry `e` lies in the
    window `[a, b)`: `Effective.HonestGrammar.row1HonestTerm` read through
    `HonestPositionalTerm.ofFlat`, for every `e`, `a` and `b`. -/
def row1HonestTerm (e : Entry) (a b : Nat) :
    HonestPositionalTerm (Entry := Entry) (Context := Context) (flat (listMonoid Entry)) Prop :=
  HonestPositionalTerm.ofFlat (Effective.HonestGrammar.row1HonestTerm e a b)

end HonestPositionalTermCore

/-! ## A checker-less claim cannot be tagged "checked" -/

section Overclaiming

variable [Nonempty Context] [Denumerable Entry]

/-- `Effective.HonestGrammar.row1OverclaimAttempt` read positionally: a Row 1
    tag over "some entry of `[0, 1)` names a diverging program". -/
def row1OverclaimAttempt :
    @PositionalTerm Entry Context (fun _ _ => Record Entry) (flat (listMonoid Entry)) Prop :=
  ofFlat Effective.HonestGrammar.row1OverclaimAttempt

/-- **No-overclaiming, exhibited, positionally.** `row1OverclaimAttempt` is
    tagged "checked" (Row 1), but no computable checker decides its
    denotation, so `certSignature .row1` fails there and no `HonestPositionalTerm` carries this
    term. Its window `[0, 1)` is a window, so its denotation agrees pointwise
    with the flat attempt's, and this is
    `Effective.HonestGrammar.row1_cannot_overclaim` through
    `certSignature_congr`. -/
theorem row1_cannot_overclaim :
    ¬ certSignature (Entry := Entry) (Context := Context) .row1
      (denote Context (row1OverclaimAttempt (Entry := Entry))) := fun hs =>
  Effective.HonestGrammar.row1_cannot_overclaim (Entry := Entry) (Context := Context)
    (certSignature_congr (fun w ξ => (Monimic.PositionalGrammar.denote_ofFlat
      Effective.HonestGrammar.row1OverclaimAttempt w ξ (Nat.zero_le 1)).symm) hs)

/-- `Effective.HonestGrammar.row3OverclaimAttempt` read positionally: a Row 3
    tag over "every entry of the record names a diverging program". -/
def row3OverclaimAttempt :
    @PositionalTerm Entry Context (fun _ _ => Record Entry) (flat (listMonoid Entry)) Prop :=
  ofFlat Effective.HonestGrammar.row3OverclaimAttempt

/-- The Row 3 counterpart of `row1_cannot_overclaim`. The window `[0, now)`
    is a window on every record, so this is
    `Effective.HonestGrammar.row3_cannot_overclaim` through
    `certSignature_congr`. -/
theorem row3_cannot_overclaim :
    ¬ certSignature (Entry := Entry) (Context := Context) .row3
      (denote Context (row3OverclaimAttempt (Entry := Entry))) := fun hs =>
  Effective.HonestGrammar.row3_cannot_overclaim (Entry := Entry) (Context := Context)
    (certSignature_congr (fun w ξ => (Monimic.PositionalGrammar.denote_ofFlat
      Effective.HonestGrammar.row3OverclaimAttempt w ξ (Nat.zero_le w.length)).symm) hs)

end Overclaiming

end Effective.PositionalHonest
