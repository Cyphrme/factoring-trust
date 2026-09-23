import Effective.HonestGrammar
import Witness.PositionalGrammar

/-!
# Effective.PositionalHonest — positional tags cannot overclaim

`Effective.HonestGrammar` proves, for the position-free grammar
`Witness.Grammar.Term`, that a tag never asserts more verifiability than its
denotation has: determination and monotonicity by construction
(`Witness.Grammar.term_cell_positive_sound`), certifiability because a checked
term carries a computable-membership proof (`CTerm`, `CTerm_no_overclaim`), and
over an alphabet that can name programs, a claim with no computable checker
cannot be *honestly* tagged "checked": the attempts `row1OverclaimAttempt`/
`row3OverclaimAttempt` carry the tag, and `row1_cannot_overclaim`/
`row3_cannot_overclaim` show no `CTerm` carries them.
This module states the same results for the positional grammar
`Witness.PositionalGrammar.PositionalTerm`. The flat results are the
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
positional counterpart to declare. `CTerm` is the flat module's refinement
subtype over `PositionalTerm`, and `CTerm_no_overclaim` is again the two
halves paired.

The witnesses come through `Witness.PositionalGrammar.ofFlat`. The positional
reading of a flat term denotes that term's window being a window (`Ordered`)
conjoined with the flat denotation (`denote_ofFlat_iff`). `Ordered` compares a
window's bounds, or a bound with the record's length, so it is computable
(`ordered_computable`). A computable conjunct preserves computable membership
(`computableMembership_and`), so every honest flat `CTerm` reads as an honest
positional one (`CTerm.ofFlat`), with no hypothesis beyond the flat term's own.
Rows 1 and 3 are the rows where `certSignature` demands a proof, and
`row1CTerm`/`row3CTerm` are the flat module's witnesses at those rows, read
this way. The other four rows ask for nothing, so any term inhabits them.

The overclaim attempts are the flat ones read through `ofFlat`. Their windows
are windows on every record (`[0, 1)` and `[0, now)`), so their positional
and flat denotations agree pointwise (`denote_ofFlat`). `certSignature`
transports along pointwise agreement (`certSignature_congr`), so the flat
refutations carry over unchanged.
-/

namespace Effective.PositionalHonest

open EonEalm TrichotomyComp Instance.QueryProof
open Witness.Positional
open Witness.Grammar (Term Cell)
open Witness.PositionalGrammar (PositionalTerm denote ofFlat Ordered)
open Effective.HonestGrammar (certSignature computableMembership_congr)

variable {Entry Context : Type}

/-! ## The positive half, over the positional grammar -/

/-- **The positive half, positionally.** Every positional term's denotation
    satisfies the positive signature its own tag names
    (`Witness.Grammar.Cell.positiveSignature`, the same six rows). This holds
    for every instantiation of the term's fields. It is the positional form of
    `Witness.Grammar.term_cell_positive_sound`, which is the position-blind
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
    denote Context (ofFlat t) w ξ ↔ Ordered t w ∧ Witness.Grammar.denote Context t w ξ := by
  by_cases hord : Ordered t w
  · rw [Witness.PositionalGrammar.denote_ofFlat t w ξ hord]
    exact ⟨fun h => ⟨hord, h⟩, fun h => h.2⟩
  · exact ⟨fun h => absurd h (Witness.PositionalGrammar.denote_ofFlat_not_ordered t w ξ hord),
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

/-- A computable conjunct preserves computable membership. The checker
    evaluates the conjunct beside the original checker, on the same
    certificate. -/
theorem computableMembership_and {χ ψ : Record Entry → Prop} (hχ : ComputablePred χ)
    (hψ : ComputableMembership ψ) : ComputableMembership (fun w => χ w ∧ ψ w) := by
  obtain ⟨W, hW, Chk, hChk, hiff⟩ := hψ
  refine ⟨W, hW, fun w c => χ w ∧ Chk w c,
    ComputablePred.and (ComputablePred.comp hχ Computable.fst) hChk, fun w => ?_⟩
  show χ w ∧ ψ w ↔ ∃ c, χ w ∧ Chk w c
  rw [hiff w]
  exact ⟨fun ⟨hx, c, hc⟩ => ⟨c, hx, hc⟩, fun ⟨c, hx, hc⟩ => ⟨hx, c, hc⟩⟩

variable [Nonempty Context]

/-- `certSignature` transports along pointwise agreement of denotations. -/
theorem certSignature_congr {c : Cell} {φ ψ : Claim Entry Context} (h : ∀ w ξ, φ w ξ ↔ ψ w ξ)
    (hs : certSignature c ψ) : certSignature c φ := by
  cases c
  case row1 | row3 =>
    obtain ⟨hd, hcm⟩ := hs
    exact ⟨fun w ξ ξ' => (h w ξ).trans ((hd w ξ ξ').trans (h w ξ').symm),
      computableMembership_congr (fun w => h w _) hcm⟩
  all_goals trivial

/-- **Honest flat tags stay honest positionally.** If a flat term's tag meets
    `certSignature` at its flat denotation, its positional reading's tag meets
    it at the positional denotation. The row is preserved (`ofFlat_cell`), and
    the positional denotation is the flat one under the computable conjunct
    `Ordered` (`denote_ofFlat_iff`, `ordered_computable`,
    `computableMembership_and`). -/
theorem certSignature_ofFlat (t : @Term Entry Context M' Γflat V)
    (hs : certSignature t.cell (Witness.Grammar.denote Context t)) :
    certSignature (ofFlat t).cell (denote Context (ofFlat t)) := by
  rw [Witness.PositionalGrammar.ofFlat_cell]
  revert hs
  cases t.cell
  case row1 | row3 =>
    rintro ⟨hd, hcm⟩
    exact ⟨fun w ξ ξ' => by rw [denote_ofFlat_iff, denote_ofFlat_iff, hd w ξ ξ'],
      computableMembership_congr (fun w => denote_ofFlat_iff t w _)
        (computableMembership_and (ordered_computable t) hcm)⟩
  all_goals exact fun _ => trivial

end Bridge

/-! ## `CTerm` — a positional term whose tag cannot overclaim -/

section CTermCore

variable [Nonempty Context] [Primcodable Entry]

/-- A `Witness.PositionalGrammar.PositionalTerm`, refined by a proof that its
    own tag's cell agrees with `certSignature` at its denotation. This is
    `Effective.HonestGrammar.CTerm` over the positional grammar, the same one
    field: no positional term tagged "checked" becomes a `CTerm` without a
    computable-membership proof for its determined projection. -/
structure CTerm {M : Nat → Nat → Type} (Γm : PositionalMonoid M) (V : Type) : Type where
  /-- The underlying positional term. -/
  term : @PositionalTerm Entry Context M Γm V
  /-- A computable-membership proof on Rows 1 and 3, none on the others. -/
  honest : certSignature term.cell (denote Context term)

/-- **No-overclaiming, all three axes, positionally.** A positional `CTerm`'s
    tag never asserts more verifiability than its denotation has. Where it
    says "determined" or "monotone", the denotation is
    (`term_cell_positive_sound`). Where it says "checked", the denotation's
    determined projection has a computable-membership checker (`t.honest`).
    A tag's "no" is not required to hold, exactly as for the flat grammar.
    `Effective.HonestGrammar.CTerm_no_overclaim` is the position-blind
    case. -/
theorem CTerm_no_overclaim {M : Nat → Nat → Type} {Γm : PositionalMonoid M} {V : Type}
    (t : CTerm (Entry := Entry) (Context := Context) Γm V) :
    Cell.positiveSignature t.term.cell (denote Context t.term) ∧
      certSignature (Entry := Entry) (Context := Context) t.term.cell (denote Context t.term) :=
  ⟨term_cell_positive_sound t.term, t.honest⟩

/-- Every honest flat `CTerm` read as an honest positional one, over
    `Witness.Positional.flat`, with no hypothesis beyond the flat term's own
    (`certSignature_ofFlat`). -/
def CTerm.ofFlat {M' V : Type} {Γflat : FoldMonoid M'}
    (t : @Effective.HonestGrammar.CTerm Entry Context _ _ M' V Γflat) :
    CTerm (Entry := Entry) (Context := Context) (flat Γflat) V where
  term := Witness.PositionalGrammar.ofFlat t.term
  honest := certSignature_ofFlat t.term t.honest

/-- **Row 1's honest witness, positionally.** Whether entry `e` lies in the
    window `[a, b)`: `Effective.HonestGrammar.row1CTerm` read through
    `CTerm.ofFlat`, for every `e`, `a` and `b`. -/
def row1CTerm (e : Entry) (a b : Nat) :
    CTerm (Entry := Entry) (Context := Context) (flat (listMonoid Entry)) Prop :=
  CTerm.ofFlat (Effective.HonestGrammar.row1CTerm e a b)

/-- **Row 3's honest witness, positionally.** Whether entry `e` is absent
    from the record: `Effective.HonestGrammar.row3CTerm` read through
    `CTerm.ofFlat`. -/
def row3CTerm (e : Entry) :
    CTerm (Entry := Entry) (Context := Context) (flat (listMonoid Entry)) Prop :=
  CTerm.ofFlat (Effective.HonestGrammar.row3CTerm e)

end CTermCore

/-! ## A checker-less claim cannot be tagged "checked" -/

section Overclaiming

variable [Nonempty Context] [Denumerable Entry]

/-- `Effective.HonestGrammar.row1OverclaimAttempt` read positionally: a Row 1
    tag over "some entry of `[0, 1)` names a diverging program". -/
def row1OverclaimAttempt :
    @PositionalTerm Entry Context (fun _ _ => Record Entry) (flat (listMonoid Entry)) Prop :=
  ofFlat Effective.HonestGrammar.row1OverclaimAttempt

/-- **No-overclaiming, exhibited, positionally.** `row1OverclaimAttempt` is
    tagged "checked" (Row 1), but its denotation has no computable-membership
    checker, so `certSignature .row1` fails there and no `CTerm` carries this
    term. Its window `[0, 1)` is a window, so its denotation agrees pointwise
    with the flat attempt's, and this is
    `Effective.HonestGrammar.row1_cannot_overclaim` through
    `certSignature_congr`. -/
theorem row1_cannot_overclaim :
    ¬ certSignature (Entry := Entry) (Context := Context) .row1
      (denote Context (row1OverclaimAttempt (Entry := Entry))) := fun hs =>
  Effective.HonestGrammar.row1_cannot_overclaim (Entry := Entry) (Context := Context)
    (certSignature_congr (fun w ξ => (Witness.PositionalGrammar.denote_ofFlat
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
    (certSignature_congr (fun w ξ => (Witness.PositionalGrammar.denote_ofFlat
      Effective.HonestGrammar.row3OverclaimAttempt w ξ (Nat.zero_le w.length)).symm) hs)

end Overclaiming

end Effective.PositionalHonest
