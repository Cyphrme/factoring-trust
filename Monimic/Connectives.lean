import Monimic.Grammar
import Monimic.Composition

/-!
# Monimic.Connectives — a cell for every compound claim

`Monimic.Grammar` assigns a cell to every atomic query term; the claim grammar
also closes under `∧`, `∨` and `¬`. This module assigns a cell to every compound
by one rule computed from the parts' cells and proves the rule never
over-claims. It then proves where exactness fails and why: for `∧` and `∨` no
summary of the parts short of the parts themselves gives even one bit of the
compound's cell, while for `¬` the failure is the cell's own, and adding two
bits makes negation exact.

## A cell is three guarantee bits

Each of the six rows guarantees a subset of three properties: determination,
certifiability, and monotonicity (`Cell.det`, `Cell.cert`, `Cell.mono`).
Certifiability here is of the claim over the record, a checker that reads the
record itself, not a bounded certificate over a commitment; no bit is a cost
claim. The certifiability bit names `Factoring.Certifiable`; a checker that
reads only the record already decides only determined claims
(`Factoring.Certifiable.determined`), so the bit is set only where the
determination bit is; the six rows are exactly the six bit triples with that
property, and `Cell.ofBits` reads a triple back as its row. `Holds S eR c φ`
says every bit `c` sets holds of `φ` at the stratum `S`; `Exact S eR c φ`
says `c` is `φ`'s cell, each bit set exactly when its property holds.

## The rule

* `∧` and `∨` take the meet: a bit is set when it is set in both parts
  (`Cell.meet`).
* `¬` keeps the determination bit and clears the other two (`Cell.neg`).
  Determination survives negation in both directions (`not_determined_iff`).
  Monotonicity does not: the negation of a monotone claim is monotone only when
  the claim is also antitone. Certifiability does not either at the computable
  stratum, where a certifiable claim is one whose projection is recursively
  enumerable, and the complement of a recursively enumerable set need not be
  one (`Effective.Connectives.not_optimal` exhibits a certifiable claim whose
  negation is not).

## Soundness, and what it needs of the stratum

`holds_and`, `holds_or` and `holds_not` state that the rule never over-claims:
if each part's cell holds of it, the rule's cell holds of the compound.
Determination and monotonicity need nothing. Certifiability under `∧` needs
the stratum's closure (`Stratum.Closed`): the compound's checker pairs the
parts' certificates and conjoins their checkers. Certifiability under `∨`
needs a checker that accepts either part's certificate, and `Stratum` has no
encoding of sums to build one from, so `holds_or` takes that closure as the
explicit hypothesis `CertifiableOr`. The oracle stratum meets it
(`oracle_certifiableOr`), as does the computable one
(`Effective.Connectives.computable_certifiableOr`). Negation needs nothing: its
rule asserts no certifiability.

## Atoms separate: `∧` and `∨` are inexact for every summary

No summary of a claim, into any type and of any size, determines even the
conjunction's determination bit unless the summary is injective, that is,
unless it remembers the claim itself (`and_det_summary_injective`). The same
holds of the conjunction's monotonicity bit (`and_mono_summary_injective`) and
of the disjunction's determination bit (`or_det_summary_injective`). The
mechanism is the point claim (`pointClaim w₀ ξ₀`, true at exactly one world).
Where `φ` holds at that world, `φ ∧ pointClaim w₀ ξ₀` is the point claim itself,
neither determined nor monotone; where it fails, the conjunction is false
everywhere, and so both. The compound's one bit therefore reads off `φ`'s value
at every world, and two claims with the same summary are equal.

`no_exact_rule`'s `∧` and `∨` legs follow: an exact rule would make the map
from a claim to its cell injective, yet a context-reading claim `κ` and its
negation share Row 2.

## Negation is exact once the cell carries two more bits

The `¬` leg of `no_exact_rule` is a fact about `Cell`, not about negation.
`¬` is unary, so the certifiability and monotonicity of `φ`'s negation are
properties of `φ` alone. A `NegCell` adds them to `φ`'s cell as two bits, and
negation then acts on the resulting five bits by a fixed permutation: it keeps
determination and swaps certifiability and monotonicity each with its
negation's (`NegCell.neg`, an involution, `NegCell.neg_neg`). That rule is
exact (`exact_not_rule`). Under `Cell` alone, `κ` and `κ ∨ (the record is
non-empty)` share Row 2 while their negations differ in monotonicity; the
fifth bit records that difference. No such closure exists for `∧` or `∨`: the
compound's bits depend on a second claim that varies independently of the
first, and by the atoms lemmas nothing short of the claim itself suffices.
-/

namespace Monimic.Grammar

/-! ## A cell's three bits -/

/-- The determination bit: set on Rows 1, 3, 4 and 6. -/
def Cell.det : Cell → Bool
  | .row1 | .row3 | .row4 | .row6 => true
  | .row2 | .row5 => false

/-- The certifiability bit: set on Rows 1 and 3, the checked rows. It names
    certifiability of the claim over the record, not a bounded certificate
    over a commitment. -/
def Cell.cert : Cell → Bool
  | .row1 | .row3 => true
  | .row2 | .row4 | .row5 | .row6 => false

/-- The monotonicity bit: set on Rows 1, 2 and 4. -/
def Cell.mono : Cell → Bool
  | .row1 | .row2 | .row4 => true
  | .row3 | .row5 | .row6 => false

/-- The row with the given bits. A certifiability bit without the determination
    bit is dropped, since certifiability is stated at the determined
    projection. -/
def Cell.ofBits : Bool → Bool → Bool → Cell
  | true, true, true => .row1
  | false, _, true => .row2
  | true, true, false => .row3
  | true, false, true => .row4
  | false, _, false => .row5
  | true, false, false => .row6

/-- **The six rows are the bit triples whose certifiability bit implies the
    determination bit.** Of the eight triples, the two pairing certifiability
    with its absence of determination are no row's, since a checker reading
    only the record decides only determined claims
    (`Factoring.Certifiable.determined`); `Effective.Cells.cells_realized`
    shows the claims realize exactly these six. -/
theorem Cell.bits_iff (d c m : Bool) :
    (∃ x : Cell, x.det = d ∧ x.cert = c ∧ x.mono = m) ↔ (c = true → d = true) := by
  refine ⟨fun ⟨x, hd, hc, hm⟩ => ?_, fun h => ⟨Cell.ofBits d c m, ?_⟩⟩
  · subst hd hc; cases x <;> decide
  · cases d <;> cases c <;> cases m <;> simp_all [Cell.ofBits, Cell.det, Cell.cert, Cell.mono]

/-- The rule for `∧` and `∨`: a bit is set when both parts set it. -/
def Cell.meet (a b : Cell) : Cell :=
  Cell.ofBits (a.det && b.det) (a.cert && b.cert) (a.mono && b.mono)

/-- The rule for `¬`: determination is kept, certifiability and monotonicity
    are cleared. Certifiability is of the claim over the record, not a
    bounded certificate over a commitment, and it is cleared because the
    complement of a certifiable claim need not be certifiable, whatever the
    commitment binds. -/
def Cell.neg (a : Cell) : Cell := Cell.ofBits a.det false false

/-- `a` asserts no bit `b` does not. -/
def Cell.le (a b : Cell) : Prop :=
  (a.det = true → b.det = true) ∧ (a.cert = true → b.cert = true) ∧
    (a.mono = true → b.mono = true)

@[simp] theorem Cell.meet_det (a b : Cell) : (a.meet b).det = (a.det && b.det) := by
  cases a <;> cases b <;> rfl

@[simp] theorem Cell.meet_cert (a b : Cell) : (a.meet b).cert = (a.cert && b.cert) := by
  cases a <;> cases b <;> rfl

@[simp] theorem Cell.meet_mono (a b : Cell) : (a.meet b).mono = (a.mono && b.mono) := by
  cases a <;> cases b <;> rfl

/-- Row 1 sets every bit, so it is the meet's unit. -/
@[simp] theorem Cell.meet_row1 (a : Cell) : a.meet .row1 = a := by cases a <;> rfl

@[simp] theorem Cell.row1_meet (a : Cell) : Cell.meet .row1 a = a := by cases a <;> rfl

@[simp] theorem Cell.neg_det (a : Cell) : a.neg.det = a.det := by cases a <;> rfl

@[simp] theorem Cell.neg_cert (a : Cell) : a.neg.cert = false := by cases a <;> rfl

@[simp] theorem Cell.neg_mono (a : Cell) : a.neg.mono = false := by cases a <;> rfl

/-- `Cell.ofBits` reads back exactly the bits it is given, whenever they are a
    row's: the certifiability bit implies the determination bit. -/
theorem Cell.ofBits_bits {d c m : Bool} (h : c = true → d = true) :
    (Cell.ofBits d c m).det = d ∧ (Cell.ofBits d c m).cert = c ∧ (Cell.ofBits d c m).mono = m := by
  cases d <;> cases c <;> cases m <;> simp_all [Cell.ofBits, Cell.det, Cell.cert, Cell.mono]

/-- A cell is its three bits: two cells with the same bits are the same row. -/
theorem Cell.ext_bits {a b : Cell} (hd : a.det = b.det) (hc : a.cert = b.cert)
    (hm : a.mono = b.mono) : a = b := by
  cases a <;> cases b <;> simp_all [Cell.det, Cell.cert, Cell.mono]

end Monimic.Grammar

namespace Monimic.Connectives

open Factoring Monimic.Grammar Monimic.Composition

universe u

variable {Entry Context : Type}

/-! ## What a cell asserts of a claim, at a stratum -/

section Semantics

variable (S : Stratum.{u}) (eR : S.Enc (Record Entry))

/-- Every bit `c` sets holds of `φ`: the cell may under-claim, never
    over-claim. -/
def Holds (c : Cell) (φ : Claim Entry Context) : Prop :=
  (c.det = true → Factoring.Determined φ) ∧
    (c.cert = true → Factoring.Certifiable S eR φ) ∧
    (c.mono = true → Factoring.Monotone (prefixGrowth Entry) φ)

/-- `c` is `φ`'s cell: each bit is set exactly when its property holds of `φ`. -/
def Exact (c : Cell) (φ : Claim Entry Context) : Prop :=
  (Factoring.Determined φ ↔ c.det = true) ∧
    (Factoring.Certifiable S eR φ ↔ c.cert = true) ∧
    (Factoring.Monotone (prefixGrowth Entry) φ ↔ c.mono = true)

variable {S eR}

/-- A cell that holds of a claim asserts no more than the claim's exact cell. -/
theorem Holds.le_of_exact {c d : Cell} {φ : Claim Entry Context} (h : Holds S eR c φ)
    (he : Exact S eR d φ) : c.le d :=
  ⟨fun hc => he.1.mp (h.1 hc), fun hc => he.2.1.mp (h.2.1 hc),
    fun hc => he.2.2.mp (h.2.2 hc)⟩

/-- An undetermined, monotone claim's cell is Row 2 at every stratum: its
    certifiability bit is clear because certifiability presupposes
    determination. -/
theorem exact_row2 {φ : Claim Entry Context} (hnd : ¬ Factoring.Determined φ) (hm : Factoring.Monotone (prefixGrowth Entry) φ) :
    Exact S eR .row2 φ :=
  ⟨⟨fun h => absurd h hnd, fun h => nomatch h⟩, ⟨fun hc => absurd hc.determined hnd,
    fun h => nomatch h⟩, ⟨fun _ => rfl, fun _ => hm⟩⟩

/-- Every claim has an exact cell: its three bits, read back as a row. The
    bits are a row's because certifiability entails determination
    (`Factoring.Certifiable.determined`). -/
theorem exists_exact (φ : Claim Entry Context) : ∃ c, Exact S eR c φ := by
  classical
  obtain ⟨hd, hc, hm⟩ := Cell.ofBits_bits (d := decide (Factoring.Determined φ))
    (c := decide (Factoring.Certifiable S eR φ))
    (m := decide (Factoring.Monotone (prefixGrowth Entry) φ))
    (fun h => decide_eq_true (of_decide_eq_true h).determined)
  exact ⟨_, by rw [hd]; exact (decide_eq_true_iff).symm, by rw [hc]; exact (decide_eq_true_iff).symm,
    by rw [hm]; exact (decide_eq_true_iff).symm⟩

/-- A claim has one exact cell. -/
theorem Exact.unique {c d : Cell} {φ : Claim Entry Context} (hc : Exact S eR c φ)
    (hd : Exact S eR d φ) : c = d :=
  Cell.ext_bits (Bool.eq_iff_iff.mpr (hc.1.symm.trans hd.1))
    (Bool.eq_iff_iff.mpr (hc.2.1.symm.trans hd.2.1))
    (Bool.eq_iff_iff.mpr (hc.2.2.symm.trans hd.2.2))

end Semantics

/-! ## Certifiability under the connectives -/

section Certifiability

variable {S : Stratum.{u}} {eR : S.Enc (Record Entry)}

/-- Certifiability transports along pointwise agreement of claims. -/
theorem certifiable_congr {X : Type} {φ ψ : Record Entry → X → Prop}
    (h : ∀ w ξ, φ w ξ ↔ ψ w ξ) (hc : Factoring.Certifiable S eR ψ) :
    Factoring.Certifiable S eR φ := by
  obtain ⟨W, eW, Chk, hChk, hiff⟩ := hc
  exact ⟨W, eW, Chk, hChk, fun w ξ => (h w ξ).trans (hiff w ξ)⟩

/-- **Certifiability closes under `∧` at every closed stratum.** The checker
    takes a pair of certificates and conjoins the parts' checkers, each
    reindexed along a projection. -/
theorem certifiable_and (hS : S.Closed) {X : Type} {φ ψ : Record Entry → X → Prop}
    (h₁ : Factoring.Certifiable S eR φ) (h₂ : Factoring.Certifiable S eR ψ) :
    Factoring.Certifiable S eR (fun w ξ => φ w ξ ∧ ψ w ξ) := by
  obtain ⟨W₁, e₁, C₁, hC₁, hi₁⟩ := h₁
  obtain ⟨W₂, e₂, C₂, hC₂, hi₂⟩ := h₂
  refine ⟨W₁ × W₂, S.prod e₁ e₂, fun w t => C₁ w t.1 ∧ C₂ w t.2, ?_, fun w ξ => ?_⟩
  · exact hS.dec_and
      (hS.dec_comp (f := fun p : Record Entry × (W₁ × W₂) => (p.1, p.2.1)) hC₁
        (hS.fn_pair hS.fn_fst (hS.fn_comp hS.fn_fst hS.fn_snd)))
      (hS.dec_comp (f := fun p : Record Entry × (W₁ × W₂) => (p.1, p.2.2)) hC₂
        (hS.fn_pair hS.fn_fst (hS.fn_comp hS.fn_snd hS.fn_snd)))
  · show φ w ξ ∧ ψ w ξ ↔ ∃ t : W₁ × W₂, C₁ w t.1 ∧ C₂ w t.2
    rw [hi₁, hi₂]
    exact ⟨fun ⟨⟨t₁, h₁⟩, ⟨t₂, h₂⟩⟩ => ⟨(t₁, t₂), h₁, h₂⟩,
      fun ⟨t, h₁, h₂⟩ => ⟨⟨t.1, h₁⟩, ⟨t.2, h₂⟩⟩⟩

variable (S eR) in
/-- Certifiability closes under `∨` in `S`: the hypothesis `holds_or` takes.
    `Stratum` encodes pairs but not sums, so the checker accepting either
    part's certificate cannot be built from `Stratum.Closed`. -/
def CertifiableOr : Prop :=
  ∀ (X : Type) (φ ψ : Record Entry → X → Prop), Factoring.Certifiable S eR φ →
    Factoring.Certifiable S eR ψ → Factoring.Certifiable S eR (fun w ξ => φ w ξ ∨ ψ w ξ)

/-- The oracle stratum meets `CertifiableOr`: there certifiability is
    determination (`Factoring.oracle_certifiable_iff`), which `∨` keeps. -/
theorem oracle_certifiableOr : CertifiableOr (Entry := Entry) oracle () :=
  fun _ _ _ h₁ h₂ => (Factoring.oracle_certifiable_iff _).mpr fun w ξ ξ' =>
    or_congr (h₁.determined w ξ ξ') (h₂.determined w ξ ξ')

end Certifiability

/-! ## Soundness: the rule never over-claims -/

section Soundness

variable {S : Stratum.{u}} {eR : S.Enc (Record Entry)} {a b : Cell}
  {φ ψ : Claim Entry Context}

/-- **`∧` is sound at the meet.** If `a` holds of `φ` and `b` of `ψ`, their
    meet holds of `φ ∧ ψ`, at every closed stratum. -/
theorem holds_and (hS : S.Closed) (ha : Holds S eR a φ) (hb : Holds S eR b ψ) :
    Holds S eR (a.meet b) (Claim.and φ ψ) := by
  obtain ⟨ad, ac, am⟩ := ha
  obtain ⟨bd, bc, bm⟩ := hb
  simp only [Holds, Cell.meet_det, Cell.meet_cert, Cell.meet_mono, Bool.and_eq_true]
  refine ⟨fun h => and_determined (ad h.1) (bd h.2), fun h => ?_,
    fun h => and_monotone (am h.1) (bm h.2)⟩
  exact certifiable_and hS (ac h.1) (bc h.2)

/-- **`∨` is sound at the meet**, at every stratum where certifiability closes
    under `∨`. -/
theorem holds_or (hS : CertifiableOr S eR) (ha : Holds S eR a φ) (hb : Holds S eR b ψ) :
    Holds S eR (a.meet b) (Claim.or φ ψ) := by
  obtain ⟨ad, ac, am⟩ := ha
  obtain ⟨bd, bc, bm⟩ := hb
  simp only [Holds, Cell.meet_det, Cell.meet_cert, Cell.meet_mono, Bool.and_eq_true]
  refine ⟨fun h => or_determined (ad h.1) (bd h.2), fun h => ?_,
    fun h => or_monotone (am h.1) (bm h.2)⟩
  exact hS _ _ _ (ac h.1) (bc h.2)

/-- **`¬` is sound at `Cell.neg`**, at every stratum, closed or not: the rule
    asserts only determination, which negation preserves. -/
theorem holds_not (ha : Holds S eR a φ) : Holds S eR a.neg (Claim.not φ) := by
  simp only [Holds, Cell.neg_det, Cell.neg_cert, Cell.neg_mono]
  exact ⟨fun h => not_determined_iff.mpr (ha.1 h), (fun h => nomatch h), (fun h => nomatch h)⟩

end Soundness

/-! ## Atoms separate -/

section Atoms

/-- The point claim: true at the world `(w₀, ξ₀)` and nowhere else. -/
def pointClaim (w₀ : Record Entry) (ξ₀ : Context) : Claim Entry Context :=
  fun w ξ => w = w₀ ∧ ξ = ξ₀

/-- A claim conjoined with a point claim is determined exactly when the claim
    fails at the point: where it holds, the conjunction is the point claim,
    which another context falsifies; where it fails, the conjunction is false
    everywhere. -/
theorem and_pointClaim_determined_iff (hnt : ∃ ξ ξ' : Context, ξ ≠ ξ')
    (φ : Claim Entry Context) (w₀ : Record Entry) (ξ₀ : Context) :
    Factoring.Determined (Claim.and φ (pointClaim w₀ ξ₀)) ↔ ¬ φ w₀ ξ₀ := by
  obtain ⟨ξ₁, ξ₂, hne⟩ := hnt
  refine ⟨fun hd hφ => ?_, fun hφ w ξ ξ' => ?_⟩
  · obtain ⟨ξ', hξ'⟩ : ∃ ξ', ξ' ≠ ξ₀ := by
      by_cases h : ξ₁ = ξ₀
      · exact ⟨ξ₂, fun h' => hne (h.trans h'.symm)⟩
      · exact ⟨ξ₁, h⟩
    exact hξ' ((hd w₀ ξ₀ ξ').mp ⟨hφ, rfl, rfl⟩).2.2
  · constructor <;> rintro ⟨h, rfl, rfl⟩ <;> exact absurd h hφ

/-- A claim conjoined with a point claim is monotone exactly when the claim
    fails at the point: the point claim is lost at the first entry appended. -/
theorem and_pointClaim_monotone_iff (e : Entry) (φ : Claim Entry Context)
    (w₀ : Record Entry) (ξ₀ : Context) :
    Factoring.Monotone (prefixGrowth Entry) (Claim.and φ (pointClaim w₀ ξ₀)) ↔ ¬ φ w₀ ξ₀ := by
  refine ⟨fun hm hφ => ?_, ?_⟩
  · have h := (hm w₀ (w₀ ++ [e]) ξ₀ ⟨hφ, rfl, rfl⟩ ⟨[e], rfl⟩).2.1
    simp at h
  · rintro hφ w w' ξ ⟨h, rfl, rfl⟩ _
    exact absurd h hφ

/-- Two claims agree at every world when some bit of their conjunctions with
    every point claim agrees and reads off the claim's value there. -/
private theorem eq_of_pointwise {B : Type} {β : Claim Entry Context → B}
    (bit : Claim Entry Context → Prop) (g : B → B → Prop)
    (hg : ∀ φ ψ, bit (Claim.and φ ψ) ↔ g (β φ) (β ψ))
    (hpt : ∀ φ w₀ ξ₀, bit (Claim.and φ (pointClaim w₀ ξ₀)) ↔ ¬ φ w₀ ξ₀)
    {φ φ' : Claim Entry Context} (h : β φ = β φ') : φ = φ' := by
  funext w₀ ξ₀
  have k : ¬ φ w₀ ξ₀ ↔ ¬ φ' w₀ ξ₀ :=
    (hpt φ w₀ ξ₀).symm.trans ((hg _ _).trans (h ▸ (hg _ _).symm) |>.trans (hpt φ' w₀ ξ₀))
  exact propext ⟨fun hx => Classical.byContradiction fun hn => k.mpr hn hx,
    fun hx => Classical.byContradiction fun hn => k.mp hn hx⟩

/-- **Atoms separate, for the determination bit of `∧`.** Over any context
    type with two distinct contexts, if a conjunction's determination is any
    function `g` of its parts' summaries `β`, into any type, then `β` is
    injective: the summary is the claim itself. -/
theorem and_det_summary_injective {B : Type} (hnt : ∃ ξ ξ' : Context, ξ ≠ ξ')
    (β : Claim Entry Context → B) (g : B → B → Prop)
    (hg : ∀ φ ψ, Factoring.Determined (Claim.and φ ψ) ↔ g (β φ) (β ψ)) :
    Function.Injective β :=
  fun _ _ => eq_of_pointwise _ g hg (fun φ => and_pointClaim_determined_iff hnt φ)

/-- **Atoms separate, for the monotonicity bit of `∧`**, over any alphabet
    with an entry. -/
theorem and_mono_summary_injective {B : Type} (e : Entry)
    (β : Claim Entry Context → B) (g : B → B → Prop)
    (hg : ∀ φ ψ, Factoring.Monotone (prefixGrowth Entry) (Claim.and φ ψ) ↔ g (β φ) (β ψ)) :
    Function.Injective β :=
  fun _ _ => eq_of_pointwise _ g hg (fun φ => and_pointClaim_monotone_iff e φ)

/-- **Atoms separate, for the determination bit of `∨`**, by duality: `φ ∨ ψ`
    is `¬(¬φ ∧ ¬ψ)`, negation keeps determination (`not_determined_iff`), and
    `¬φ` is a function of `φ`, so a summary determining `∨`'s bit yields one
    determining `∧`'s bit through `¬`. -/
theorem or_det_summary_injective {B : Type} (hnt : ∃ ξ ξ' : Context, ξ ≠ ξ')
    (β : Claim Entry Context → B) (g : B → B → Prop)
    (hg : ∀ φ ψ, Factoring.Determined (Claim.or φ ψ) ↔ g (β φ) (β ψ)) :
    Function.Injective β := by
  have hnn : ∀ φ : Claim Entry Context, Claim.not (Claim.not φ) = φ := fun φ => by
    funext w ξ; exact propext Classical.not_not
  have hdual : ∀ φ ψ : Claim Entry Context,
      Claim.or φ ψ = Claim.not (Claim.and (Claim.not φ) (Claim.not ψ)) := fun φ ψ => by
    funext w ξ; exact propext (by simp only [Claim.or, Claim.and, Claim.not]; exact
      ⟨fun h ⟨h₁, h₂⟩ => h.elim h₁ h₂, fun h => Classical.byContradiction fun hn =>
        h ⟨fun h₁ => hn (Or.inl h₁), fun h₂ => hn (Or.inr h₂)⟩⟩)
  -- The summary `φ ↦ β ¬φ` determines `∧`'s bit, so it is injective.
  have hinj := and_det_summary_injective hnt (fun φ => β (Claim.not φ)) g fun φ ψ => by
    rw [← not_determined_iff, ← hnn φ, ← hnn ψ, ← hdual, hnn, hnn]
    exact hg _ _
  intro φ φ' h
  rw [← hnn φ, ← hnn φ'] at h
  have := hinj h
  rw [← hnn φ, ← hnn φ', this]

end Atoms

/-! ## The negation closure of a cell -/

section NegClosure

/-- A cell closed under negation: a claim's cell, together with the
    certifiability and monotonicity bits of the claim's negation. -/
structure NegCell where
  /-- The claim's own cell. -/
  cell : Cell
  /-- The certifiability bit of the claim's negation. -/
  certNot : Bool
  /-- The monotonicity bit of the claim's negation. -/
  monoNot : Bool
  deriving DecidableEq

/-- **Negation's rule on the closure.** Determination is kept, and
    certifiability and monotonicity are each swapped with the negation's:
    a fixed permutation of the five bits. -/
def NegCell.neg (t : NegCell) : NegCell :=
  ⟨Cell.ofBits t.cell.det t.certNot t.monoNot, t.cell.cert, t.cell.mono⟩

/-- The rule is an involution on every closure whose negation's
    certifiability bit, like every cell's, implies its determination bit. -/
theorem NegCell.neg_neg (t : NegCell) (h : t.certNot = true → t.cell.det = true) :
    t.neg.neg = t := by
  obtain ⟨c, a, b⟩ := t
  cases c <;> cases a <;> cases b <;> simp_all [NegCell.neg, Cell.ofBits, Cell.det, Cell.cert, Cell.mono]

variable (S : Stratum.{u}) (eR : S.Enc (Record Entry))

/-- `t` is `φ`'s closure: its cell is `φ`'s exact cell, and its two further bits
    are exactly the certifiability and monotonicity of `¬φ`. -/
def ExactNeg (t : NegCell) (φ : Claim Entry Context) : Prop :=
  Exact S eR t.cell φ ∧
    (Factoring.Certifiable S eR (Claim.not φ) ↔ t.certNot = true) ∧
    (Factoring.Monotone (prefixGrowth Entry) (Claim.not φ) ↔ t.monoNot = true)

variable {S eR}

/-- **`NegCell.neg` is exact for `¬`.** If `t` is `φ`'s closure, `t.neg` is
    `¬φ`'s: determination survives negation in both directions
    (`not_determined_iff`), and double negation returns `φ`, whose two bits
    `t.cell` already holds. -/
theorem exact_neg {t : NegCell} {φ : Claim Entry Context} (h : ExactNeg S eR t φ) :
    ExactNeg S eR t.neg (Claim.not φ) := by
  obtain ⟨⟨hd, hc, hm⟩, hcn, hmn⟩ := h
  have hnn : Claim.not (Claim.not φ) = φ := by funext w ξ; exact propext Classical.not_not
  have hcd : t.certNot = true → t.cell.det = true := fun h' =>
    hd.mp (not_determined_iff.mp (hcn.mpr h').determined)
  obtain ⟨bd, bc, bm⟩ := Cell.ofBits_bits (m := t.monoNot) hcd
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · simp only [NegCell.neg, bd]; exact not_determined_iff.trans hd
  · simp only [NegCell.neg, bc]; exact hcn
  · simp only [NegCell.neg, bm]; exact hmn
  · simp only [NegCell.neg, hnn]; exact hc
  · simp only [NegCell.neg, hnn]; exact hm

/-- **Negation has an exact rule on the closure**, at every stratum: a fixed
    function of the five bits gives the negation's five bits. -/
theorem exact_not_rule :
    ∃ f : NegCell → NegCell, ∀ (t : NegCell) (φ : Claim Entry Context),
      ExactNeg S eR t φ → ExactNeg S eR (f t) (Claim.not φ) :=
  ⟨NegCell.neg, fun _ _ => exact_neg⟩

end NegClosure

/-! ## No rule from the parts' cells is exact -/

section Inexact

variable (S : Stratum.{u}) (eR : S.Enc (Record Entry))

/-- **No rule computed from the parts' cells gives the compound's cell**, for
    any of the three connectives, at any stratum, over any alphabet with an
    entry and any context type with two distinct contexts. The legs differ in
    kind. For `∧` and `∨` the failure is inherent: an exact rule would make a
    claim's cell a summary from which the compound's determination bit is
    computed, so by `and_det_summary_injective` and `or_det_summary_injective`
    the cell would determine the claim, yet `κ` ("the context is `ξ₁`") and
    `¬κ` share Row 2. For `¬` the failure is `Cell`'s: `κ` and
    `κ ∨ (the record is non-empty)` share Row 2, `¬κ` is monotone and the
    other negation is not, and once the cell carries its negation's two bits
    negation is exact (`exact_not_rule`). -/
theorem no_exact_rule (hnt : ∃ ξ ξ' : Context, ξ ≠ ξ') (e : Entry) :
    (¬ ∃ f : Cell → Cell → Cell, ∀ (a b : Cell) (φ ψ : Claim Entry Context),
      Exact S eR a φ → Exact S eR b ψ → Exact S eR (f a b) (Claim.and φ ψ)) ∧
    (¬ ∃ f : Cell → Cell → Cell, ∀ (a b : Cell) (φ ψ : Claim Entry Context),
      Exact S eR a φ → Exact S eR b ψ → Exact S eR (f a b) (Claim.or φ ψ)) ∧
    (¬ ∃ f : Cell → Cell, ∀ (a : Cell) (φ : Claim Entry Context),
      Exact S eR a φ → Exact S eR (f a) (Claim.not φ)) := by
  obtain ⟨ξ₁, ξ₂, hne⟩ := hnt
  let κ := contextClaim Entry ξ₁
  let ν : Claim Entry Context := fun w ξ => ξ = ξ₁ ∨ w ≠ []
  have κ_nd : ¬ Factoring.Determined κ := fun h => hne ((h [] ξ₁ ξ₂).mp rfl).symm
  have nκ_nd : ¬ Factoring.Determined (Claim.not κ) := fun h => κ_nd (not_determined_iff.mp h)
  have κ_m : Factoring.Monotone (prefixGrowth Entry) κ := fun _ _ _ h _ => h
  have nκ_m : Factoring.Monotone (prefixGrowth Entry) (Claim.not κ) := fun _ _ _ h _ => h
  have hκ : Exact S eR .row2 κ := exact_row2 κ_nd κ_m
  have hnκ : Exact S eR .row2 (Claim.not κ) := exact_row2 nκ_nd nκ_m
  -- `κ` and `¬κ` are different claims with the same cell.
  have κ_ne : κ ≠ Claim.not κ := fun h => by
    have := congrFun (congrFun h []) ξ₁
    simp [κ, contextClaim, Claim.not] at this
  -- Each claim's exact cell, as a summary.
  let β : Claim Entry Context → Cell := fun φ => Classical.choose (exists_exact (S := S) (eR := eR) φ)
  have hβ : ∀ φ, Exact S eR (β φ) φ := fun φ => Classical.choose_spec (exists_exact φ)
  have hβκ : β κ = β (Claim.not κ) := ((hβ κ).unique hκ).trans ((hβ _).unique hnκ).symm
  have ν_nd : ¬ Factoring.Determined ν := fun h =>
    ((h [] ξ₁ ξ₂).mp (Or.inl rfl)).elim (fun h' => hne h'.symm) (fun h' => h' rfl)
  have ν_m : Factoring.Monotone (prefixGrowth Entry) ν := by
    rintro w _ ξ (h | h) ⟨u, rfl⟩
    · exact Or.inl h
    · exact Or.inr fun h' => h (List.append_eq_nil_iff.mp h').1
  have hν : Exact S eR .row2 ν := exact_row2 ν_nd ν_m
  -- `¬ν` breaks at `([], ξ₂) ⊑ ([e], ξ₂)`.
  have nν_nm : ¬ Factoring.Monotone (prefixGrowth Entry) (Claim.not ν) := fun h =>
    h [] [e] ξ₂ (fun h' => h'.elim (fun h'' => hne h''.symm) (fun h'' => h'' rfl)) ⟨[e], rfl⟩
      (Or.inr (List.cons_ne_nil e []))
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨f, hf⟩
    exact κ_ne (and_det_summary_injective ⟨ξ₁, ξ₂, hne⟩ β (fun a b => (f a b).det = true)
      (fun φ ψ => (hf _ _ φ ψ (hβ φ) (hβ ψ)).1) hβκ)
  · rintro ⟨f, hf⟩
    exact κ_ne (or_det_summary_injective ⟨ξ₁, ξ₂, hne⟩ β (fun a b => (f a b).det = true)
      (fun φ ψ => (hf _ _ φ ψ (hβ φ) (hβ ψ)).1) hβκ)
  · rintro ⟨f, hf⟩
    have h₁ := (hf _ _ hκ).2.2.mp nκ_m
    exact nν_nm ((hf _ _ hν).2.2.mpr h₁)

end Inexact

end Monimic.Connectives
