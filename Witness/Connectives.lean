import Witness.Grammar
import Witness.Composition

/-!
# Witness.Connectives — a cell for every compound claim

`Witness.Grammar` assigns a cell to every atomic query term; the claim grammar
also closes under `∧`, `∨` and `¬`. This module assigns a cell to every compound
by one rule computed from the parts' cells, proves the rule never over-claims,
and proves no rule computed from the parts' cells can be exact.

## A cell is three guarantee bits

Each of the six rows guarantees a subset of three properties: determination,
certifiability, and monotonicity (`Cell.det`, `Cell.cert`, `Cell.mono`).
Certifiability here is of the claim over the record, a checker that reads the
record itself, not a bounded certificate over a commitment; no bit is a cost
claim. The certifiability bit names `Certified`; a checker that reads only the
record already decides only determined claims (`Certified.determined`), so
the bit is set only where the determination bit is; the six rows are exactly
the six bit triples with that property, and `Cell.ofBits` reads a triple back
as its row. `Holds S eR c φ` says every bit `c` sets holds of `φ` at the
stratum `S`; `Exact S eR c φ` says `c` is `φ`'s cell, each bit set exactly
when its property holds.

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

## No rule from the parts' cells is exact

`no_exact_rule`: for each connective, no function of the parts' cells gives
the compound's cell, at any stratum. The witnesses are undetermined, so their
certifiability bit is clear at every stratum. A context-reading claim
`κ` and its negation have the same cell, yet `κ ∨ ¬κ` is constant, hence
determined, while `κ ∨ κ` is `κ`, which is not; `∧` is the same with
`κ ∧ ¬κ`. For `¬`, `κ` and `κ ∨ (the record is non-empty)` have the same cell,
yet the second's negation loses monotonicity where the first's keeps it.
Exactness would have to read the parts themselves, not their cells.
-/

namespace Witness.Grammar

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

end Witness.Grammar

namespace Witness.Connectives

open Factoring Witness.Grammar Witness.Composition

universe u

variable {Entry Context : Type}

/-! ## What a cell asserts of a claim, at a stratum -/

section Semantics

variable (S : Stratum.{u}) (eR : S.Enc (Record Entry))

/-- Certified in `S`: certifiable in `S`. The property the certifiability bit
    names. Determination follows, not as a conjunct but as a consequence
    (`Certified.determined`): a checker that reads only the record already
    decides only determined claims (`Factoring.Certifiable.determined`), so
    the six rows are the bit triples whose certifiability bit implies the
    determination bit (`Cell.bits_iff`) without carrying it separately. -/
def Certified (φ : Claim Entry Context) : Prop :=
  Factoring.Certifiable S eR φ

/-- Certified claims are determined: the certifiability bit implies the
    determination bit not by a definitional conjunct but because a checker
    reading only the record already decides only determined claims. -/
theorem Certified.determined {φ : Claim Entry Context} (h : Certified S eR φ) :
    Factoring.Determined φ :=
  Factoring.Certifiable.determined h

/-- Every bit `c` sets holds of `φ`: the cell may under-claim, never
    over-claim. -/
def Holds (c : Cell) (φ : Claim Entry Context) : Prop :=
  (c.det = true → Factoring.Determined φ) ∧ (c.cert = true → Certified S eR φ) ∧
    (c.mono = true → Factoring.Monotone (prefixGrowth Entry) φ)

/-- `c` is `φ`'s cell: each bit is set exactly when its property holds of `φ`. -/
def Exact (c : Cell) (φ : Claim Entry Context) : Prop :=
  (Factoring.Determined φ ↔ c.det = true) ∧ (Certified S eR φ ↔ c.cert = true) ∧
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

/-! ## No rule from the parts' cells is exact -/

section Inexact

variable (S : Stratum.{u}) (eR : S.Enc (Record Entry))

/-- **No rule computed from the parts' cells gives the compound's cell**, for
    any of the three connectives, at any stratum, over any alphabet with an
    entry and any context type with two distinct contexts. For `∧` and `∨`:
    `κ` ("the context is `ξ₁`") and `¬κ` both have Row 2's cell, `κ ∧ ¬κ` and
    `κ ∨ ¬κ` are determined, and `κ ∧ κ` and `κ ∨ κ`, being `κ`, are not. For
    `¬`: `κ` and `κ ∨ (the record is non-empty)` both have Row 2's cell, `¬κ` is
    monotone, and the other negation, "the context is not `ξ₁` and the record is
    empty", is not. -/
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
  have ν_nd : ¬ Factoring.Determined ν := fun h =>
    ((h [] ξ₁ ξ₂).mp (Or.inl rfl)).elim (fun h' => hne h'.symm) (fun h' => h' rfl)
  have ν_m : Factoring.Monotone (prefixGrowth Entry) ν := by
    rintro w _ ξ (h | h) ⟨u, rfl⟩
    · exact Or.inl h
    · exact Or.inr fun h' => h (List.append_eq_nil_iff.mp h').1
  have hν : Exact S eR .row2 ν := exact_row2 ν_nd ν_m
  -- `κ ∧ κ` and `κ ∨ κ` are `κ`, pointwise: undetermined.
  have κκ_and : ¬ Factoring.Determined (Claim.and κ κ) := fun h =>
    κ_nd fun w ξ ξ' => ⟨fun hk => ((h w ξ ξ').mp ⟨hk, hk⟩).1, fun hk => ((h w ξ ξ').mpr ⟨hk, hk⟩).1⟩
  have κκ_or : ¬ Factoring.Determined (Claim.or κ κ) := fun h =>
    κ_nd fun w ξ ξ' => ⟨fun hk => ((h w ξ ξ').mp (Or.inl hk)).elim id id,
      fun hk => ((h w ξ ξ').mpr (Or.inl hk)).elim id id⟩
  -- `κ ∧ ¬κ` is constantly false and `κ ∨ ¬κ` constantly true: determined.
  have κnκ_and : Factoring.Determined (Claim.and κ (Claim.not κ)) := fun _ _ _ =>
    ⟨fun h => absurd h.1 h.2, fun h => absurd h.1 h.2⟩
  have κnκ_or : Factoring.Determined (Claim.or κ (Claim.not κ)) := fun _ ξ ξ' =>
    ⟨fun _ => Classical.em (ξ' = ξ₁), fun _ => Classical.em (ξ = ξ₁)⟩
  -- `¬ν` breaks at `([], ξ₂) ⊑ ([e], ξ₂)`.
  have nν_nm : ¬ Factoring.Monotone (prefixGrowth Entry) (Claim.not ν) := fun h =>
    h [] [e] ξ₂ (fun h' => h'.elim (fun h'' => hne h''.symm) (fun h'' => h'' rfl)) ⟨[e], rfl⟩
      (Or.inr (List.cons_ne_nil e []))
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨f, hf⟩
    have h₁ := (hf _ _ _ _ hκ hnκ).1.mp κnκ_and
    exact κκ_and ((hf _ _ _ _ hκ hκ).1.mpr h₁)
  · rintro ⟨f, hf⟩
    have h₁ := (hf _ _ _ _ hκ hnκ).1.mp κnκ_or
    exact κκ_or ((hf _ _ _ _ hκ hκ).1.mpr h₁)
  · rintro ⟨f, hf⟩
    have h₁ := (hf _ _ hκ).2.2.mp nκ_m
    exact nν_nm ((hf _ _ hν).2.2.mpr h₁)

end Inexact

end Witness.Connectives
