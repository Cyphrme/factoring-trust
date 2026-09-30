import Core.Corollaries

/-!
# Witness.Composition — does verifiability compose?

**The question**: if each of two claims is individually enduringly verifiable
(`Determined ∧ HasChecker (at its projection) ∧ Monotone` — Row 1 of `Witness.Cells`'
table), is their conjunction? Their disjunction? And where composition leaves the
class, does it cost exactly `Monotone`, as the moving-window intuition suggests, or
can any of the three axes break first?

## Composition is an operation, not a constructor

The calculus's syntax gives claim syntax `c ::= Q = v | c ∧ c | c ∨ c | c | k`,
and `∧`/`∨`-closure is standard fold algebra —
borrowed, not yet mechanized. The minimality principle behind `Term` is
unambiguous about the shape this mechanization must take: `Term`
(`Witness.Grammar`) gets no new constructor for `∧`/`∨`, because a redundant
constructor costs a case in every metatheorem forever and complicates the very
bijection adequacy states. `Claim := Record → Context → Prop` already has `∧`/`∨` —
they are `Prop`'s own connectives, applied pointwise — so composition is defined
here as an **operation over `Claim`** (`Claim.and`, `Claim.or`), never touching
`Term`. This is exactly what makes it sugar: one definition, one unfolding
equation, zero new proof obligations imposed on `Term`'s own metatheorems.

## The three findings, stated up front

1. **Positive closure holds unconditionally, on all three axes, both connectives.**
   `Determined`, `Monotone`, and `HasChecker` (at the composite's own projection)
   all pass through `∧` and `∨` with no side condition beyond "both parts have the
   property" — `and_determined`/`or_determined`, `and_monotone`/`or_monotone`,
   `and_hasChecker`/`or_hasChecker`, assembled as `and_closed_row1`/`or_closed_row1`.
2. **The "contamination" one would expect is real but CONDITIONAL, never
   automatic.** "Mixing a non-monotone claim into a composition costs the whole
   composition its monotonicity" is FALSE as a universal — a monotone partner that
   never overlaps the non-monotone claim's failure point rescues the composite
   (`and_contamination_not_universal`, `or_contamination_not_universal`, witnessed
   by `falseClaim`/`trueClaim`, which are `Monotone` for the cheapest possible
   reason and share nothing with `emptyClaim`'s failure point). What IS true,
   unconditionally, is the honest conditional form (`and_contamination`,
   `or_contamination`): contamination fires exactly when the surviving partner's
   truth **overlaps** the failure witness — and, surprisingly, **the surviving
   partner's own `Monotone`-ness is never used in the proof**. Contamination is
   driven by overlap with the break point,
   not by axis membership. `Determined` shows the identical structure
   (`and_determined_contamination`/`_not_universal`) — this is not special to
   monotonicity at all.
3. **Which axis fails first: `Determined` and `Monotone`, never `HasChecker`, at
   this stratum — and for a reason that has nothing to do with composition.**
   `Core.Corollaries.hasChecker_trivial` already grants every `Record → Prop`
   predicate a checker, composed or not: oracle certifiability is vacuous.
   So `HasChecker` has no boundary to find here
   — not because composition is well-behaved for it, but because the axis itself
   never restricts anything at the oracle stratum this Mathlib-free package works
   at. `hasChecker_and`/`hasChecker_or` below still prove the genuine witness-
   pairing/witness-sum construction (real content, and the shape a non-vacuous
   stratum would need), flagged explicitly as moot here so vacuous-by-construction
   closure is never mistaken for content.
-/

namespace Witness
namespace Composition

open EonEalm

variable {Entry Context : Type} [Nonempty Context]

/-! ## Composition, defined -/

/-- Conjunction of claims, pointwise: `Claim.and φ ψ w ξ := φ w ξ ∧ ψ w ξ`. Exactly
    `Prop`'s own `∧`, applied at every world — the grammar's `c ∧ c` needs no syntax
    of its own to exist. -/
def Claim.and (φ ψ : Claim Entry Context) : Claim Entry Context := fun w ξ => φ w ξ ∧ ψ w ξ

/-- Disjunction of claims, pointwise — the grammar's `c ∨ c`, the same sugar-not-
    core status as `Claim.and`. -/
def Claim.or (φ ψ : Claim Entry Context) : Claim Entry Context := fun w ξ => φ w ξ ∨ ψ w ξ

/-- Negation of a claim, pointwise: `Claim.not φ w ξ := ¬ φ w ξ`, `Prop`'s own `¬`
    at every world, with the same status as `Claim.and` and `Claim.or`. -/
def Claim.not (φ : Claim Entry Context) : Claim Entry Context := fun w ξ => ¬ φ w ξ

/-! ## Positive closure, axis by axis -/

omit [Nonempty Context] in
theorem and_determined {φ ψ : Claim Entry Context} (hφ : Factoring.Determined φ) (hψ : Factoring.Determined ψ) :
    Factoring.Determined (Claim.and φ ψ) := fun w ξ ξ' =>
  ⟨fun ⟨h1, h2⟩ => ⟨(hφ w ξ ξ').mp h1, (hψ w ξ ξ').mp h2⟩,
   fun ⟨h1, h2⟩ => ⟨(hφ w ξ ξ').mpr h1, (hψ w ξ ξ').mpr h2⟩⟩

omit [Nonempty Context] in
theorem or_determined {φ ψ : Claim Entry Context} (hφ : Factoring.Determined φ) (hψ : Factoring.Determined ψ) :
    Factoring.Determined (Claim.or φ ψ) := fun w ξ ξ' => by
  constructor
  · intro h
    cases h with
    | inl h1 => exact Or.inl ((hφ w ξ ξ').mp h1)
    | inr h2 => exact Or.inr ((hψ w ξ ξ').mp h2)
  · intro h
    cases h with
    | inl h1 => exact Or.inl ((hφ w ξ ξ').mpr h1)
    | inr h2 => exact Or.inr ((hψ w ξ ξ').mpr h2)

omit [Nonempty Context] in
/-- Negation preserves determination, in both directions: `φ w ξ ↔ φ w ξ'` and
    `¬ φ w ξ ↔ ¬ φ w ξ'` say the same thing. -/
theorem not_determined_iff {φ : Claim Entry Context} : Factoring.Determined (Claim.not φ) ↔ Factoring.Determined φ :=
  ⟨fun h w ξ ξ' => ⟨fun hp => Classical.byContradiction fun hn => (h w ξ ξ').mpr hn hp,
      fun hp => Classical.byContradiction fun hn => (h w ξ ξ').mp hn hp⟩,
    fun h w ξ ξ' => not_congr (h w ξ ξ')⟩

omit [Nonempty Context] in
theorem and_monotone {φ ψ : Claim Entry Context} (hφ : Factoring.Monotone (prefixGrowth Entry) φ) (hψ : Factoring.Monotone (prefixGrowth Entry) ψ) :
    Factoring.Monotone (prefixGrowth Entry) (Claim.and φ ψ) := by
  intro w w' ξ h hext
  exact ⟨hφ w w' ξ h.1 hext, hψ w w' ξ h.2 hext⟩

omit [Nonempty Context] in
theorem or_monotone {φ ψ : Claim Entry Context} (hφ : Factoring.Monotone (prefixGrowth Entry) φ) (hψ : Factoring.Monotone (prefixGrowth Entry) ψ) :
    Factoring.Monotone (prefixGrowth Entry) (Claim.or φ ψ) := by
  intro w w' ξ h hext
  cases h with
  | inl h1 => exact Or.inl (hφ w w' ξ h1 hext)
  | inr h2 => exact Or.inr (hψ w w' ξ h2 hext)

/-- `determinedProj (Claim.and φ ψ)` unfolds, definitionally, to the pointwise `∧`
    of the two components' own projections — both sides reduce to
    `φ w Classical.ofNonempty ∧ ψ w Classical.ofNonempty`. Stated as its own lemma so `and_hasChecker` below
    can `show` its way to the shape `hasChecker_and` produces, rather than relying
    on the reader to re-derive the unfolding. -/
theorem determinedProj_and {φ ψ : Claim Entry Context} (hφd : Factoring.Determined φ) (hψd : Factoring.Determined ψ)
    (hand : Factoring.Determined (Claim.and φ ψ)) (w : Record Entry) :
    determinedProj (Claim.and φ ψ) hand w ↔
      determinedProj φ hφd w ∧ determinedProj ψ hψd w := Iff.rfl

theorem determinedProj_or {φ ψ : Claim Entry Context} (hφd : Factoring.Determined φ) (hψd : Factoring.Determined ψ)
    (hor : Factoring.Determined (Claim.or φ ψ)) (w : Record Entry) :
    determinedProj (Claim.or φ ψ) hor w ↔
      determinedProj φ hφd w ∨ determinedProj ψ hψd w := Iff.rfl

/-- **The real content behind certifiability composing**: an ∃-checker for `ψ₁` and
    one for `ψ₂` pair (witness types multiplied) into a checker for their
    conjunction — `HasChecker` is an ∃-closure, and ∃-closure over `∧` is closed by
    pairing witnesses, independent of any stratum. This is the "certificate for the
    composite constructible from the parts" obligation — real rather than obvious;
    it is discharged by an explicit construction, not asserted. -/
theorem hasChecker_and {ψ₁ ψ₂ : Record Entry → Prop} (h₁ : HasChecker ψ₁) (h₂ : HasChecker ψ₂) :
    HasChecker (fun w => ψ₁ w ∧ ψ₂ w) := by
  obtain ⟨W₁, Chk₁, hiff₁⟩ := h₁
  obtain ⟨W₂, Chk₂, hiff₂⟩ := h₂
  refine ⟨W₁ × W₂, fun w t => Chk₁ w t.1 ∧ Chk₂ w t.2, fun w => ⟨?_, ?_⟩⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨t1, ht1⟩ := (hiff₁ w).mp h1
    obtain ⟨t2, ht2⟩ := (hiff₂ w).mp h2
    exact ⟨(t1, t2), ht1, ht2⟩
  · rintro ⟨⟨t1, t2⟩, ht1, ht2⟩
    exact ⟨(hiff₁ w).mpr ⟨t1, ht1⟩, (hiff₂ w).mpr ⟨t2, ht2⟩⟩

/-- Disjunction's witness composition — the sum type, dual to `hasChecker_and`: a
    checker for `ψ₁ ∨ ψ₂` picks whichever side's witness actually fired. -/
theorem hasChecker_or {ψ₁ ψ₂ : Record Entry → Prop} (h₁ : HasChecker ψ₁) (h₂ : HasChecker ψ₂) :
    HasChecker (fun w => ψ₁ w ∨ ψ₂ w) := by
  obtain ⟨W₁, Chk₁, hiff₁⟩ := h₁
  obtain ⟨W₂, Chk₂, hiff₂⟩ := h₂
  refine ⟨W₁ ⊕ W₂, fun w t => match t with
    | Sum.inl t1 => Chk₁ w t1
    | Sum.inr t2 => Chk₂ w t2, fun w => ⟨?_, ?_⟩⟩
  · rintro (h1 | h2)
    · obtain ⟨t1, ht1⟩ := (hiff₁ w).mp h1; exact ⟨Sum.inl t1, ht1⟩
    · obtain ⟨t2, ht2⟩ := (hiff₂ w).mp h2; exact ⟨Sum.inr t2, ht2⟩
  · rintro ⟨t, ht⟩
    cases t with
    | inl t1 => exact Or.inl ((hiff₁ w).mpr ⟨t1, ht⟩)
    | inr t2 => exact Or.inr ((hiff₂ w).mpr ⟨t2, ht⟩)

/-- **Certifiability composes, over the composite's own projection** — assembling
    `hasChecker_and` with `determinedProj_and`. At this package's oracle stratum
    this is moot (`hasChecker_trivial` gives the conclusion for free, from nothing),
    flagged in the module doc; the construction here is the genuine one, not the
    vacuous one, and is what a non-vacuous stratum would actually need. -/
theorem and_hasChecker {φ ψ : Claim Entry Context} (hφd : Factoring.Determined φ) (hψd : Factoring.Determined ψ)
    (hand : Factoring.Determined (Claim.and φ ψ))
    (hφc : HasChecker (determinedProj φ hφd)) (hψc : HasChecker (determinedProj ψ hψd)) :
    HasChecker (determinedProj (Claim.and φ ψ) hand) := by
  show HasChecker (fun w => determinedProj φ hφd w ∧ determinedProj ψ hψd w)
  exact hasChecker_and hφc hψc

theorem or_hasChecker {φ ψ : Claim Entry Context} (hφd : Factoring.Determined φ) (hψd : Factoring.Determined ψ)
    (hor : Factoring.Determined (Claim.or φ ψ))
    (hφc : HasChecker (determinedProj φ hφd)) (hψc : HasChecker (determinedProj ψ hψd)) :
    HasChecker (determinedProj (Claim.or φ ψ) hor) := by
  show HasChecker (fun w => determinedProj φ hφd w ∨ determinedProj ψ hψd w)
  exact hasChecker_or hφc hψc

/-- **Positive closure, `∧`.** Two claims each carrying Row 1's full
    triple compose to a claim carrying the same triple. Unconditional: no side
    condition on `φ`/`ψ` beyond membership in the triple. -/
theorem and_closed_row1 {φ ψ : Claim Entry Context} (hφd : Factoring.Determined φ) (hψd : Factoring.Determined ψ)
    (hφc : HasChecker (determinedProj φ hφd)) (hψc : HasChecker (determinedProj ψ hψd))
    (hφm : Factoring.Monotone (prefixGrowth Entry) φ) (hψm : Factoring.Monotone (prefixGrowth Entry) ψ) :
    ∃ hand : Factoring.Determined (Claim.and φ ψ),
      HasChecker (determinedProj (Claim.and φ ψ) hand) ∧ Factoring.Monotone (prefixGrowth Entry) (Claim.and φ ψ) :=
  ⟨and_determined hφd hψd, and_hasChecker hφd hψd (and_determined hφd hψd) hφc hψc,
    and_monotone hφm hψm⟩

/-- The `∨` counterpart of `and_closed_row1`, identical shape. -/
theorem or_closed_row1 {φ ψ : Claim Entry Context} (hφd : Factoring.Determined φ) (hψd : Factoring.Determined ψ)
    (hφc : HasChecker (determinedProj φ hφd)) (hψc : HasChecker (determinedProj ψ hψd))
    (hφm : Factoring.Monotone (prefixGrowth Entry) φ) (hψm : Factoring.Monotone (prefixGrowth Entry) ψ) :
    ∃ hor : Factoring.Determined (Claim.or φ ψ),
      HasChecker (determinedProj (Claim.or φ ψ) hor) ∧ Factoring.Monotone (prefixGrowth Entry) (Claim.or φ ψ) :=
  ⟨or_determined hφd hψd, or_hasChecker hφd hψd (or_determined hφd hψd) hφc hψc,
    or_monotone hφm hψm⟩

/-! ## The boundary — genuine, non-degenerate witnesses

`falseClaim`/`trueClaim` are the cheapest possible `Monotone` claims (vacuously —
`False` never holds to violate anything; `True` always holds so extension is a
no-op). `emptyClaim` is a genuine, non-degenerate non-monotone claim — "the record
is empty" — true at `[]`, false the instant any entry is appended, driven by the
record's own content at a supplied `e : Entry` (never manufactured: `Entry`,
`Core.Model`'s own type parameter, carries no inhabitant of its own, matching
`Witness.Grammar`'s `row3_witness_nondegenerate` idiom). `contextClaim` is the world-reading analogue
for `Determined`, literally `Core.Axes.exists_undetermined_claim`'s own witness. -/

/-- The cheapest `Monotone` claim: never holds, so extension has nothing to
    preserve. -/
def falseClaim (Entry Context : Type) : Claim Entry Context := fun _ _ => False

/-- The other cheapest `Monotone` claim: always holds, so extension is a no-op. -/
def trueClaim (Entry Context : Type) : Claim Entry Context := fun _ _ => True

omit [Nonempty Context] in
theorem falseClaim_monotone : Factoring.Monotone (prefixGrowth Entry) (falseClaim Entry Context) := fun _ _ _ h _ => h.elim

omit [Nonempty Context] in
theorem trueClaim_monotone : Factoring.Monotone (prefixGrowth Entry) (trueClaim Entry Context) := fun _ _ _ _ _ => trivial

omit [Nonempty Context] in
theorem falseClaim_determined : Factoring.Determined (falseClaim Entry Context) := fun _ _ _ => Iff.rfl

omit [Nonempty Context] in
theorem trueClaim_determined : Factoring.Determined (trueClaim Entry Context) := fun _ _ _ => Iff.rfl

/-- "The record is empty" — genuinely non-monotone: extension by any entry flips
    it. -/
def emptyClaim (Entry Context : Type) : Claim Entry Context := fun w _ => w = []

theorem emptyClaim_not_monotone (e : Entry) : ¬ Factoring.Monotone (prefixGrowth Entry) (emptyClaim Entry Context) := by
  intro hmono
  have h0 : emptyClaim Entry Context [] (Classical.ofNonempty) := rfl
  have h1 : emptyClaim Entry Context [e] (Classical.ofNonempty) := hmono [] [e] (Classical.ofNonempty) h0 ⟨[e], rfl⟩
  injection h1

/-- The world-reading witness `Core.Axes.exists_undetermined_claim` already builds
    — reused here, not re-derived, for the `Determined` boundary. -/
def contextClaim (Entry : Type) (ξ₁ : Context) : Claim Entry Context := fun _ ξ => ξ = ξ₁

omit [Nonempty Context] in
theorem contextClaim_not_determined (hnt : ∃ ξ ξ' : Context, ξ ≠ ξ') :
    ∃ ξ₁ : Context, ¬ Factoring.Determined (contextClaim Entry ξ₁) := by
  obtain ⟨ξ₁, ξ₂, hne⟩ := hnt
  exact ⟨ξ₁, fun hdet => hne (((hdet [] ξ₁ ξ₂).mp rfl).symm)⟩

/-! ### The naive universal is FALSE

"Mixing a non-monotone (resp. non-determined) claim into a composition costs the
composite its monotonicity (resp. determination)" does not hold for every choice of
the other side — a partner whose truth never overlaps the failure witness rescues
the composite. -/

theorem and_contamination_not_universal (e : Entry) :
    Factoring.Monotone (prefixGrowth Entry) (falseClaim Entry Context) ∧ ¬ Factoring.Monotone (prefixGrowth Entry) (emptyClaim Entry Context) ∧
      Factoring.Monotone (prefixGrowth Entry) (Claim.and (falseClaim Entry Context) (emptyClaim Entry Context)) :=
  ⟨falseClaim_monotone, emptyClaim_not_monotone e, fun _ _ _ h _ => h.1.elim⟩

theorem or_contamination_not_universal (e : Entry) :
    Factoring.Monotone (prefixGrowth Entry) (trueClaim Entry Context) ∧ ¬ Factoring.Monotone (prefixGrowth Entry) (emptyClaim Entry Context) ∧
      Factoring.Monotone (prefixGrowth Entry) (Claim.or (trueClaim Entry Context) (emptyClaim Entry Context)) :=
  ⟨trueClaim_monotone, emptyClaim_not_monotone e, fun _ _ _ _ _ => Or.inl trivial⟩

omit [Nonempty Context] in
theorem and_determined_contamination_not_universal (hnt : ∃ ξ ξ' : Context, ξ ≠ ξ') :
    ∃ ξ₁ : Context, Factoring.Determined (falseClaim Entry Context) ∧ ¬ Factoring.Determined (contextClaim Entry ξ₁) ∧
      Factoring.Determined (Claim.and (falseClaim Entry Context) (contextClaim Entry ξ₁)) := by
  obtain ⟨ξ₁, hnd⟩ := contextClaim_not_determined hnt
  exact ⟨ξ₁, falseClaim_determined, hnd, fun _ _ _ => ⟨fun h => h.1.elim, fun h => h.1.elim⟩⟩

/-! ### The honest conditional form

Unconditional, and the actual content: contamination fires exactly when the
surviving partner's truth overlaps the failure witness, and — this is the
finding — **the surviving partner's own class membership is never used**:
`and_contamination` does not assume `Monotone φ`, and
`and_determined_contamination` does not assume `Determined φ`. What breaks the
composite is overlap with the break point, not which axis the intact partner
belongs to. -/

omit [Nonempty Context] in
/-- **`Monotone`, contaminated exactly on overlap.** If `ψ` fails `Monotone` at a
    concrete witness `(w, w', ξ)` and `φ` merely happens to hold at that SAME base
    point, the composite inherits `ψ`'s own failure verbatim — with nothing more
    assumed about `φ`. -/
theorem and_contamination {φ ψ : Claim Entry Context} {w w' : Record Entry} {ξ : Context}
    (hφw : φ w ξ) (hψw : ψ w ξ) (hψw' : ¬ ψ w' ξ) (hext : w ⊑ w') :
    ¬ Factoring.Monotone (prefixGrowth Entry) (Claim.and φ ψ) := by
  intro hmono
  exact hψw' (hmono w w' ξ ⟨hφw, hψw⟩ hext).2

omit [Nonempty Context] in
/-- The `∨` dual: contamination needs `φ` to FAIL at the extension point where `ψ`
    breaks, rather than to hold at the base point — the mirror condition, since `∨`
    only needs one disjunct at each end. -/
theorem or_contamination {φ ψ : Claim Entry Context} {w w' : Record Entry} {ξ : Context}
    (hψw : ψ w ξ) (hψw' : ¬ ψ w' ξ) (hφw' : ¬ φ w' ξ) (hext : w ⊑ w') :
    ¬ Factoring.Monotone (prefixGrowth Entry) (Claim.or φ ψ) := by
  intro hmono
  cases hmono w w' ξ (Or.inr hψw) hext with
  | inl h => exact hφw' h
  | inr h => exact hψw' h

omit [Nonempty Context] in
/-- **`Determined`, contaminated exactly on overlap** — the identical structure at
    the other axis, over a context pair instead of a record extension. -/
theorem and_determined_contamination {φ ψ : Claim Entry Context} {w : Record Entry} {ξ₁ ξ₂ : Context}
    (hφ : φ w ξ₁) (hψ1 : ψ w ξ₁) (hψ2 : ¬ ψ w ξ₂) :
    ¬ Factoring.Determined (Claim.and φ ψ) := by
  intro hdet
  exact hψ2 ((hdet w ξ₁ ξ₂).mp ⟨hφ, hψ1⟩).2

end Composition
end Witness
