import Core.Corollaries

/-!
# Monimic.Composition — does verifiability compose?

**The question**: if each of two claims is individually enduringly verifiable
(`Determined ∧ Certifiable ∧ Monotone` — Row 1 of `Monimic.Cells`' table), is
their conjunction? Their disjunction? And where composition leaves the
class, does it cost exactly `Monotone`, as the moving-window intuition suggests, or
can any of the three axes break first?

## Composition is an operation, not a constructor

The calculus's syntax gives claim syntax `c ::= Q = v | c ∧ c | c ∨ c | c | k`,
and `∧`/`∨`-closure is standard fold algebra —
borrowed, not yet mechanized. The minimality principle behind `Term` is
unambiguous about the shape this mechanization must take: `Term`
(`Monimic.Grammar`) gets no new constructor for `∧`/`∨`, because a redundant
constructor costs a case in every metatheorem forever and complicates the very
bijection adequacy states. `Claim := Record → Context → Prop` already has `∧`/`∨` —
they are `Prop`'s own connectives, applied pointwise — so composition is defined
here as an **operation over `Claim`** (`Claim.and`, `Claim.or`), never touching
`Term`. This is exactly what makes it sugar: one definition, one unfolding
equation, zero new proof obligations imposed on `Term`'s own metatheorems.

## The three findings, stated up front

1. **Positive closure holds unconditionally, on all three axes, both connectives.**
   `Determined`, `Monotone`, and certifiability all pass through `∧` and `∨` with
   no side condition beyond "both parts have the property" —
   `and_determined`/`or_determined`, `and_monotone`/`or_monotone`, assembled at
   the oracle as `and_closed_row1`/`or_closed_row1`.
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
3. **Which axis fails first: `Determined` and `Monotone`, never certifiability,
   at this stratum — and for a reason that has nothing to do with composition.**
   At the oracle, certifiability is determination
   (`Factoring.oracle_certifiable_iff`), so it has no boundary of its own to
   find here — not because composition is well-behaved for it, but because the
   axis adds nothing to determination at the oracle stratum this Mathlib-free
   package works at. The genuine witness-pairing and witness-sum constructions,
   the shape a bounded stratum needs, are `Monimic.Connectives.certifiable_and`
   and `Effective.Composition.certifiable_or`.
-/

namespace Monimic
namespace Composition

open Factoring

variable {Entry Context : Type}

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

theorem and_determined {φ ψ : Claim Entry Context} (hφ : Factoring.Determined φ) (hψ : Factoring.Determined ψ) :
    Factoring.Determined (Claim.and φ ψ) := fun w ξ ξ' =>
  ⟨fun ⟨h1, h2⟩ => ⟨(hφ w ξ ξ').mp h1, (hψ w ξ ξ').mp h2⟩,
   fun ⟨h1, h2⟩ => ⟨(hφ w ξ ξ').mpr h1, (hψ w ξ ξ').mpr h2⟩⟩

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

/-- Negation preserves determination, in both directions: `φ w ξ ↔ φ w ξ'` and
    `¬ φ w ξ ↔ ¬ φ w ξ'` say the same thing. -/
theorem not_determined_iff {φ : Claim Entry Context} : Factoring.Determined (Claim.not φ) ↔ Factoring.Determined φ :=
  ⟨fun h w ξ ξ' => ⟨fun hp => Classical.byContradiction fun hn => (h w ξ ξ').mpr hn hp,
      fun hp => Classical.byContradiction fun hn => (h w ξ ξ').mp hn hp⟩,
    fun h w ξ ξ' => not_congr (h w ξ ξ')⟩

theorem and_monotone {φ ψ : Claim Entry Context} (hφ : Factoring.Monotone (prefixGrowth Entry) φ) (hψ : Factoring.Monotone (prefixGrowth Entry) ψ) :
    Factoring.Monotone (prefixGrowth Entry) (Claim.and φ ψ) := by
  intro w w' ξ h hext
  exact ⟨hφ w w' ξ h.1 hext, hψ w w' ξ h.2 hext⟩

theorem or_monotone {φ ψ : Claim Entry Context} (hφ : Factoring.Monotone (prefixGrowth Entry) φ) (hψ : Factoring.Monotone (prefixGrowth Entry) ψ) :
    Factoring.Monotone (prefixGrowth Entry) (Claim.or φ ψ) := by
  intro w w' ξ h hext
  cases h with
  | inl h1 => exact Or.inl (hφ w w' ξ h1 hext)
  | inr h2 => exact Or.inr (hψ w w' ξ h2 hext)

/-- **Positive closure, `∧`.** Two claims each carrying Row 1's full triple at
    the oracle stratum — certifiable there, hence determined, and monotone —
    compose to a claim carrying the same triple. Unconditional: no side
    condition on `φ`/`ψ` beyond membership in the triple. At the oracle,
    certifiability is determination (`Factoring.oracle_certifiable_iff`), so
    the certifiability half is `and_determined`; the pairing construction a
    bounded stratum needs is `Monimic.Connectives.certifiable_and`. -/
theorem and_closed_row1 {φ ψ : Claim Entry Context}
    (hφc : Factoring.Certifiable oracle () φ) (hψc : Factoring.Certifiable oracle () ψ)
    (hφm : Factoring.Monotone (prefixGrowth Entry) φ) (hψm : Factoring.Monotone (prefixGrowth Entry) ψ) :
    Factoring.Certifiable oracle () (Claim.and φ ψ) ∧
      Factoring.Monotone (prefixGrowth Entry) (Claim.and φ ψ) :=
  ⟨(Factoring.oracle_certifiable_iff _).mpr (and_determined hφc.determined hψc.determined),
    and_monotone hφm hψm⟩

/-- The `∨` counterpart of `and_closed_row1`, identical shape. -/
theorem or_closed_row1 {φ ψ : Claim Entry Context}
    (hφc : Factoring.Certifiable oracle () φ) (hψc : Factoring.Certifiable oracle () ψ)
    (hφm : Factoring.Monotone (prefixGrowth Entry) φ) (hψm : Factoring.Monotone (prefixGrowth Entry) ψ) :
    Factoring.Certifiable oracle () (Claim.or φ ψ) ∧
      Factoring.Monotone (prefixGrowth Entry) (Claim.or φ ψ) :=
  ⟨(Factoring.oracle_certifiable_iff _).mpr (or_determined hφc.determined hψc.determined),
    or_monotone hφm hψm⟩

/-! ## The boundary — genuine, non-degenerate witnesses

`falseClaim`/`trueClaim` are the cheapest possible `Monotone` claims (vacuously —
`False` never holds to violate anything; `True` always holds so extension is a
no-op). `emptyClaim` is a genuine, non-degenerate non-monotone claim — "the record
is empty" — true at `[]`, false the instant any entry is appended, driven by the
record's own content at a supplied `e : Entry` (never manufactured: `Entry`,
`Core.Model`'s own type parameter, carries no inhabitant of its own, matching
`Monimic.Grammar`'s `row3_witness_nondegenerate` idiom). `contextClaim` is the world-reading analogue
for `Determined`, literally `Factoring.exists_undetermined_claim`'s own witness. -/

/-- The cheapest `Monotone` claim: never holds, so extension has nothing to
    preserve. -/
def falseClaim (Entry Context : Type) : Claim Entry Context := fun _ _ => False

/-- The other cheapest `Monotone` claim: always holds, so extension is a no-op. -/
def trueClaim (Entry Context : Type) : Claim Entry Context := fun _ _ => True

theorem falseClaim_monotone : Factoring.Monotone (prefixGrowth Entry) (falseClaim Entry Context) := fun _ _ _ h _ => h.elim

theorem trueClaim_monotone : Factoring.Monotone (prefixGrowth Entry) (trueClaim Entry Context) := fun _ _ _ _ _ => trivial

theorem falseClaim_determined : Factoring.Determined (falseClaim Entry Context) := fun _ _ _ => Iff.rfl

theorem trueClaim_determined : Factoring.Determined (trueClaim Entry Context) := fun _ _ _ => Iff.rfl

/-- "The record is empty" — genuinely non-monotone: extension by any entry flips
    it. -/
def emptyClaim (Entry Context : Type) : Claim Entry Context := fun w _ => w = []

theorem emptyClaim_not_monotone [Nonempty Context] (e : Entry) : ¬ Factoring.Monotone (prefixGrowth Entry) (emptyClaim Entry Context) := by
  intro hmono
  have h0 : emptyClaim Entry Context [] (Classical.ofNonempty) := rfl
  have h1 : emptyClaim Entry Context [e] (Classical.ofNonempty) := hmono [] [e] (Classical.ofNonempty) h0 ⟨[e], rfl⟩
  injection h1

/-- The world-reading witness `Factoring.exists_undetermined_claim` already builds
    — reused here, not re-derived, for the `Determined` boundary. -/
def contextClaim (Entry : Type) (ξ₁ : Context) : Claim Entry Context := fun _ ξ => ξ = ξ₁

theorem contextClaim_not_determined (hnt : ∃ ξ ξ' : Context, ξ ≠ ξ') :
    ∃ ξ₁ : Context, ¬ Factoring.Determined (contextClaim Entry ξ₁) := by
  obtain ⟨ξ₁, ξ₂, hne⟩ := hnt
  exact ⟨ξ₁, fun hdet => hne (((hdet [] ξ₁ ξ₂).mp rfl).symm)⟩

/-! ### The naive universal is FALSE

"Mixing a non-monotone (resp. non-determined) claim into a composition costs the
composite its monotonicity (resp. determination)" does not hold for every choice of
the other side — a partner whose truth never overlaps the failure witness rescues
the composite. -/

theorem and_contamination_not_universal [Nonempty Context] (e : Entry) :
    Factoring.Monotone (prefixGrowth Entry) (falseClaim Entry Context) ∧ ¬ Factoring.Monotone (prefixGrowth Entry) (emptyClaim Entry Context) ∧
      Factoring.Monotone (prefixGrowth Entry) (Claim.and (falseClaim Entry Context) (emptyClaim Entry Context)) :=
  ⟨falseClaim_monotone, emptyClaim_not_monotone e, fun _ _ _ h _ => h.1.elim⟩

theorem or_contamination_not_universal [Nonempty Context] (e : Entry) :
    Factoring.Monotone (prefixGrowth Entry) (trueClaim Entry Context) ∧ ¬ Factoring.Monotone (prefixGrowth Entry) (emptyClaim Entry Context) ∧
      Factoring.Monotone (prefixGrowth Entry) (Claim.or (trueClaim Entry Context) (emptyClaim Entry Context)) :=
  ⟨trueClaim_monotone, emptyClaim_not_monotone e, fun _ _ _ _ _ => Or.inl trivial⟩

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

/-- **`Monotone`, contaminated exactly on overlap.** If `ψ` fails `Monotone` at a
    concrete witness `(w, w', ξ)` and `φ` merely happens to hold at that SAME base
    point, the composite inherits `ψ`'s own failure verbatim — with nothing more
    assumed about `φ`. -/
theorem and_contamination {φ ψ : Claim Entry Context} {w w' : Record Entry} {ξ : Context}
    (hφw : φ w ξ) (hψw : ψ w ξ) (hψw' : ¬ ψ w' ξ) (hext : w ⊑ w') :
    ¬ Factoring.Monotone (prefixGrowth Entry) (Claim.and φ ψ) := by
  intro hmono
  exact hψw' (hmono w w' ξ ⟨hφw, hψw⟩ hext).2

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

/-- **`Determined`, contaminated exactly on overlap** — the identical structure at
    the other axis, over a context pair instead of a record extension. -/
theorem and_determined_contamination {φ ψ : Claim Entry Context} {w : Record Entry} {ξ₁ ξ₂ : Context}
    (hφ : φ w ξ₁) (hψ1 : ψ w ξ₁) (hψ2 : ¬ ψ w ξ₂) :
    ¬ Factoring.Determined (Claim.and φ ψ) := by
  intro hdet
  exact hψ2 ((hdet w ξ₁ ξ₂).mp ⟨hφ, hψ1⟩).2

end Composition
end Monimic
