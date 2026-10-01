import Core.Operations.Connectives
import Core.Verification.AtTheLog

/-!
# Part 3, at the log

The connectives' examples at the log. The constant claims `falseClaim` and
`trueClaim` are determined and monotone for the cheapest reasons; `emptyClaim`,
"the record is empty", is determined and not monotone, lost at the first
entry appended.

**Contamination is conditional.** Mixing a non-monotone claim into a
compound need not cost the compound its monotonicity: a partner that never
holds where the claim breaks rescues it (`and_contamination_not_universal`,
`or_contamination_not_universal`), and the same holds of determination
(`and_determined_contamination_not_universal`). What holds without condition
is the overlap form: the compound inherits the break exactly when the
partner's truth overlaps the break point, and the partner's own conditions
are never used (`and_contamination`, `or_contamination`,
`and_determined_contamination`).
-/

namespace Factoring

variable {Entry Context : Type}

/-- The cheapest `Monotone` claim: never holds, so extension has nothing to
    preserve. -/
def falseClaim (Entry Context : Type) : Claim Entry Context := fun _ _ => False

/-- The other cheapest `Monotone` claim: always holds, so extension is a no-op. -/
def trueClaim (Entry Context : Type) : Claim Entry Context := fun _ _ => True

theorem falseClaim_monotone : Monotone (prefixGrowth Entry) (falseClaim Entry Context) := fun _ _ _ h _ => h.elim

theorem trueClaim_monotone : Monotone (prefixGrowth Entry) (trueClaim Entry Context) := fun _ _ _ _ _ => trivial

theorem falseClaim_determined : Determined (falseClaim Entry Context) := fun _ _ _ => Iff.rfl

theorem trueClaim_determined : Determined (trueClaim Entry Context) := fun _ _ _ => Iff.rfl

/-- "The record is empty": determined, and not monotone, since appending any
    entry falsifies it. -/
def emptyClaim (Entry Context : Type) : Claim Entry Context := fun w _ => w = []

theorem emptyClaim_not_monotone [Nonempty Context] (e : Entry) : ¬ Monotone (prefixGrowth Entry) (emptyClaim Entry Context) := by
  intro hmono
  have h0 : emptyClaim Entry Context [] (Classical.ofNonempty) := rfl
  have h1 : emptyClaim Entry Context [e] (Classical.ofNonempty) := hmono [] [e] (Classical.ofNonempty) h0 ⟨[e], rfl⟩
  injection h1

/-! ## Contamination is not universal

A partner whose truth never overlaps the break point rescues the compound. -/

theorem and_contamination_not_universal [Nonempty Context] (e : Entry) :
    Monotone (prefixGrowth Entry) (falseClaim Entry Context) ∧ ¬ Monotone (prefixGrowth Entry) (emptyClaim Entry Context) ∧
      Monotone (prefixGrowth Entry) (Claim.and (falseClaim Entry Context) (emptyClaim Entry Context)) :=
  ⟨falseClaim_monotone, emptyClaim_not_monotone e, fun _ _ _ h _ => h.1.elim⟩

theorem or_contamination_not_universal [Nonempty Context] (e : Entry) :
    Monotone (prefixGrowth Entry) (trueClaim Entry Context) ∧ ¬ Monotone (prefixGrowth Entry) (emptyClaim Entry Context) ∧
      Monotone (prefixGrowth Entry) (Claim.or (trueClaim Entry Context) (emptyClaim Entry Context)) :=
  ⟨trueClaim_monotone, emptyClaim_not_monotone e, fun _ _ _ _ _ => Or.inl trivial⟩

theorem and_determined_contamination_not_universal (hnt : ∃ ξ ξ' : Context, ξ ≠ ξ') :
    ∃ ξ₁ : Context, Determined (falseClaim Entry Context) ∧ ¬ Determined (contextClaim Entry ξ₁) ∧
      Determined (Claim.and (falseClaim Entry Context) (contextClaim Entry ξ₁)) := by
  obtain ⟨ξ₁, hnd⟩ := contextClaim_not_determined hnt
  exact ⟨ξ₁, falseClaim_determined, hnd, fun _ _ _ => ⟨fun h => h.1.elim, fun h => h.1.elim⟩⟩

/-! ## Contamination on overlap

The compound inherits the break exactly where the partner's truth overlaps the
break point. `and_contamination` does not assume `Monotone φ`, and
`and_determined_contamination` does not assume `Determined φ`. -/

/-- **`Monotone`, contaminated exactly on overlap.** If `ψ` fails `Monotone` at a
    concrete witness `(w, w', ξ)` and `φ` merely happens to hold at that same base
    point, the composite inherits `ψ`'s own failure verbatim — with nothing more
    assumed about `φ`. -/
theorem and_contamination {φ ψ : Claim Entry Context} {w w' : Record Entry} {ξ : Context}
    (hφw : φ w ξ) (hψw : ψ w ξ) (hψw' : ¬ ψ w' ξ) (hext : w ⊑ w') :
    ¬ Monotone (prefixGrowth Entry) (Claim.and φ ψ) := by
  intro hmono
  exact hψw' (hmono w w' ξ ⟨hφw, hψw⟩ hext).2

/-- The `∨` dual: contamination needs `φ` to fail at the extension point where `ψ`
    breaks, rather than to hold at the base point — the mirror condition, since `∨`
    only needs one disjunct at each end. -/
theorem or_contamination {φ ψ : Claim Entry Context} {w w' : Record Entry} {ξ : Context}
    (hψw : ψ w ξ) (hψw' : ¬ ψ w' ξ) (hφw' : ¬ φ w' ξ) (hext : w ⊑ w') :
    ¬ Monotone (prefixGrowth Entry) (Claim.or φ ψ) := by
  intro hmono
  cases hmono w w' ξ (Or.inr hψw) hext with
  | inl h => exact hφw' h
  | inr h => exact hψw' h

/-- **`Determined`, contaminated exactly on overlap** — the identical structure at
    the other axis, over a context pair instead of a record extension. -/
theorem and_determined_contamination {φ ψ : Claim Entry Context} {w : Record Entry} {ξ₁ ξ₂ : Context}
    (hφ : φ w ξ₁) (hψ1 : ψ w ξ₁) (hψ2 : ¬ ψ w ξ₂) :
    ¬ Determined (Claim.and φ ψ) := by
  intro hdet
  exact hψ2 ((hdet w ξ₁ ξ₂).mp ⟨hφ, hψ1⟩).2

end Factoring
