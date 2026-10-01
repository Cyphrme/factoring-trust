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

**No rule from the parts' conditions is exact** (`no_exact_rule`), for any
of the three connectives, at any stratum, over any alphabet with an entry
and any context type with two contexts. For `∧` and `∨` the failure is
inherent: an exact rule would make a claim's three bits a summary from
which the compound's determination is computed, so by the atoms lemmas the
bits would determine the claim, yet "the context is `ξ₁`" and its negation
share them. For `¬` the failure is the summary's: that claim and "the
context is `ξ₁` or the record is non-empty" share their bits while only the
first one's negation is monotone, and once the summary records the
negation's two bits negation is exact (`exact_not_rule`).
-/

namespace Factoring

universe u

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

open Classical in
/-- **No rule from the parts' conditions gives the compound's**, for any of
    the three connectives, at any stratum `S`, over any alphabet with an
    entry and any context type with two contexts. -/
theorem no_exact_rule (S : Stratum.{u}) (eR : S.Enc (Record Entry))
    (hnt : ∃ ξ ξ' : Context, ξ ≠ ξ') (e : Entry) :
    (¬ ∃ f : Bool × Bool × Bool → Bool × Bool × Bool → Bool × Bool × Bool,
      ∀ φ ψ : Claim Entry Context, conditions S eR (prefixGrowth Entry) (Claim.and φ ψ) =
        f (conditions S eR (prefixGrowth Entry) φ) (conditions S eR (prefixGrowth Entry) ψ)) ∧
    (¬ ∃ f : Bool × Bool × Bool → Bool × Bool × Bool → Bool × Bool × Bool,
      ∀ φ ψ : Claim Entry Context, conditions S eR (prefixGrowth Entry) (Claim.or φ ψ) =
        f (conditions S eR (prefixGrowth Entry) φ) (conditions S eR (prefixGrowth Entry) ψ)) ∧
    (¬ ∃ f : Bool × Bool × Bool → Bool × Bool × Bool,
      ∀ φ : Claim Entry Context, conditions S eR (prefixGrowth Entry) (Claim.not φ) =
        f (conditions S eR (prefixGrowth Entry) φ)) := by
  obtain ⟨ξ₁, ξ₂, hne⟩ := hnt
  let β := conditions (X := Context) S eR (prefixGrowth Entry)
  let κ := contextClaim Entry ξ₁
  let ν : Claim Entry Context := fun w ξ => ξ = ξ₁ ∨ w ≠ []
  have κ_nd : ¬ Determined κ := fun h => hne ((h [] ξ₁ ξ₂).mp rfl).symm
  have ν_nd : ¬ Determined ν := fun h =>
    ((h [] ξ₁ ξ₂).mp (Or.inl rfl)).elim (fun h' => hne h'.symm) (fun h' => h' rfl)
  have κ_m : Monotone (prefixGrowth Entry) κ := fun _ _ _ h _ => h
  have nκ_m : Monotone (prefixGrowth Entry) (Claim.not κ) := fun _ _ _ h _ => h
  have ν_m : Monotone (prefixGrowth Entry) ν := by
    rintro w _ ξ (h | h) ⟨u, rfl⟩
    · exact Or.inl h
    · exact Or.inr fun h' => h (List.append_eq_nil_iff.mp h').1
  have nν_nm : ¬ Monotone (prefixGrowth Entry) (Claim.not ν) := fun h =>
    h [] [e] ξ₂ (fun h' => h'.elim (fun h'' => hne h''.symm) (fun h'' => h'' rfl)) ⟨[e], rfl⟩
      (Or.inr (List.cons_ne_nil e []))
  -- An undetermined claim is not certifiable, so its bits are fixed by its monotonicity.
  have bits : ∀ φ : Claim Entry Context, ¬ Determined φ → Monotone (prefixGrowth Entry) φ →
      β φ = (false, false, true) := fun φ hnd hm => by
    have hnc : ¬ Certifiable S eR φ := fun h => hnd h.determined
    simp only [β, conditions, decide_eq_false hnd, decide_eq_false hnc, decide_eq_true hm]
  have hκ := bits κ κ_nd κ_m
  have hnκ := bits (Claim.not κ) (fun h => κ_nd (not_determined_iff.mp h)) nκ_m
  have κ_ne : κ ≠ Claim.not κ := fun h => by
    have := congrFun (congrFun h []) ξ₁
    simp [κ, contextClaim, Claim.not] at this
  refine ⟨fun ⟨f, hf⟩ => ?_, fun ⟨f, hf⟩ => ?_, fun ⟨f, hf⟩ => ?_⟩
  · refine κ_ne (and_det_summary_injective ⟨ξ₁, ξ₂, hne⟩ β (fun a b => (f a b).1 = true)
      (fun φ ψ => ?_) (hκ.trans hnκ.symm))
    show _ ↔ (f (β φ) (β ψ)).1 = true
    rw [← hf φ ψ]
    simp only [conditions, decide_eq_true_iff]
  · refine κ_ne (or_det_summary_injective ⟨ξ₁, ξ₂, hne⟩ β (fun a b => (f a b).1 = true)
      (fun φ ψ => ?_) (hκ.trans hnκ.symm))
    show _ ↔ (f (β φ) (β ψ)).1 = true
    rw [← hf φ ψ]
    simp only [conditions, decide_eq_true_iff]
  · have hβ : β κ = β ν := hκ.trans (bits ν ν_nd ν_m).symm
    have h : β (Claim.not κ) = β (Claim.not ν) := by
      show conditions S eR (prefixGrowth Entry) (Claim.not κ) =
        conditions S eR (prefixGrowth Entry) (Claim.not ν)
      rw [hf κ, hf ν]
      exact congrArg f hβ
    have h3 := congrArg (fun b => b.2.2) h
    simp only [β, conditions] at h3
    exact nν_nm (of_decide_eq_true (h3 ▸ decide_eq_true nκ_m))

end Factoring
