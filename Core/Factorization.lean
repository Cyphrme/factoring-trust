import Core.Axes
import Core.Corollaries

/-!
# Factorization — the record-side form of the two axes, and the ordered gates

The two algebraic facts the factorization display (`Effective.factorization_COMP`)
assembles: determination is membership in the image of the context-forgetting
pullback, and monotonicity of a determined claim is exactly up-closure of its
projection along `⊑`.

## The ordered gates

`Core.Corollaries.determination_gate`, `Core.Snapshot.snapshot_characterization`,
and `Core.Endurance.endurance_iff_monotone` (packaged fiber-free as
`trichotomy_ALL_iff`) are three separately-stated biconditionals that happen to
share a nesting: determination gates everything, certifiability additionally
gates snapshot-soundness, monotonicity additionally gates enduring-soundness.
`failureMode` below is the single evaluator that makes "verification fails in
order, and the first failing gate is the mode" a theorem rather than a reading
of three theorems side by side — it repackages the same three biconditionals
and introduces no new axiom or hypothesis beyond theirs.
-/

namespace EonEalm

/-- A determined claim equals its own record-only projection, restated as
    ambient-context-blind. The `Eq` (not just `Iff`) form `determined_iff_factors`
    packages existentially. -/
theorem determined_eq_proj {φ : Claim} (hd : Determined φ) :
    φ = fun w _ => determinedProj φ hd w :=
  funext fun w => funext fun ξ => propext (determinedProj_iff hd w ξ).symm

/-- Determination, restated: `φ` is record-determined iff it factors through some
    record-only predicate `ψ`, i.e. is in the image of the pullback along
    `World → Record`. -/
theorem determined_iff_factors (φ : Claim) :
    Determined φ ↔ ∃ ψ : Record → Prop, φ = fun w _ => ψ w := by
  constructor
  · intro hd
    exact ⟨determinedProj φ hd, determined_eq_proj hd⟩
  · rintro ⟨ψ, rfl⟩
    exact fun _ _ _ => Iff.rfl

/-- Up-closure along `⊑`: the record-only analogue of `Monotone`. -/
def UpClosed (ψ : Record → Prop) : Prop := ∀ w w', w ⊑ w' → ψ w → ψ w'

/-- For a determined `φ`, monotonicity is exactly up-closure of its projection.
    The forward direction is `determinedProj_monotone`; the reverse transports
    up-closure back across the projection at a fixed witness context. -/
theorem monotone_iff_projUpClosed {φ : Claim} (hd : Determined φ) :
    Monotone φ ↔ UpClosed (determinedProj φ hd) := by
  constructor
  · intro hm w w' hext h
    exact determinedProj_monotone hd hm w w' h hext
  · intro hup w w' ξ hφ hext
    have h1 : determinedProj φ hd w := (determinedProj_iff hd w ξ).mpr hφ
    exact (determinedProj_iff hd w' ξ).mp (hup w w' hext h1)

/-! ## `failureMode` (Q2) -/

/-- The three gates a scheme's existence is checked against, in the order the
    paper's prose checks them: nothing downstream of a failed gate is
    reachable, so `failureMode` never needs to look past the first one that
    fails. -/
inductive Axis where
  | determination
  | certifiability
  | monotonicity
  deriving DecidableEq, Repr

open Classical in
/-- **`failureMode Γ φ`**: the least axis that fails for `φ`, `none` when all
    three hold. `Determined`, `NPMembership`, and `Monotone` carry no
    `Decidable` instance over the abstract `Record`/`Context` this
    Mathlib-free package works with, so the branching goes through
    `Classical.propDecidable` — licensed by `Classical.choice`, already in
    every theorem's axiom budget here, and consumed by this `def` for the
    branching alone. `Γ` fixes only which `Scheme` family the statements below
    quantify over; `failureMode` itself never inspects it. -/
noncomputable def failureMode {Comm : Type} (_Γ : Commitment Comm) (φ : Claim) :
    Option Axis :=
  if hd : Determined φ then
    if _hnp : NPMembership (determinedProj φ hd) then
      if Monotone φ then none else some .monotonicity
    else some .certifiability
  else some .determination

/-- **The four ways `failureMode` can land**, read off its own `dite`/`ite`
    nesting by hand (no `split_ifs` — `Core` stays Mathlib-free, and that
    tactic lives in `Mathlib.Tactic.SplitIfs`). Every downstream theorem below
    case-splits on this rather than re-unfolding `failureMode` itself. -/
theorem failureMode_cases {Comm : Type} (Γ : Commitment Comm) (φ : Claim) :
    (¬ Determined φ ∧ failureMode Γ φ = some .determination) ∨
    (∃ hd : Determined φ, ¬ NPMembership (determinedProj φ hd) ∧
      failureMode Γ φ = some .certifiability) ∨
    (∃ hd : Determined φ, ∃ _hnp : NPMembership (determinedProj φ hd), ¬ Monotone φ ∧
      failureMode Γ φ = some .monotonicity) ∨
    (∃ hd : Determined φ, ∃ _hnp : NPMembership (determinedProj φ hd), Monotone φ ∧
      failureMode Γ φ = none) := by
  unfold failureMode
  by_cases hd : Determined φ
  · by_cases hnp : NPMembership (determinedProj φ hd)
    · by_cases hm : Monotone φ
      · exact Or.inr (Or.inr (Or.inr ⟨hd, hnp, hm, by rw [dif_pos hd, dif_pos hnp, if_pos hm]⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨hd, hnp, hm, by rw [dif_pos hd, dif_pos hnp, if_neg hm]⟩))
    · exact Or.inr (Or.inl ⟨hd, hnp, by rw [dif_pos hd, dif_neg hnp]⟩)
  · exact Or.inl ⟨hd, by rw [dif_neg hd]⟩

/-- **Base case.** Once `failureMode` reaches `.determination`, no scheme of
    *either* soundness flavor exists: snapshot-soundness fails by
    `determination_gate` directly, and enduring-soundness fails a fortiori
    (`enduringSound_snapshotSound` would otherwise hand `determination_gate`
    a snapshot-sound witness). -/
theorem failureMode_determination_no_scheme {Comm : Type} (Γ : Commitment Comm)
    (φ : Claim) (h : failureMode Γ φ = some .determination) :
    (¬ ∃ S : Scheme Γ φ, SnapshotSound S) ∧ (¬ ∃ S : Scheme Γ φ, EnduringSound S) := by
  rcases failureMode_cases Γ φ with ⟨hnd, _⟩ | ⟨hd, _, heq⟩ | ⟨hd, _, _, heq⟩ | ⟨hd, _, _, heq⟩
  · exact ⟨determination_gate hnd,
      fun ⟨S, hS⟩ => determination_gate hnd ⟨S, enduringSound_snapshotSound hS⟩⟩
  · exact absurd (h.symm.trans heq) (by decide)
  · exact absurd (h.symm.trans heq) (by decide)
  · exact absurd (h.symm.trans heq) (by decide)

/-- **Snapshot level.** A snapshot-sound scheme exists iff `failureMode` has
    not stopped at `.determination` or `.certifiability` — i.e. is `none` or
    `.monotonicity`, the one axis snapshot-soundness never depends on. Exactly
    `Core.Snapshot.snapshot_characterization`, repackaged through `failureMode`. -/
theorem failureMode_le_certifiability_iff {Comm : Type} (Γ : Commitment Comm)
    (φ : Claim) :
    (failureMode Γ φ = none ∨ failureMode Γ φ = some .monotonicity) ↔
      ∃ S : Scheme Γ φ, SnapshotSound S := by
  rw [snapshot_characterization]
  rcases failureMode_cases Γ φ with
    ⟨hnd, heq⟩ | ⟨hd, hnnp, heq⟩ | ⟨hd, hnp, _, heq⟩ | ⟨hd, hnp, _, heq⟩
  · rw [heq]
    exact ⟨fun h => absurd h (by decide), fun ⟨hd, _⟩ => absurd hd hnd⟩
  · rw [heq]
    refine ⟨fun h => absurd h (by decide), fun ⟨hd', hnp'⟩ => absurd hnp' ?_⟩
    exact hnnp
  · rw [heq]
    exact ⟨fun _ => ⟨hd, hnp⟩, fun _ => Or.inr rfl⟩
  · rw [heq]
    exact ⟨fun _ => ⟨hd, hnp⟩, fun _ => Or.inl rfl⟩

/-- **Enduring level.** An enduring-sound scheme exists iff every gate passes
    — `failureMode` is `none`. Exactly `trichotomy_ALL_iff`, repackaged
    through `failureMode`. -/
theorem failureMode_eq_none_iff {Comm : Type} (Γ : Commitment Comm) (φ : Claim) :
    failureMode Γ φ = none ↔ ∃ S : Scheme Γ φ, EnduringSound S := by
  rw [trichotomy_ALL_iff]
  rcases failureMode_cases Γ φ with
    ⟨hnd, heq⟩ | ⟨hd, hnnp, heq⟩ | ⟨hd, hnp, hnm, heq⟩ | ⟨hd, hnp, hm, heq⟩
  · rw [heq]
    exact ⟨fun h => absurd h (by decide), fun ⟨hd, _, _⟩ => absurd hd hnd⟩
  · rw [heq]
    exact ⟨fun h => absurd h (by decide), fun ⟨hd', hnp', _⟩ => absurd hnp' hnnp⟩
  · rw [heq]
    exact ⟨fun h => absurd h (by decide), fun ⟨hd', hnp', hm'⟩ => absurd hm' hnm⟩
  · rw [heq]
    exact ⟨fun _ => ⟨hd, hnp, hm⟩, fun _ => rfl⟩

end EonEalm
