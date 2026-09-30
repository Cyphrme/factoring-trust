import Core.Endurance

/-!
# Corollaries — the determination gate, EON, and the order of failure

Displays scoped inside the snapshot/endurance characterizations of `Core.Snapshot`
and `Core.Endurance`:

* the **determination gate** — a claim that is not record-determined admits no scheme
  at any stratum, since the underlying fact (`snapshot_characterization_determined`)
  does not depend on the verifier's certifiability at all. It is the determination
  trilemma's impossibility corner (offline, sound, complete: pick two), the CAP
  reading, as `eon_trilemma_impossibility` below is the monotonicity one;
* **the EON trilemma's impossibility corner** — no scheme for a **non-monotone**
  claim is both offline and eternal. Offline is not a separate hypothesis:
  `Scheme.V`'s type already excludes record/oracle/clock/`ξ` access, so every
  `Scheme` in this model is offline by construction — what remains to state is
  the impossibility content itself, a direct consequence of
  `characterization_oracle`'s forward direction;
* **`failureMode`** — the three conditions checked in order, the first that
  fails being the mode.
-/

namespace EonEalm

variable {Entry Context : Type}

/-- A claim that is not record-determined admits no snapshot-sound scheme over any
    commitment — the contrapositive of `snapshot_characterization_determined`, and
    hence a fortiori no enduring-sound scheme either (via
    `enduringSound_snapshotSound`).

    This is the determination trilemma's impossibility corner: offline, sound,
    complete, for a claim the record does not determine — pick two. Every `Scheme`
    is offline by the type of `V` and complete by its `completeness` field, so the
    statement is the missing soundness. It is the reading behind CAP: a verifier
    that sees only the commitment cannot tell apart two contexts that leave the
    record the same, and completeness at one forces acceptance at the other. A
    direct consequence of `snapshot_characterization_determined`. -/
theorem determination_gate {Comm : Type} {Γ : Factoring.Commitment (prefixGrowth Entry) Comm} {φ : Claim Entry Context}
    (hnd : ¬ Factoring.Determined φ) : ¬ ∃ S : Scheme Γ φ, SnapshotSound S :=
  fun ⟨S, hsound⟩ => hnd (snapshot_characterization_determined S hsound)

/-- The EON trilemma's impossibility corner: offline, unexpiring, non-monotone — pick
    two. An enduring scheme forces monotonicity (`characterization_oracle`), so a
    non-monotone claim has none. -/
theorem eon_trilemma_impossibility {Comm : Type} (Γ : Factoring.Commitment (prefixGrowth Entry) Comm)
    (φ : Claim Entry Context) (hnm : ¬ Factoring.Monotone (prefixGrowth Entry) φ) :
    ¬ ∃ S : Scheme Γ φ, EnduringSound S :=
  fun h => hnm ((characterization_oracle Γ φ).mp h).2

/-! ## `failureMode` — the ordered gates

`determination_gate` above, `Core.Stratum.snapshot_oracle`, and
`Core.Stratum.characterization_oracle` are three separately-stated
biconditionals that share a nesting: determination gates everything,
certifiability additionally gates snapshot-soundness, monotonicity additionally
gates enduring-soundness. `failureMode` below is the single evaluator that makes
"verification fails in order, and the first failing gate is the mode" a
theorem rather than a reading of three theorems side by side — it repackages
the same three biconditionals and introduces no new axiom or hypothesis
beyond theirs. -/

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
/-- **`failureMode φ`**: the least axis that fails for `φ`, `none` when all
    three hold. `Determined`, `Certifiable`, and `Monotone` carry no
    `Decidable` instance over the abstract `Record`/`Context` this
    Mathlib-free package works with, so the branching goes through
    `Classical.propDecidable` — licensed by `Classical.choice`, already in
    every theorem's axiom budget here, and consumed by this `def` for the
    branching alone. `failureMode` is a function of `φ` alone; the theorems
    below still quantify over a commitment `Γ` because `Scheme Γ φ` does. -/
noncomputable def failureMode (φ : Claim Entry Context) : Option Axis :=
  if Factoring.Determined φ then
    if Factoring.Certifiable oracle () φ then
      if Factoring.Monotone (prefixGrowth Entry) φ then none else some .monotonicity
    else some .certifiability
  else some .determination

/-- **The four ways `failureMode` can land**, read off its own `ite`
    nesting by hand (no `split_ifs` — `Core` stays Mathlib-free, and that
    tactic lives in `Mathlib.Tactic.SplitIfs`). Every downstream theorem below
    case-splits on this rather than re-unfolding `failureMode` itself. -/
theorem failureMode_cases (φ : Claim Entry Context) :
    (¬ Factoring.Determined φ ∧ failureMode φ = some .determination) ∨
    (Factoring.Determined φ ∧ ¬ Factoring.Certifiable oracle () φ ∧
      failureMode φ = some .certifiability) ∨
    (Factoring.Certifiable oracle () φ ∧ ¬ Factoring.Monotone (prefixGrowth Entry) φ ∧
      failureMode φ = some .monotonicity) ∨
    (Factoring.Certifiable oracle () φ ∧ Factoring.Monotone (prefixGrowth Entry) φ ∧
      failureMode φ = none) := by
  unfold failureMode
  by_cases hd : Factoring.Determined φ
  · by_cases hc : Factoring.Certifiable oracle () φ
    · by_cases hm : Factoring.Monotone (prefixGrowth Entry) φ
      · exact Or.inr (Or.inr (Or.inr ⟨hc, hm, by rw [if_pos hd, if_pos hc, if_pos hm]⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨hc, hm, by rw [if_pos hd, if_pos hc, if_neg hm]⟩))
    · exact Or.inr (Or.inl ⟨hd, hc, by rw [if_pos hd, if_neg hc]⟩)
  · exact Or.inl ⟨hd, by rw [if_neg hd]⟩

/-- **Base case.** Once `failureMode` reaches `.determination`, no scheme of
    *either* soundness flavor exists: snapshot-soundness fails by
    `determination_gate` directly, and enduring-soundness fails a fortiori
    (`enduringSound_snapshotSound` would otherwise hand `determination_gate`
    a snapshot-sound witness). -/
theorem failureMode_determination_no_scheme {Comm : Type}
    (Γ : Factoring.Commitment (prefixGrowth Entry) Comm) (φ : Claim Entry Context)
    (h : failureMode φ = some .determination) :
    (¬ ∃ S : Scheme Γ φ, SnapshotSound S) ∧ (¬ ∃ S : Scheme Γ φ, EnduringSound S) := by
  rcases failureMode_cases φ with ⟨hnd, _⟩ | ⟨_, _, heq⟩ | ⟨_, _, heq⟩ | ⟨_, _, heq⟩
  · exact ⟨determination_gate hnd,
      fun ⟨S, hS⟩ => determination_gate hnd ⟨S, enduringSound_snapshotSound hS⟩⟩
  · exact absurd (h.symm.trans heq) (by decide)
  · exact absurd (h.symm.trans heq) (by decide)
  · exact absurd (h.symm.trans heq) (by decide)

/-- **Snapshot level.** A snapshot-sound scheme exists iff `failureMode` has
    not stopped at `.determination` or `.certifiability` — i.e. is `none` or
    `.monotonicity`, the one axis snapshot-soundness never depends on. Exactly
    `snapshot_oracle`, repackaged through `failureMode`. -/
theorem failureMode_le_certifiability_iff {Comm : Type}
    (Γ : Factoring.Commitment (prefixGrowth Entry) Comm) (φ : Claim Entry Context) :
    (failureMode φ = none ∨ failureMode φ = some .monotonicity) ↔
      ∃ S : Scheme Γ φ, SnapshotSound S := by
  rw [snapshot_oracle, ← Factoring.oracle_certifiable_iff]
  rcases failureMode_cases φ with ⟨hnd, heq⟩ | ⟨_, hnc, heq⟩ | ⟨hc, _, heq⟩ | ⟨hc, _, heq⟩
  · rw [heq]
    exact ⟨fun h => absurd h (by decide), fun hc => absurd hc.determined hnd⟩
  · rw [heq]
    exact ⟨fun h => absurd h (by decide), fun hc => absurd hc hnc⟩
  · rw [heq]
    exact ⟨fun _ => hc, fun _ => Or.inr rfl⟩
  · rw [heq]
    exact ⟨fun _ => hc, fun _ => Or.inl rfl⟩

/-- **Enduring level.** An enduring-sound scheme exists iff every gate passes
    — `failureMode` is `none`. Exactly `characterization_oracle`, repackaged
    through `failureMode`. -/
theorem failureMode_eq_none_iff {Comm : Type} (Γ : Factoring.Commitment (prefixGrowth Entry) Comm)
    (φ : Claim Entry Context) :
    failureMode φ = none ↔ ∃ S : Scheme Γ φ, EnduringSound S := by
  rw [characterization_oracle, ← Factoring.oracle_certifiable_iff]
  rcases failureMode_cases φ with ⟨hnd, heq⟩ | ⟨_, hnc, heq⟩ | ⟨_, hnm, heq⟩ | ⟨hc, hm, heq⟩
  · rw [heq]
    exact ⟨fun h => absurd h (by decide), fun ⟨hc, _⟩ => absurd hc.determined hnd⟩
  · rw [heq]
    exact ⟨fun h => absurd h (by decide), fun ⟨hc, _⟩ => absurd hc hnc⟩
  · rw [heq]
    exact ⟨fun h => absurd h (by decide), fun ⟨_, hm⟩ => absurd hm hnm⟩
  · rw [heq]
    exact ⟨fun _ => ⟨hc, hm⟩, fun _ => rfl⟩

end EonEalm
