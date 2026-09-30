import Core.Endurance

/-!
# Corollaries — the determination gate, EON, and the oracle-stratum packagings

Displays scoped inside the snapshot/endurance characterizations of `Core.Snapshot`
and `Core.Endurance`:

* the **determination gate** — a claim that is not record-determined admits no scheme
  at any stratum, since the underlying fact (`snapshot_characterization_determined`)
  does not depend on the verifier's certifiability at all. It is the determination
  trilemma's impossibility corner (offline, sound, complete: pick two), the CAP
  reading, as `eon_trilemma_impossibility` below is the monotonicity one;
* **`hasChecker_trivial`** — oracle-certifiability (`HasChecker`) is vacuously
  satisfiable for *any* predicate, so the results above sit at the oracle stratum until
  a genuinely certifiable witness replaces the checker;
* **`snapshot_iff_determined_ALL`** — folding `hasChecker_trivial` into the snapshot
  characterization collapses it to a plain iff with `Determined`, since the
  oracle-certifiability conjunct is never a genuine restriction at this stratum;
* **the EON trilemma's impossibility corner** — no scheme for a record-determined,
  oracle-certifiable, **non-monotone** claim is both offline and eternal. Offline is
  not a separate hypothesis: `Scheme.V`'s type already excludes record/oracle/clock/`ξ`
  access, so every `Scheme` in this model is offline by construction — what remains to
  state is the impossibility content itself, a direct two-line consequence of
  `endurance_iff_monotone`'s forward direction.
-/

namespace EonEalm

variable {Entry Context : Type} [Nonempty Context]

omit [Nonempty Context] in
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
    direct consequence of `snapshot_characterization`'s forward direction. -/
theorem determination_gate {Comm : Type} {Γ : Factoring.Commitment (prefixGrowth Entry) Comm} {φ : Claim Entry Context}
    (hnd : ¬ Factoring.Determined φ) : ¬ ∃ S : Scheme Γ φ, SnapshotSound S :=
  fun ⟨S, hsound⟩ => hnd (snapshot_characterization_determined S hsound)

/-- Oracle-certifiability is trivial: every predicate satisfies `HasChecker`,
    witnessed by `Unit` and `Chk w _ := ψ w`. The results built on `HasChecker`
    (`snapshot_characterization`, `endurance_iff_monotone`, `eon_trilemma_impossibility`)
    sit at the oracle stratum until a non-vacuous witness replaces this checker. -/
theorem hasChecker_trivial (ψ : Record Entry → Prop) : HasChecker ψ :=
  ⟨Unit, fun w _ => ψ w, fun _w => ⟨fun h => ⟨(), h⟩, fun ⟨_, h⟩ => h⟩⟩

/-- The snapshot characterization at the oracle stratum, folding in
    `hasChecker_trivial`: `φ` admits a snapshot-sound scheme iff `φ` is
    `Determined` — no separate certifiability conjunct, since it never restricts
    anything at this stratum. -/
theorem snapshot_iff_determined_ALL {Comm : Type} (Γ : Factoring.Commitment (prefixGrowth Entry) Comm) (φ : Claim Entry Context) :
    (∃ S : Scheme Γ φ, SnapshotSound S) ↔ Factoring.Determined φ := by
  constructor
  · rintro ⟨S, hsound⟩
    exact snapshot_characterization_determined S hsound
  · intro hd
    exact snapshot_characterization_backward Γ φ hd (hasChecker_trivial (determinedProj φ hd))

/-- The EON trilemma's impossibility corner: offline, unexpiring, non-monotone — pick
    two. A direct two-line consequence of `endurance_iff_monotone`'s forward
    direction. -/
theorem eon_trilemma_impossibility {Comm : Type} (Γ : Factoring.Commitment (prefixGrowth Entry) Comm) (φ : Claim Entry Context)
    (hd : Factoring.Determined φ) (hnp : HasChecker (determinedProj φ hd)) (hnm : ¬ Factoring.Monotone (prefixGrowth Entry) φ) :
    ¬ ∃ S : Scheme Γ φ, EnduringSound S := by
  intro hex
  exact hnm ((endurance_iff_monotone Γ φ hd hnp).mp hex)

/-! ## `failureMode` — the ordered gates

`determination_gate` above, `Core.Snapshot.snapshot_characterization`, and
`Core.Endurance.endurance_iff_monotone` (packaged fiber-free as
`Core.Stratum.trichotomy_ALL_iff`) are three separately-stated biconditionals that
happen to share a nesting: determination gates everything, certifiability
additionally gates snapshot-soundness, monotonicity additionally gates
enduring-soundness. `failureMode` below is the single evaluator that makes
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
    three hold. `Determined`, `HasChecker`, and `Monotone` carry no
    `Decidable` instance over the abstract `Record`/`Context` this
    Mathlib-free package works with, so the branching goes through
    `Classical.propDecidable` — licensed by `Classical.choice`, already in
    every theorem's axiom budget here, and consumed by this `def` for the
    branching alone. `failureMode` is a function of `φ` alone; the theorems
    below still quantify over a `Commitment Γ` because `Scheme Γ φ` does. -/
noncomputable def failureMode (φ : Claim Entry Context) : Option Axis :=
  if hd : Factoring.Determined φ then
    if _hnp : HasChecker (determinedProj φ hd) then
      if Factoring.Monotone (prefixGrowth Entry) φ then none else some .monotonicity
    else some .certifiability
  else some .determination

/-- **The four ways `failureMode` can land**, read off its own `dite`/`ite`
    nesting by hand (no `split_ifs` — `Core` stays Mathlib-free, and that
    tactic lives in `Mathlib.Tactic.SplitIfs`). Every downstream theorem below
    case-splits on this rather than re-unfolding `failureMode` itself. -/
theorem failureMode_cases (φ : Claim Entry Context) :
    (¬ Factoring.Determined φ ∧ failureMode φ = some .determination) ∨
    (∃ hd : Factoring.Determined φ, ¬ HasChecker (determinedProj φ hd) ∧
      failureMode φ = some .certifiability) ∨
    (∃ hd : Factoring.Determined φ, ∃ _hnp : HasChecker (determinedProj φ hd), ¬ Factoring.Monotone (prefixGrowth Entry) φ ∧
      failureMode φ = some .monotonicity) ∨
    (∃ hd : Factoring.Determined φ, ∃ _hnp : HasChecker (determinedProj φ hd), Factoring.Monotone (prefixGrowth Entry) φ ∧
      failureMode φ = none) := by
  unfold failureMode
  by_cases hd : Factoring.Determined φ
  · by_cases hnp : HasChecker (determinedProj φ hd)
    · by_cases hm : Factoring.Monotone (prefixGrowth Entry) φ
      · exact Or.inr (Or.inr (Or.inr ⟨hd, hnp, hm, by rw [dif_pos hd, dif_pos hnp, if_pos hm]⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨hd, hnp, hm, by rw [dif_pos hd, dif_pos hnp, if_neg hm]⟩))
    · exact Or.inr (Or.inl ⟨hd, hnp, by rw [dif_pos hd, dif_neg hnp]⟩)
  · exact Or.inl ⟨hd, by rw [dif_neg hd]⟩

/-- **Base case.** Once `failureMode` reaches `.determination`, no scheme of
    *either* soundness flavor exists: snapshot-soundness fails by
    `determination_gate` directly, and enduring-soundness fails a fortiori
    (`enduringSound_snapshotSound` would otherwise hand `determination_gate`
    a snapshot-sound witness). -/
theorem failureMode_determination_no_scheme {Comm : Type} (Γ : Factoring.Commitment (prefixGrowth Entry) Comm)
    (φ : Claim Entry Context) (h : failureMode φ = some .determination) :
    (¬ ∃ S : Scheme Γ φ, SnapshotSound S) ∧ (¬ ∃ S : Scheme Γ φ, EnduringSound S) := by
  rcases failureMode_cases φ with ⟨hnd, _⟩ | ⟨hd, _, heq⟩ | ⟨hd, _, _, heq⟩ | ⟨hd, _, _, heq⟩
  · exact ⟨determination_gate hnd,
      fun ⟨S, hS⟩ => determination_gate hnd ⟨S, enduringSound_snapshotSound hS⟩⟩
  · exact absurd (h.symm.trans heq) (by decide)
  · exact absurd (h.symm.trans heq) (by decide)
  · exact absurd (h.symm.trans heq) (by decide)

/-- **Snapshot level.** A snapshot-sound scheme exists iff `failureMode` has
    not stopped at `.determination` or `.certifiability` — i.e. is `none` or
    `.monotonicity`, the one axis snapshot-soundness never depends on. Exactly
    `Core.Snapshot.snapshot_characterization`, repackaged through `failureMode`. -/
theorem failureMode_le_certifiability_iff {Comm : Type} (Γ : Factoring.Commitment (prefixGrowth Entry) Comm)
    (φ : Claim Entry Context) :
    (failureMode φ = none ∨ failureMode φ = some .monotonicity) ↔
      ∃ S : Scheme Γ φ, SnapshotSound S := by
  rw [snapshot_characterization]
  rcases failureMode_cases φ with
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
theorem failureMode_eq_none_iff {Comm : Type} (Γ : Factoring.Commitment (prefixGrowth Entry) Comm) (φ : Claim Entry Context) :
    failureMode φ = none ↔ ∃ S : Scheme Γ φ, EnduringSound S := by
  rw [trichotomy_ALL_iff]
  rcases failureMode_cases φ with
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
