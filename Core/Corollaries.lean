import Core.Stratum

/-!
# Corollaries — the determination gate, EON, and the oracle-stratum packagings

Four displays scoped inside the snapshot/endurance characterizations of `Core.Snapshot`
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
* **`trichotomy_ALL_iff`** — the unfibered oracle-stratum packaging of endurance: no
  external `hd`/`hnp` hypotheses, existentially quantified instead. It is
  `Core.Stratum.trichotomy_at` at the `oracle` stratum;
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
theorem determination_gate {Comm : Type} {Γ : Commitment Entry Comm} {φ : Claim Entry Context}
    (hnd : ¬ Determined φ) : ¬ ∃ S : Scheme Γ φ, SnapshotSound S :=
  fun ⟨S, hsound⟩ => hnd (snapshot_characterization_determined S hsound)

/-- Oracle-certifiability is trivial: every predicate satisfies `HasChecker`,
    witnessed by `Unit` and `Chk w _ := ψ w`. The results built on `HasChecker`
    (`snapshot_characterization`, `endurance_iff_monotone`, `eon_trilemma_impossibility`)
    sit at the oracle stratum until a non-vacuous witness replaces this checker. -/
theorem hasChecker_trivial (ψ : Record Entry → Prop) : HasChecker ψ :=
  ⟨Unit, fun w _ => ψ w, fun _w => ⟨fun h => ⟨(), h⟩, fun ⟨_, h⟩ => h⟩⟩

/-- **`DecMembership`**: the decidable-stratum analogue of `HasChecker` —
    the same witness/checker shape, with an added conjunct naming the
    checker's ∃-closure decidable at every record. **That conjunct proves no
    stronger than `HasChecker` at this stratum**: `dec_is_not_stronger`
    below shows `DecMembership ψ ↔ HasChecker ψ` for every `ψ`, because
    wrapping the decision procedure in `Nonempty` erases which procedure it
    is and keeps only "some procedure exists" — a demand
    `Classical.propDecidable` meets for every predicate under this package's
    own axiom budget, the same way `decMembership_trivial` already meets it
    for `HasChecker`'s own trivial witness. This is `hChkDec`, one of the
    two hypotheses that actually define the decidable stratum; the other,
    `hVCDec` (decidability of the commitment's extension-verification
    relation `Γ.VC`), is a `Commitment`-level hypothesis this membership
    predicate does not encode — NOT, as a stray reading of the paper's prose
    might suggest, "classical decidability of the commitment's equality
    test," which was never this stratum's defining condition. The mirror is
    still worth having: it is the honesty companion to `hasChecker_trivial`,
    showing that a `Nonempty`-wrapped decidability conjunct buys the DEC
    stratum nothing beyond the oracle stratum — which is the point, not a
    defect in this definition. A genuinely stronger DEC-stratum notion needs
    the decision procedure carried as *data*, in a `Type`-valued structure
    rather than erased under `Nonempty`; this definition is deliberately the
    weaker, non-data-carrying one. -/
def DecMembership (ψ : Record Entry → Prop) : Prop :=
  ∃ (Witness : Type) (Chk : Record Entry → Witness → Prop),
    Nonempty (∀ w, Decidable (∃ t, Chk w t)) ∧ ∀ w, ψ w ↔ ∃ t, Chk w t

/-- **`dec_is_not_stronger`**: the mechanical form of `DecMembership`'s
    own doc comment — `DecMembership` and `HasChecker` coincide for every
    `ψ`. Forward: drop the `Nonempty` conjunct. Backward: supply it via
    `Classical.propDecidable`, exactly as `decMembership_trivial` already
    does for its own witness. -/
theorem dec_is_not_stronger (ψ : Record Entry → Prop) : DecMembership ψ ↔ HasChecker ψ := by
  constructor
  · rintro ⟨Witness, Chk, _, hiff⟩
    exact ⟨Witness, Chk, hiff⟩
  · rintro ⟨Witness, Chk, hiff⟩
    exact ⟨Witness, Chk, ⟨fun _w => Classical.propDecidable _⟩, hiff⟩

/-- **`decMembership_trivial`**: the honesty mirror of `hasChecker_trivial`
    — the decidable stratum is likewise satisfied trivially by every predicate,
    `Unit`-witnessed, `Chk w _ := ψ w`, decided by `Classical.propDecidable` (the
    same classical choice already in this package's axiom budget, consumed here
    to decide `ψ w` rather than to pick a witness).

    **"Adds no content" is true only of this classical iff — the biconditional
    holds vacuously for every `ψ`, exactly as `HasChecker` does — and it is
    FALSE of the decidable stratum's actual constructions**, which are
    Mathlib-free *and* `Classical`-free and carry a genuinely contentful
    decision procedure this trivial witness does not supply. That distinction
    is recorded here rather than left to be inferred from the theorem's own
    triviality, which cannot speak to it either way.

    **Omitted, and said so:** the ancestor package's `dec_rhs_collapses` —
    which folds `hasChecker_trivial` into `snapshot_characterization` to get
    `snapshot_iff_determined_ALL` above, at the oracle stratum — has no
    DEC-stratum counterpart here, because no DEC-stratum characterization
    biconditional (a `snapshot_characterization`/`trichotomy_ALL_iff` analogue
    stated over `DecMembership` rather than `HasChecker`) exists in this
    package for `decMembership_trivial` to fold into. The omission is a
    missing ancestor, not a proof this package failed to carry over. -/
theorem decMembership_trivial (ψ : Record Entry → Prop) : DecMembership ψ :=
  ⟨Unit, fun w _ => ψ w, ⟨fun _w => Classical.propDecidable _⟩,
    fun _w => ⟨fun h => ⟨(), h⟩, fun ⟨_, h⟩ => h⟩⟩

/-- The snapshot characterization at the oracle stratum, folding in
    `hasChecker_trivial`: `φ` admits a snapshot-sound scheme iff `φ` is
    `Determined` — no separate certifiability conjunct, since it never restricts
    anything at this stratum. -/
theorem snapshot_iff_determined_ALL {Comm : Type} (Γ : Commitment Entry Comm) (φ : Claim Entry Context) :
    (∃ S : Scheme Γ φ, SnapshotSound S) ↔ Determined φ := by
  constructor
  · rintro ⟨S, hsound⟩
    exact snapshot_characterization_determined S hsound
  · intro hd
    exact snapshot_characterization_backward Γ φ hd (hasChecker_trivial (determinedProj φ hd))

/-- The unfibered oracle-stratum packaging of endurance: `φ` admits an enduring-sound
    scheme iff `φ` is `Determined`, oracle-certifiable at its determined projection,
    and `Monotone`, with no external `hd` hypothesis threaded in from outside the
    statement. It is `trichotomy_at` at the `oracle` stratum, read through the two
    adapters that drop the stratum's trivial encodings. -/
theorem trichotomy_ALL_iff {Comm : Type} (Γ : Commitment Entry Comm) (φ : Claim Entry Context) :
    (∃ S : Scheme Γ φ, EnduringSound S) ↔
      ∃ hd : Determined φ, HasChecker (determinedProj φ hd) ∧ Monotone φ := by
  rw [← enduringAt_oracle_iff, trichotomy_at oracle_closed (oracleCommitment Γ)]
  simp only [certifiable_oracle_iff]

/-- The EON trilemma's impossibility corner: offline, unexpiring, non-monotone — pick
    two. A direct two-line consequence of `endurance_iff_monotone`'s forward
    direction. -/
theorem eon_trilemma_impossibility {Comm : Type} (Γ : Commitment Entry Comm) (φ : Claim Entry Context)
    (hd : Determined φ) (hnp : HasChecker (determinedProj φ hd)) (hnm : ¬ Monotone φ) :
    ¬ ∃ S : Scheme Γ φ, EnduringSound S := by
  intro hex
  exact hnm ((endurance_iff_monotone Γ φ hd hnp).mp hex)

/-! ## `failureMode` — the ordered gates

`determination_gate` above, `Core.Snapshot.snapshot_characterization`, and
`Core.Endurance.endurance_iff_monotone` (packaged fiber-free as
`trichotomy_ALL_iff` above) are three separately-stated biconditionals that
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
  if hd : Determined φ then
    if _hnp : HasChecker (determinedProj φ hd) then
      if Monotone φ then none else some .monotonicity
    else some .certifiability
  else some .determination

/-- **The four ways `failureMode` can land**, read off its own `dite`/`ite`
    nesting by hand (no `split_ifs` — `Core` stays Mathlib-free, and that
    tactic lives in `Mathlib.Tactic.SplitIfs`). Every downstream theorem below
    case-splits on this rather than re-unfolding `failureMode` itself. -/
theorem failureMode_cases (φ : Claim Entry Context) :
    (¬ Determined φ ∧ failureMode φ = some .determination) ∨
    (∃ hd : Determined φ, ¬ HasChecker (determinedProj φ hd) ∧
      failureMode φ = some .certifiability) ∨
    (∃ hd : Determined φ, ∃ _hnp : HasChecker (determinedProj φ hd), ¬ Monotone φ ∧
      failureMode φ = some .monotonicity) ∨
    (∃ hd : Determined φ, ∃ _hnp : HasChecker (determinedProj φ hd), Monotone φ ∧
      failureMode φ = none) := by
  unfold failureMode
  by_cases hd : Determined φ
  · by_cases hnp : HasChecker (determinedProj φ hd)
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
theorem failureMode_determination_no_scheme {Comm : Type} (Γ : Commitment Entry Comm)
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
theorem failureMode_le_certifiability_iff {Comm : Type} (Γ : Commitment Entry Comm)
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
theorem failureMode_eq_none_iff {Comm : Type} (Γ : Commitment Entry Comm) (φ : Claim Entry Context) :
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
