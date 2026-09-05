import Core.Endurance

/-!
# Corollaries — the determination gate, EON, and the oracle-stratum packagings

Four displays scoped inside the snapshot/endurance characterizations of `Core.Snapshot`
and `Core.Endurance`:

* the **determination gate** — a claim that is not record-determined admits no scheme
  at any stratum, since the underlying fact (`snapshot_characterization_determined`)
  does not depend on the verifier's certifiability at all;
* **`npMembership_trivial`** — oracle-certifiability (`NPMembership`) is vacuously
  satisfiable for *any* predicate, so the results above sit at the oracle stratum until
  a genuinely certifiable witness replaces the checker;
* **`snapshot_iff_determined_ALL`** — folding `npMembership_trivial` into the snapshot
  characterization collapses it to a plain iff with `Determined`, since the
  oracle-certifiability conjunct is never a genuine restriction at this stratum;
* **`trichotomy_ALL_iff`** — the unfibered oracle-stratum packaging of endurance: no
  external `hd`/`hnp` hypotheses, existentially quantified instead;
* **the EON trilemma's impossibility corner** — no scheme for a record-determined,
  oracle-certifiable, **non-monotone** claim is both offline and eternal. Offline is
  not a separate hypothesis: `Scheme.V`'s type already excludes record/oracle/clock/`ξ`
  access, so every `Scheme` in this model is offline by construction — what remains to
  state is the impossibility content itself, a direct two-line consequence of
  `endurance_iff_monotone`'s forward direction.
-/

namespace EonEalm

/-- A claim that is not record-determined admits no snapshot-sound scheme over any
    commitment — the contrapositive of `snapshot_characterization_determined`, and
    hence a fortiori no enduring-sound scheme either (via
    `enduringSound_snapshotSound`). -/
theorem determination_gate {Comm : Type} {Γ : Commitment Comm} {φ : Claim}
    (hnd : ¬ Determined φ) : ¬ ∃ S : Scheme Γ φ, SnapshotSound S :=
  fun ⟨S, hsound⟩ => hnd (snapshot_characterization_determined S hsound)

/-- Oracle-certifiability is trivial: every predicate satisfies `NPMembership`,
    witnessed by `Unit` and `Chk w _ := ψ w`. The results built on `NPMembership`
    (`snapshot_characterization`, `endurance_iff_monotone`, `eon_trilemma_impossibility`)
    sit at the oracle stratum until a non-vacuous witness replaces this checker. -/
theorem npMembership_trivial (ψ : Record → Prop) : NPMembership ψ :=
  ⟨Unit, fun w _ => ψ w, fun _w => ⟨fun h => ⟨(), h⟩, fun ⟨_, h⟩ => h⟩⟩

/-- **`DecMembership`** (C2): the decidable-stratum analogue of `NPMembership` —
    the same witness/checker shape, strengthened by requiring the checker's
    ∃-closure to be *decidable* at every record, not merely classically
    inhabited-or-not. This is `hChkDec`, one of the two hypotheses that
    actually define the decidable stratum; the other, `hVCDec` (decidability
    of the commitment's extension-verification relation `Γ.VC`), is a
    `Commitment`-level hypothesis this membership predicate does not encode
    — NOT, as a stray reading of the paper's prose might suggest, "classical
    decidability of the commitment's equality test," which was never this
    stratum's defining condition. -/
def DecMembership (ψ : Record → Prop) : Prop :=
  ∃ (Witness : Type) (Chk : Record → Witness → Prop),
    Nonempty (∀ w, Decidable (∃ t, Chk w t)) ∧ ∀ w, ψ w ↔ ∃ t, Chk w t

/-- **`decMembership_trivial`** (C2): the honesty mirror of `npMembership_trivial`
    — the decidable stratum is likewise satisfied trivially by every predicate,
    `Unit`-witnessed, `Chk w _ := ψ w`, decided by `Classical.propDecidable` (the
    same classical choice already in this package's axiom budget, consumed here
    to decide `ψ w` rather than to pick a witness).

    **"Adds no content" is true only of this classical iff — the biconditional
    holds vacuously for every `ψ`, exactly as `NPMembership` does — and it is
    FALSE of the decidable stratum's actual constructions**, which are
    Mathlib-free *and* `Classical`-free and carry a genuinely contentful
    decision procedure this trivial witness does not supply. That distinction
    is recorded here rather than left to be inferred from the theorem's own
    triviality, which cannot speak to it either way. -/
theorem decMembership_trivial (ψ : Record → Prop) : DecMembership ψ :=
  ⟨Unit, fun w _ => ψ w, ⟨fun _w => Classical.propDecidable _⟩,
    fun _w => ⟨fun h => ⟨(), h⟩, fun ⟨_, h⟩ => h⟩⟩

/-- The snapshot characterization at the oracle stratum, folding in
    `npMembership_trivial`: `φ` admits a snapshot-sound scheme iff `φ` is
    `Determined` — no separate certifiability conjunct, since it never restricts
    anything at this stratum. -/
theorem snapshot_iff_determined_ALL {Comm : Type} (Γ : Commitment Comm) (φ : Claim) :
    (∃ S : Scheme Γ φ, SnapshotSound S) ↔ Determined φ := by
  constructor
  · rintro ⟨S, hsound⟩
    exact snapshot_characterization_determined S hsound
  · intro hd
    exact snapshot_characterization_backward Γ φ hd (npMembership_trivial (determinedProj φ hd))

/-- The unfibered oracle-stratum packaging of endurance: `φ` admits an enduring-sound
    scheme iff `φ` is `Determined`, oracle-certifiable at its determined projection,
    and `Monotone` — assembled from `snapshot_characterization_determined`/`_np`,
    `endurance_forces_monotone`, and `endurance_construction`, with no external `hd`
    hypothesis threaded in from outside the statement. -/
theorem trichotomy_ALL_iff {Comm : Type} (Γ : Commitment Comm) (φ : Claim) :
    (∃ S : Scheme Γ φ, EnduringSound S) ↔
      ∃ hd : Determined φ, NPMembership (determinedProj φ hd) ∧ Monotone φ := by
  constructor
  · rintro ⟨S, hsound⟩
    have hssound : SnapshotSound S := enduringSound_snapshotSound hsound
    have hd : Determined φ := snapshot_characterization_determined S hssound
    have hnp : NPMembership (determinedProj φ hd) :=
      snapshot_characterization_np hd S hssound
    exact ⟨hd, hnp, endurance_forces_monotone hd hnp hsound⟩
  · rintro ⟨hd, hnp, hm⟩
    exact endurance_construction Γ φ hd hm hnp

/-- The EON trilemma's impossibility corner: offline, unexpiring, non-monotone — pick
    two. A direct two-line consequence of `endurance_iff_monotone`'s forward
    direction. -/
theorem eon_trilemma_impossibility {Comm : Type} (Γ : Commitment Comm) (φ : Claim)
    (hd : Determined φ) (hnp : NPMembership (determinedProj φ hd)) (hnm : ¬ Monotone φ) :
    ¬ ∃ S : Scheme Γ φ, EnduringSound S := by
  intro hex
  exact hnm ((endurance_iff_monotone Γ φ hd hnp).mp hex)

end EonEalm
