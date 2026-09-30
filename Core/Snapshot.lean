import Core.Stratum

/-!
# Snapshot — the snapshot characterization

`φ` admits a snapshot-sound scheme iff record-determined ∧ `φ̂` is oracle-certifiable:
`snapshot_at` at the oracle stratum.

The list model's snapshot scheme is kept as an object, since `Transport.Lifting`
studies it: its verifier `C(c.w) = h ∧ Chk(c.w, c.t)` is `Factoring.snapshotVerifier`
at the list model, and the same verifier replayed against a function not assumed
injective is what `Core.CollisionExtraction` reduces to an exhibited collision.
-/

namespace EonEalm

variable {Entry Context : Type} [Nonempty Context]

/-- The witness/checker construction: `c := (w, t)`, `t` an oracle witness for `φ̂(w)`;
    `V` checks `C(w) = h ∧ Chk(w, t)`. Includes non-monotone determined claims (e.g.
    sparse-Merkle non-membership). Completeness exhibits `c` directly from the oracle
    witness — no prover function is bundled. -/
def snapshotScheme {Comm : Type} (Γ : Factoring.Commitment (prefixGrowth Entry) Comm) (φ : Claim Entry Context)
    (hd : Factoring.Determined φ) (Witness : Type) (Chk : Record Entry → Witness → Prop)
    (hnp : ∀ w, determinedProj φ hd w ↔ ∃ t, Chk w t) : Scheme Γ φ where
  Proof := Record Entry × Witness
  V := Factoring.snapshotVerifier Γ.C Chk
  completeness := fun w ξ hφ => by
    have hφ' : determinedProj φ hd w := (determinedProj_iff hd w ξ).mpr hφ
    obtain ⟨t, ht⟩ := (hnp w).mp hφ'
    exact ⟨(w, t), rfl, ht⟩

/-- Snapshot characterization, packaged as a single iff (both directions):
    `snapshot_at` at the oracle stratum. -/
theorem snapshot_characterization {Comm : Type} (Γ : Factoring.Commitment (prefixGrowth Entry) Comm) (φ : Claim Entry Context) :
    (∃ S : Scheme Γ φ, SnapshotSound S) ↔
      ∃ hd : Factoring.Determined φ, HasChecker (determinedProj φ hd) := by
  rw [← snapshotAt_oracle_iff, snapshot_at (eR := ()) oracle_closed trivial trivial]
  simp only [certifiable_oracle_iff]

/-- Snapshot characterization, backward direction. -/
theorem snapshot_characterization_backward {Comm : Type} (Γ : Factoring.Commitment (prefixGrowth Entry) Comm) (φ : Claim Entry Context)
    (hd : Factoring.Determined φ) (hnp : HasChecker (determinedProj φ hd)) :
    ∃ S : Scheme Γ φ, SnapshotSound S :=
  (snapshot_characterization Γ φ).mpr ⟨hd, hnp⟩

end EonEalm
