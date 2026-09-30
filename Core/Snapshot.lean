import Core.Stratum

/-!
# Snapshot — the list model's snapshot scheme

`φ` admits a snapshot-sound scheme iff it is determined (`snapshot_oracle`),
`Factoring.snapshot` at the oracle stratum.

The list model's snapshot scheme is kept as an object, since `Transport.Lifting`
studies it: its verifier `C(c.w) = h ∧ Chk(c.w, c.t)` is `Factoring.snapshotVerifier`
at the list model, and the same verifier replayed against a function not assumed
injective is what `Core.CollisionExtraction` reduces to an exhibited collision.
-/

namespace EonEalm

variable {Entry Context : Type}

/-- The witness/checker construction: `c := (w, t)`, `t` a checker witness for
    `φ` at `w`; `V` checks `C(w) = h ∧ Chk(w, t)`. Includes non-monotone
    determined claims (e.g. sparse-Merkle non-membership). Completeness exhibits
    `c` directly from the checker witness — no prover function is bundled. -/
def snapshotScheme {Comm : Type} (Γ : Factoring.Commitment (prefixGrowth Entry) Comm)
    (φ : Claim Entry Context) (Witness : Type) (Chk : Record Entry → Witness → Prop)
    (hChk : ∀ w ξ, φ w ξ ↔ ∃ t, Chk w t) : Scheme Γ φ where
  Proof := Record Entry × Witness
  V := Factoring.snapshotVerifier Γ.C Chk
  completeness := fun w ξ hφ =>
    let ⟨t, ht⟩ := (hChk w ξ).mp hφ
    ⟨(w, t), rfl, ht⟩

end EonEalm
