import Core.Snapshot

/-!
# Endurance — EALM: Endurance As Logical Monotonicity

For a determined `φ`, `φ` admits an **enduring** scheme iff `φ` is monotone
(`endurance_iff_monotone`). Both directions are `characterization_oracle`,
the characterization at the oracle stratum, where certifiability is
determination.

The list model's enduring scheme is kept as an object, since `Transport.Lifting`
studies it: its certificate is `(w₀, t, π)`, an anchor record, a checker witness
for `φ` at `w₀`, and an extension proof from `w₀`'s commitment. Its verifier is
`Factoring.enduringVerifier` at the list model, and its soundness is
`Factoring.enduringVerifier_sound`.
-/

namespace EonEalm

variable {Entry Context : Type}

/-- The verified enduring-scheme construction. Completeness exhibits `c` directly from
    the checker witness and the reflexive `VC`-completeness proof — no prover function
    is bundled. -/
def enduringScheme {Comm : Type} (Γ : Factoring.Commitment (prefixGrowth Entry) Comm)
    (φ : Claim Entry Context) (Witness : Type) (Chk : Record Entry → Witness → Prop)
    (hChk : ∀ w ξ, φ w ξ ↔ ∃ t, Chk w t) : Scheme Γ φ where
  Proof := Record Entry × Witness × Γ.VCProof
  V := Factoring.enduringVerifier Γ Chk
  completeness := fun w ξ hφ =>
    let ⟨t, ht⟩ := (hChk w ξ).mp hφ
    let ⟨π, hπ⟩ := Γ.complete w w (ext_refl w)
    ⟨(w, t, π), ht, hπ⟩

/-- The enduring scheme is enduring-sound for a monotone claim:
    `Factoring.enduringVerifier_sound` at prefix growth. -/
theorem enduringScheme_enduringSound {Comm : Type}
    (Γ : Factoring.Commitment (prefixGrowth Entry) Comm) (φ : Claim Entry Context)
    (hm : Factoring.Monotone (prefixGrowth Entry) φ) (Witness : Type)
    (Chk : Record Entry → Witness → Prop) (hChk : ∀ w ξ, φ w ξ ↔ ∃ t, Chk w t) :
    EnduringSound (enduringScheme Γ φ Witness Chk hChk) :=
  Factoring.enduringVerifier_sound Γ hChk hm

/-- Endurance construction, packaged: the reverse direction of
    `characterization_oracle`. -/
theorem endurance_construction {Comm : Type} (Γ : Factoring.Commitment (prefixGrowth Entry) Comm)
    (φ : Claim Entry Context) (hd : Factoring.Determined φ)
    (hm : Factoring.Monotone (prefixGrowth Entry) φ) : ∃ S : Scheme Γ φ, EnduringSound S :=
  (characterization_oracle Γ φ).mpr ⟨hd, hm⟩

/-- Endurance, packaged as a single iff: for a determined claim, an enduring
    scheme exists exactly when the claim is monotone. -/
theorem endurance_iff_monotone {Comm : Type} (Γ : Factoring.Commitment (prefixGrowth Entry) Comm)
    (φ : Claim Entry Context) (hd : Factoring.Determined φ) :
    (∃ S : Scheme Γ φ, EnduringSound S) ↔ Factoring.Monotone (prefixGrowth Entry) φ :=
  (characterization_oracle Γ φ).trans ⟨And.right, fun hm => ⟨hd, hm⟩⟩

end EonEalm
