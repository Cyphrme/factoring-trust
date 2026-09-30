import Core.Snapshot

/-!
# Endurance — EALM: Endurance As Logical Monotonicity

Scoped inside the snapshot characterization's gate: for record-determined `φ` with
`φ̂` oracle-certifiable, `φ` admits an **enduring** scheme iff `φ` is monotone. Both
directions are `trichotomy_ALL_iff`, the trichotomy at the oracle stratum.

The list model's enduring scheme is kept as an object, since `Transport.Lifting`
studies it: its certificate is `(w₀, t, π)`, an anchor record, an oracle witness for
`φ̂(w₀)`, and an extension proof from `w₀`'s commitment. Its verifier is
`Factoring.enduringVerifier` at the list model, and its soundness is
`Factoring.enduringVerifier_sound`.
-/

namespace EonEalm

variable {Entry Context : Type} [Nonempty Context]

/-- The verified enduring-scheme construction. Completeness exhibits `c` directly from
    the oracle witness and the reflexive `VC`-completeness proof — no prover function
    is bundled. -/
def enduringScheme {Comm : Type} (Γ : Factoring.Commitment (prefixGrowth Entry) Comm) (φ : Claim Entry Context)
    (hd : Factoring.Determined φ) (Witness : Type) (Chk : Record Entry → Witness → Prop)
    (hnp : ∀ w, determinedProj φ hd w ↔ ∃ t, Chk w t) : Scheme Γ φ where
  Proof := Record Entry × Witness × Γ.VCProof
  V := Factoring.enduringVerifier Γ Chk
  completeness := fun w ξ hφ => by
    have hφ' : determinedProj φ hd w := (determinedProj_iff hd w ξ).mpr hφ
    obtain ⟨t, ht⟩ := (hnp w).mp hφ'
    obtain ⟨π, hπ⟩ := Γ.complete w w (ext_refl w)
    exact ⟨(w, t, π), ht, hπ⟩

/-- The enduring scheme is enduring-sound for a monotone claim:
    `Factoring.enduringVerifier_sound` at prefix growth. -/
theorem enduringScheme_enduringSound {Comm : Type} (Γ : Factoring.Commitment (prefixGrowth Entry) Comm) (φ : Claim Entry Context)
    (hd : Factoring.Determined φ) (hm : Factoring.Monotone (prefixGrowth Entry) φ) (Witness : Type) (Chk : Record Entry → Witness → Prop)
    (hnp : ∀ w, determinedProj φ hd w ↔ ∃ t, Chk w t) :
    EnduringSound (enduringScheme Γ φ hd Witness Chk hnp) :=
  Factoring.enduringVerifier_sound Γ
    (fun w ξ => (determinedProj_iff hd w ξ).symm.trans (hnp w)) (G := prefixGrowth Entry) hm

/-- Endurance construction, packaged: the reverse direction of `trichotomy_ALL_iff`. -/
theorem endurance_construction {Comm : Type} (Γ : Factoring.Commitment (prefixGrowth Entry) Comm) (φ : Claim Entry Context)
    (hd : Factoring.Determined φ) (hm : Factoring.Monotone (prefixGrowth Entry) φ) (hnp : HasChecker (determinedProj φ hd)) :
    ∃ S : Scheme Γ φ, EnduringSound S :=
  (trichotomy_ALL_iff Γ φ).mpr ⟨hd, hnp, hm⟩

/-- Immediate from completeness + enduring soundness: `hφ` at `(w,ξ)` gives an
    accepting certificate `c` via completeness; enduring soundness on that `c` lifts
    `φ` to every `w' ⊒ w` at the *same* `ξ`, which is `Monotone` verbatim. Neither `hd`
    nor `hnp` is needed for this direction — they are carried only so the signature
    matches `endurance_iff_monotone`'s other leg. -/
theorem endurance_forces_monotone {Comm : Type} {Γ : Factoring.Commitment (prefixGrowth Entry) Comm} {φ : Claim Entry Context}
    (hd : Factoring.Determined φ) (_hnp : HasChecker (determinedProj φ hd)) {S : Scheme Γ φ}
    (hsound : EnduringSound S) : Factoring.Monotone (prefixGrowth Entry) φ :=
  (determined_monotone_of_enduringAt ((enduringAt_oracle_iff Γ φ).mpr ⟨S, hsound⟩)).2

/-- Endurance, packaged as a single iff. -/
theorem endurance_iff_monotone {Comm : Type} (Γ : Factoring.Commitment (prefixGrowth Entry) Comm) (φ : Claim Entry Context)
    (hd : Factoring.Determined φ) (hnp : HasChecker (determinedProj φ hd)) :
    (∃ S : Scheme Γ φ, EnduringSound S) ↔ Factoring.Monotone (prefixGrowth Entry) φ :=
  ⟨fun ⟨_, hS⟩ => endurance_forces_monotone hd hnp hS,
    fun hm => endurance_construction Γ φ hd hm hnp⟩

end EonEalm
