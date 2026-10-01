import Core.Commitment

/-!
# Schemes — the two constructions, as values of the scheme structure

`Core.Factoring` states a scheme once (`Scheme`): a certificate type, a
verifier that reads only a committed value and a certificate, and
completeness, with soundness along a relation as a predicate on it. This
module names the two schemes the characterization's reverse legs build, at
the oracle stratum and over any growth: the snapshot construction, whose
certificate is a record and a checker witness (`snapshotScheme`), and the
enduring construction, whose certificate is an anchor record, a checker
witness and an extension proof (`enduringScheme`). The constructions at a
bounded stratum are the same verifiers, `snapshotVerifier` and
`enduringVerifier`, with the stratum's encodings.

Completeness is stated as a certificate's **existence**, never as a bundled
efficient prover. Bundling a polynomial-time prover as scheme data would,
composed with a polynomial-time commitment and verifier, itself be a
polynomial-time decider for the claim's record projection. Since the
snapshot characterization is claimed for every determined claim at the
oracle, "a scheme exists" would then force every NP claim into P. The
forced direction (`Verifiable.certifiable`: the checker is the verifier
read at the record's commitment) needs only the verifier and the
certificate's existence.

Offline is not a separate hypothesis: `Scheme.V`'s type,
`Comm → Proof → Prop`, already excludes reading the record, an oracle, an
interaction, a clock or the context.

The existence of a sound scheme is `Verifiable` by definition, so the two
readings agree by `Iff.rfl` (`enduringSound_iff_verifiable`,
`snapshotSound_iff_verifiable`).
-/

namespace Factoring

universe u

variable {R X : Type}

/-! ## Soundness, read -/

section Read

variable {S : Stratum.{u}} {Comm : Type} {eC : S.Enc Comm} {C : R → Comm} {φ : R → X → Prop}

/-- A snapshot-sound scheme forces `φ` to be determined: completeness gives an
    accepting certificate at one context, and snapshot soundness, at the same
    record, gives `φ` at every other. -/
theorem SnapshotSound.determined {s : Scheme S eC C φ} (hsound : SnapshotSound s) :
    Determined φ :=
  Verifiable.determined (fun _ => rfl) ⟨s, hsound⟩

/-- Enduring soundness implies snapshot soundness, by reflexivity of growth. -/
theorem enduringSound_snapshotSound {G : Growth R} {s : Scheme S eC C φ}
    (h : EnduringSound G s) : SnapshotSound s :=
  fun w c hacc w' ξ hw => h w c hacc w' ξ (hw ▸ G.refl w)

/-- A scheme sound along the growth is an enduring verification: the
    definition of `Verifiable`, read. -/
theorem enduringSound_iff_verifiable (G : Growth R) :
    (∃ s : Scheme S eC C φ, EnduringSound G s) ↔ Verifiable S eC C G.grow φ :=
  Iff.rfl

/-- A scheme sound along equality is a snapshot verification. -/
theorem snapshotSound_iff_verifiable :
    (∃ s : Scheme S eC C φ, SnapshotSound s) ↔ Verifiable S eC C Eq φ :=
  Iff.rfl

end Read

/-! ## The two constructions, at the oracle -/

section Constructions

variable {G : Growth R} {Comm : Type}

/-- The snapshot construction: the certificate is a record and a checker
    witness `t` for `φ` there; the verifier recomputes the record's commitment
    and checks `t` (`snapshotVerifier`). It is complete for every claim the
    checker decides, monotone or not (sparse-Merkle non-membership, for
    instance). -/
def snapshotScheme (Γ : Commitment G Comm) (φ : R → X → Prop) (Cert : Type)
    (Chk : R → Cert → Prop) (hChk : ∀ w ξ, φ w ξ ↔ ∃ t, Chk w t) :
    Scheme oracle () Γ.C φ where
  Proof := R × Cert
  eP := ()
  V := snapshotVerifier Γ.C Chk
  dec := trivial
  complete := fun w ξ hφ =>
    let ⟨t, ht⟩ := (hChk w ξ).mp hφ
    ⟨(w, t), rfl, ht⟩

/-- The enduring construction: the certificate is an anchor record, a checker
    witness for it, and an extension proof from the anchor's commitment to the
    one presented (`enduringVerifier`). Completeness takes the record itself as
    the anchor, with the reflexive extension proof. -/
def enduringScheme (Γ : Commitment G Comm) (φ : R → X → Prop) (Cert : Type)
    (Chk : R → Cert → Prop) (hChk : ∀ w ξ, φ w ξ ↔ ∃ t, Chk w t) :
    Scheme oracle () Γ.C φ where
  Proof := R × Cert × Γ.VCProof
  eP := ()
  V := enduringVerifier Γ Chk
  dec := trivial
  complete := fun w ξ hφ =>
    let ⟨t, ht⟩ := (hChk w ξ).mp hφ
    let ⟨π, hπ⟩ := Γ.complete w w (G.refl w)
    ⟨(w, t, π), ht, hπ⟩

/-- The enduring construction is enduring-sound for a monotone claim
    (`enduringVerifier_sound`). -/
theorem enduringScheme_enduringSound (Γ : Commitment G Comm) (φ : R → X → Prop)
    (hm : Monotone G φ) (Cert : Type) (Chk : R → Cert → Prop)
    (hChk : ∀ w ξ, φ w ξ ↔ ∃ t, Chk w t) :
    EnduringSound G (enduringScheme Γ φ Cert Chk hChk) :=
  enduringVerifier_sound Γ hChk hm

end Constructions

end Factoring
