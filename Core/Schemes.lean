import Core.Commitment

/-!
# Schemes — the verification scheme and its soundness flavors

A scheme `(C, V)` for a claim `φ`, with completeness stated as **certificate
existence**, never a bundled efficient prover: `∀ (w, ξ) ⊨ φ, ∃ c, |c| ≤ poly(|w|) ∧
V(C(w), c) = 1`. Bundling a poly-time prover as scheme data would, composed with
poly-time `C`/`V`, itself be a poly-time decider for `φ̂` — since the snapshot
characterization is claimed for every determined claim at the oracle, "a
scheme exists" would force `φ̂ ∈ P` for arbitrary NP `φ̂`, an unconditional `P = NP`
obligation. Stating completeness as bare witness-existence avoids this; the forced
direction (`Verifiable.certifiable`: the checker is the verifier read at the
record's commitment) survives unconditionally from `V` poly-time and `|c|` bounded
alone, never from a poly prover.

Offline (self-containedness) is not a separate hypothesis to discharge: `Scheme.V`'s
type, `Comm → Proof → Prop`, already excludes record access, oracle access,
interaction, a clock, and `ξ` — the signature *is* the offline constraint. Poly-time
bounds (`V` poly-time, `|c| ≤ poly(|w|)`) are an effective-stratum concern this
Mathlib-free package does not encode.

The list model's scheme objects are kept, since the instances build and bound
them and `Transport.Lifting` studies them: the snapshot scheme's verifier
`C(c.w) = h ∧ Chk(c.w, c.t)` is `snapshotVerifier` at the list model
(and, replayed against a function not assumed injective, what
`Core.CollisionExtraction` reduces to an exhibited collision); the enduring
scheme's certificate is an anchor record, a checker witness and an extension
proof, its verifier `enduringVerifier` at the list model.
`EnduringAt`/`SnapshotAt` read the list model's schemes at a stratum, and
`trichotomy_at`/`snapshot_at` are `trichotomy`/`snapshot`
read through them.
-/

namespace Factoring

universe u

variable {Entry Context : Type}

/-- A scheme `(V)` for `φ` over commitment `Γ`, with completeness in ∃-certificate
    form — no bundled prover. -/
structure Scheme {Comm : Type} (Γ : Commitment (prefixGrowth Entry) Comm) (φ : Claim Entry Context) where
  /-- The certificate type. -/
  Proof : Type
  /-- The verifier. -/
  V : Comm → Proof → Prop
  /-- Completeness, ∃-certificate form: an accepting certificate exists for every
      `(w, ξ) ⊨ φ`; no efficient prover is asserted. -/
  completeness : ∀ w ξ, φ w ξ → ∃ c, V (Γ.C w) c

/-- Snapshot soundness (context-independence): acceptance forces `φ` at every
    context, for the record it names. -/
def SnapshotSound {Comm : Type} {Γ : Commitment (prefixGrowth Entry) Comm} {φ : Claim Entry Context}
    (S : Scheme Γ φ) : Prop :=
  ∀ w c, S.V (Γ.C w) c → ∀ ξ, φ w ξ

/-- Enduring soundness (temporal): acceptance forces `φ` at every extension and
    every context. -/
def EnduringSound {Comm : Type} {Γ : Commitment (prefixGrowth Entry) Comm} {φ : Claim Entry Context}
    (S : Scheme Γ φ) : Prop :=
  ∀ w c, S.V (Γ.C w) c → ∀ w' ξ, w ⊑ w' → φ w' ξ

/-- Any scheme's snapshot-soundness forces `φ` to be record-determined: completeness
    gives an accepting `c` at `(w, ξ)`; snapshot soundness forces `φ(w, ξ′)` for every
    `ξ′`. No witness context is needed: this reasons at the two contexts a use
    already supplies. -/
theorem snapshot_characterization_determined {Comm : Type} {Γ : Commitment (prefixGrowth Entry) Comm}
    {φ : Claim Entry Context} (S : Scheme Γ φ) (hsound : SnapshotSound S) : Determined φ := by
  intro w ξ ξ'
  constructor
  · intro h
    obtain ⟨c, hc⟩ := S.completeness w ξ h
    exact hsound w c hc ξ'
  · intro h
    obtain ⟨c, hc⟩ := S.completeness w ξ' h
    exact hsound w c hc ξ

/-- Enduring soundness implies snapshot soundness via `w′ := w`. -/
theorem enduringSound_snapshotSound {Comm : Type} {Γ : Commitment (prefixGrowth Entry) Comm} {φ : Claim Entry Context}
    {S : Scheme Γ φ} (h : EnduringSound S) : SnapshotSound S :=
  fun w c hacc ξ => h w c hacc w ξ (ext_refl w)

/-- The witness/checker construction: `c := (w, t)`, `t` a checker witness for
    `φ` at `w`; `V` checks `C(w) = h ∧ Chk(w, t)`. Includes non-monotone
    determined claims (e.g. sparse-Merkle non-membership). Completeness exhibits
    `c` directly from the checker witness — no prover function is bundled. -/
def snapshotScheme {Comm : Type} (Γ : Commitment (prefixGrowth Entry) Comm)
    (φ : Claim Entry Context) (Witness : Type) (Chk : Record Entry → Witness → Prop)
    (hChk : ∀ w ξ, φ w ξ ↔ ∃ t, Chk w t) : Scheme Γ φ where
  Proof := Record Entry × Witness
  V := snapshotVerifier Γ.C Chk
  completeness := fun w ξ hφ =>
    let ⟨t, ht⟩ := (hChk w ξ).mp hφ
    ⟨(w, t), rfl, ht⟩

/-- The verified enduring-scheme construction. Completeness exhibits `c` directly from
    the checker witness and the reflexive `VC`-completeness proof — no prover function
    is bundled. -/
def enduringScheme {Comm : Type} (Γ : Commitment (prefixGrowth Entry) Comm)
    (φ : Claim Entry Context) (Witness : Type) (Chk : Record Entry → Witness → Prop)
    (hChk : ∀ w ξ, φ w ξ ↔ ∃ t, Chk w t) : Scheme Γ φ where
  Proof := Record Entry × Witness × Γ.VCProof
  V := enduringVerifier Γ Chk
  completeness := fun w ξ hφ =>
    let ⟨t, ht⟩ := (hChk w ξ).mp hφ
    let ⟨π, hπ⟩ := Γ.complete w w (ext_refl w)
    ⟨(w, t, π), ht, hπ⟩

/-- The enduring scheme is enduring-sound for a monotone claim:
    `enduringVerifier_sound` at prefix growth. -/
theorem enduringScheme_enduringSound {Comm : Type}
    (Γ : Commitment (prefixGrowth Entry) Comm) (φ : Claim Entry Context)
    (hm : Monotone (prefixGrowth Entry) φ) (Witness : Type)
    (Chk : Record Entry → Witness → Prop) (hChk : ∀ w ξ, φ w ξ ↔ ∃ t, Chk w t) :
    EnduringSound (enduringScheme Γ φ Witness Chk hChk) :=
  enduringVerifier_sound Γ hChk hm

/-- A commitment admissible in `S`: its commitment function is an admissible map
    and its extension check `VC` a verifier predicate. -/
structure CommitmentAt (S : Stratum.{u}) {Comm : Type} (eR : S.Enc (Record Entry))
    (eC : S.Enc Comm) (Γ : Commitment (prefixGrowth Entry) Comm) where
  /-- The encoding of `VC`'s proofs. -/
  eπ : S.Enc Γ.VCProof
  C_fn : S.Fn eR eC Γ.C
  VC_dec : S.Dec (S.prod eC (S.prod eC eπ)) (fun p => Γ.VC p.1 p.2.1 p.2.2)

/-- `φ` admits a snapshot-sound scheme whose verifier lies in `S`. -/
def SnapshotAt (S : Stratum.{u}) {Comm : Type} (eC : S.Enc Comm) (Γ : Commitment (prefixGrowth Entry) Comm)
    (φ : Claim Entry Context) : Prop :=
  ∃ (Sc : Scheme Γ φ) (eP : S.Enc Sc.Proof), SnapshotSound Sc ∧
    S.Dec (S.prod eC eP) (fun p => Sc.V p.1 p.2)

/-- `φ` admits an enduring-sound scheme whose verifier lies in `S`. -/
def EnduringAt (S : Stratum.{u}) {Comm : Type} (eC : S.Enc Comm) (Γ : Commitment (prefixGrowth Entry) Comm)
    (φ : Claim Entry Context) : Prop :=
  ∃ (Sc : Scheme Γ φ) (eP : S.Enc Sc.Proof), EnduringSound Sc ∧
    S.Dec (S.prod eC eP) (fun p => Sc.V p.1 p.2)

section Bridges

variable {S : Stratum.{u}} {Comm : Type} {eC : S.Enc Comm} {Γ : Commitment (prefixGrowth Entry) Comm}
  {φ : Claim Entry Context}

/-- An enduring scheme in `S` is a verifier in `S` sound along `⊑`. -/
theorem enduringAt_iff_verifiable :
    EnduringAt S eC Γ φ ↔ Verifiable S eC Γ.C Ext φ :=
  ⟨fun ⟨Sc, eP, hs, hV⟩ => ⟨Sc.Proof, eP, Sc.V, hV, Sc.completeness, hs⟩,
    fun ⟨_, eP, V, hV, hc, hs⟩ => ⟨⟨_, V, hc⟩, eP, hs, hV⟩⟩

/-- A snapshot scheme in `S` is a verifier in `S` sound along equality. -/
theorem snapshotAt_iff_verifiable :
    SnapshotAt S eC Γ φ ↔ Verifiable S eC Γ.C Eq φ :=
  ⟨fun ⟨Sc, eP, hs, hV⟩ => ⟨Sc.Proof, eP, Sc.V, hV, Sc.completeness,
      fun w c hc _ ξ hw => hw ▸ hs w c hc ξ⟩,
    fun ⟨_, eP, V, hV, hc, hs⟩ => ⟨⟨_, V, hc⟩, eP, fun w c hc ξ => hs w c hc w ξ rfl, hV⟩⟩

end Bridges

/-- **Determination and monotonicity are necessary at every stratum.** No closure
    and no commitment hypothesis: completeness at one context and enduring
    soundness at the same record give determination, and at an extension,
    monotonicity. Neither reads the verifier's class. -/
theorem determined_monotone_of_enduringAt {S : Stratum.{u}} {Comm : Type} {eC : S.Enc Comm}
    {Γ : Commitment (prefixGrowth Entry) Comm} {φ : Claim Entry Context} (h : EnduringAt S eC Γ φ) :
    Determined φ ∧ Monotone (prefixGrowth Entry) φ :=
  have h := enduringAt_iff_verifiable.mp h
  ⟨h.determined ext_refl, h.monotone (G := prefixGrowth Entry)⟩

/-- **The trichotomy at any closed stratum.** `trichotomy` at prefix
    growth. -/
theorem trichotomy_at {S : Stratum.{u}} (hS : S.Closed) {Comm : Type}
    {eR : S.Enc (Record Entry)} {eC : S.Enc Comm} {Γ : Commitment (prefixGrowth Entry) Comm}
    (hΓ : CommitmentAt S eR eC Γ) (φ : Claim Entry Context) :
    EnduringAt S eC Γ φ ↔
      Certifiable S eR φ ∧ Monotone (prefixGrowth Entry) φ :=
  enduringAt_iff_verifiable.trans (trichotomy hS Γ hΓ.eπ hΓ.C_fn hΓ.VC_dec φ)

/-- **The snapshot leg at any closed stratum.** `snapshot`, whose
    verifier compares commitments by raw equality, so equality on `Comm` must be
    a verifier predicate (`hEq`) where the enduring leg asks for `VC`. -/
theorem snapshot_at {S : Stratum.{u}} (hS : S.Closed) {Comm : Type}
    {eR : S.Enc (Record Entry)} {eC : S.Enc Comm} {Γ : Commitment (prefixGrowth Entry) Comm}
    (hC : S.Fn eR eC Γ.C) (hEq : S.Dec (S.prod eC eC) (fun p => p.1 = p.2))
    (φ : Claim Entry Context) :
    SnapshotAt S eC Γ φ ↔ Certifiable S eR φ :=
  snapshotAt_iff_verifiable.trans (snapshot hS Γ.C (prefix_commitment_binds Γ) hC hEq φ)

/-! ## The oracle stratum -/

/-- Every commitment is admissible at the oracle stratum. -/
def oracleCommitment {Comm : Type} (Γ : Commitment (prefixGrowth Entry) Comm) : CommitmentAt oracle () () Γ :=
  ⟨(), trivial, trivial⟩

theorem enduringAt_oracle_iff {Comm : Type} (Γ : Commitment (prefixGrowth Entry) Comm) (φ : Claim Entry Context) :
    EnduringAt oracle () Γ φ ↔ ∃ S : Scheme Γ φ, EnduringSound S :=
  ⟨fun ⟨Sc, _, h, _⟩ => ⟨Sc, h⟩, fun ⟨Sc, h⟩ => ⟨Sc, (), h, trivial⟩⟩

theorem snapshotAt_oracle_iff {Comm : Type} (Γ : Commitment (prefixGrowth Entry) Comm) (φ : Claim Entry Context) :
    SnapshotAt oracle () Γ φ ↔ ∃ S : Scheme Γ φ, SnapshotSound S :=
  ⟨fun ⟨Sc, _, h, _⟩ => ⟨Sc, h⟩, fun ⟨Sc, h⟩ => ⟨Sc, (), h, trivial⟩⟩

end Factoring
