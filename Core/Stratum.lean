import Core.Schemes

/-!
# Stratum — the list model at any stratum

The list model's forms of the trichotomy and the snapshot leg at a stratum,
each an instance of `Core.Factoring`'s one theorem. The list model grows by
prefix (`prefixGrowth`), its commitments are `Factoring.Commitment`s at that
growth, and its claims read a context, so it states
certifiability fibred on determination: a checker for the determined
projection, `Certifiable S eR (determinedProj φ hd)`. `certifiable_iff_proj`
shows that is `Factoring.Certifiable`, record-only certifiability of the claim
itself.

## The pieces

* `enduringAt_iff_verifiable` and `snapshotAt_iff_verifiable` read the list
  model's scheme predicates as `Factoring.Verifiable`, along `⊑` and along
  equality.
* `determined_monotone_of_enduringAt`: determination and monotonicity are
  necessary at every stratum, with no closure and no commitment hypothesis.
* `trichotomy_at` and `snapshot_at` are `Factoring.trichotomy` and
  `Factoring.snapshot` read through the two bridges.
* The oracle stratum (`oracle`, every predicate a verifier and every map
  admissible) is one instance, and `trichotomy_ALL_iff` is `trichotomy_at`
  there. The computable stratum (`Effective.Trichotomy`) is a second.
-/

namespace EonEalm

universe u

variable {Entry Context : Type}

/-- Certifiable in `S`: a checker whose ∃-closure is `ψ`, over an encoded witness
    type, lying in `S`'s verifier class. `HasChecker` is the oracle case and
    `ComputableMembership` the computable one. -/
def Certifiable (S : Stratum.{u}) (eR : S.Enc (Record Entry)) (ψ : Record Entry → Prop) :
    Prop :=
  ∃ (W : Type) (eW : S.Enc W) (Chk : Record Entry → W → Prop),
    S.Dec (S.prod eR eW) (fun p => Chk p.1 p.2) ∧ ∀ w, ψ w ↔ ∃ t, Chk w t

/-- A commitment admissible in `S`: its commitment function is an admissible map
    and its extension check `VC` a verifier predicate. -/
structure CommitmentAt (S : Stratum.{u}) {Comm : Type} (eR : S.Enc (Record Entry))
    (eC : S.Enc Comm) (Γ : Factoring.Commitment (prefixGrowth Entry) Comm) where
  /-- The encoding of `VC`'s proofs. -/
  eπ : S.Enc Γ.VCProof
  C_fn : S.Fn eR eC Γ.C
  VC_dec : S.Dec (S.prod eC (S.prod eC eπ)) (fun p => Γ.VC p.1 p.2.1 p.2.2)

/-- `φ` admits a snapshot-sound scheme whose verifier lies in `S`. -/
def SnapshotAt (S : Stratum.{u}) {Comm : Type} (eC : S.Enc Comm) (Γ : Factoring.Commitment (prefixGrowth Entry) Comm)
    (φ : Claim Entry Context) : Prop :=
  ∃ (Sc : Scheme Γ φ) (eP : S.Enc Sc.Proof), SnapshotSound Sc ∧
    S.Dec (S.prod eC eP) (fun p => Sc.V p.1 p.2)

/-- `φ` admits an enduring-sound scheme whose verifier lies in `S`. -/
def EnduringAt (S : Stratum.{u}) {Comm : Type} (eC : S.Enc Comm) (Γ : Factoring.Commitment (prefixGrowth Entry) Comm)
    (φ : Claim Entry Context) : Prop :=
  ∃ (Sc : Scheme Γ φ) (eP : S.Enc Sc.Proof), EnduringSound Sc ∧
    S.Dec (S.prod eC eP) (fun p => Sc.V p.1 p.2)

section Bridges

variable {S : Stratum.{u}} {Comm : Type} {eC : S.Enc Comm} {Γ : Factoring.Commitment (prefixGrowth Entry) Comm}
  {φ : Claim Entry Context}

/-- An enduring scheme in `S` is a verifier in `S` sound along `⊑`. -/
theorem enduringAt_iff_verifiable :
    EnduringAt S eC Γ φ ↔ Factoring.Verifiable S eC Γ.C Ext φ :=
  ⟨fun ⟨Sc, eP, hs, hV⟩ => ⟨Sc.Proof, eP, Sc.V, hV, Sc.completeness, hs⟩,
    fun ⟨_, eP, V, hV, hc, hs⟩ => ⟨⟨_, V, hc⟩, eP, hs, hV⟩⟩

/-- A snapshot scheme in `S` is a verifier in `S` sound along equality. -/
theorem snapshotAt_iff_verifiable :
    SnapshotAt S eC Γ φ ↔ Factoring.Verifiable S eC Γ.C Eq φ :=
  ⟨fun ⟨Sc, eP, hs, hV⟩ => ⟨Sc.Proof, eP, Sc.V, hV, Sc.completeness,
      fun w c hc _ ξ hw => hw ▸ hs w c hc ξ⟩,
    fun ⟨_, eP, V, hV, hc, hs⟩ => ⟨⟨_, V, hc⟩, eP, fun w c hc ξ => hs w c hc w ξ rfl, hV⟩⟩

/-- **Record-only certifiability is certifiability of the determined
    projection.** A checker reading only the record decides the claim at every
    context exactly when the claim is determined and the checker decides its
    projection. -/
theorem certifiable_iff_proj [Nonempty Context] {eR : S.Enc (Record Entry)} :
    Factoring.Certifiable S eR φ ↔ ∃ hd : Factoring.Determined φ, Certifiable S eR (determinedProj φ hd) :=
  (Factoring.certifiable_iff φ).trans
    ⟨fun ⟨hd, W, eW, Chk, hChk, h⟩ => ⟨hd, W, eW, Chk, hChk, fun w => h w ()⟩,
      fun ⟨hd, W, eW, Chk, hChk, h⟩ => ⟨hd, W, eW, Chk, hChk, fun w _ => h w⟩⟩

end Bridges

/-- **Determination and monotonicity are necessary at every stratum.** No closure
    and no commitment hypothesis: completeness at one context and enduring
    soundness at the same record give determination, and at an extension,
    monotonicity. Neither reads the verifier's class. -/
theorem determined_monotone_of_enduringAt {S : Stratum.{u}} {Comm : Type} {eC : S.Enc Comm}
    {Γ : Factoring.Commitment (prefixGrowth Entry) Comm} {φ : Claim Entry Context} (h : EnduringAt S eC Γ φ) :
    Factoring.Determined φ ∧ Factoring.Monotone (prefixGrowth Entry) φ :=
  have h := enduringAt_iff_verifiable.mp h
  ⟨h.determined ext_refl, h.monotone (G := prefixGrowth Entry)⟩

variable [Nonempty Context]

/-- **The trichotomy at any closed stratum.** `Factoring.trichotomy` at prefix
    growth, with certifiability read at the determined projection
    (`certifiable_iff_proj`). -/
theorem trichotomy_at {S : Stratum.{u}} (hS : S.Closed) {Comm : Type}
    {eR : S.Enc (Record Entry)} {eC : S.Enc Comm} {Γ : Factoring.Commitment (prefixGrowth Entry) Comm}
    (hΓ : CommitmentAt S eR eC Γ) (φ : Claim Entry Context) :
    EnduringAt S eC Γ φ ↔
      ∃ hd : Factoring.Determined φ, Certifiable S eR (determinedProj φ hd) ∧ Factoring.Monotone (prefixGrowth Entry) φ :=
  enduringAt_iff_verifiable.trans
    ((Factoring.trichotomy hS Γ hΓ.eπ hΓ.C_fn hΓ.VC_dec φ).trans
      ⟨fun ⟨hc, hm⟩ => let ⟨hd, h⟩ := certifiable_iff_proj.mp hc; ⟨hd, h, hm⟩,
        fun ⟨hd, h, hm⟩ => ⟨certifiable_iff_proj.mpr ⟨hd, h⟩, hm⟩⟩)

/-- **The snapshot leg at any closed stratum.** `Factoring.snapshot`, whose
    verifier compares commitments by raw equality, so equality on `Comm` must be
    a verifier predicate (`hEq`) where the enduring leg asks for `VC`. -/
theorem snapshot_at {S : Stratum.{u}} (hS : S.Closed) {Comm : Type}
    {eR : S.Enc (Record Entry)} {eC : S.Enc Comm} {Γ : Factoring.Commitment (prefixGrowth Entry) Comm}
    (hC : S.Fn eR eC Γ.C) (hEq : S.Dec (S.prod eC eC) (fun p => p.1 = p.2))
    (φ : Claim Entry Context) :
    SnapshotAt S eC Γ φ ↔ ∃ hd : Factoring.Determined φ, Certifiable S eR (determinedProj φ hd) :=
  snapshotAt_iff_verifiable.trans
    ((Factoring.snapshot hS Γ.C (prefix_commitment_binds Γ) hC hEq φ).trans certifiable_iff_proj)

/-! ## The oracle stratum -/

/-- Every commitment is admissible at the oracle stratum. -/
def oracleCommitment {Comm : Type} (Γ : Factoring.Commitment (prefixGrowth Entry) Comm) : CommitmentAt oracle () () Γ :=
  ⟨(), trivial, trivial⟩

omit [Nonempty Context] in
theorem enduringAt_oracle_iff {Comm : Type} (Γ : Factoring.Commitment (prefixGrowth Entry) Comm) (φ : Claim Entry Context) :
    EnduringAt oracle () Γ φ ↔ ∃ S : Scheme Γ φ, EnduringSound S :=
  ⟨fun ⟨Sc, _, h, _⟩ => ⟨Sc, h⟩, fun ⟨Sc, h⟩ => ⟨Sc, (), h, trivial⟩⟩

omit [Nonempty Context] in
theorem snapshotAt_oracle_iff {Comm : Type} (Γ : Factoring.Commitment (prefixGrowth Entry) Comm) (φ : Claim Entry Context) :
    SnapshotAt oracle () Γ φ ↔ ∃ S : Scheme Γ φ, SnapshotSound S :=
  ⟨fun ⟨Sc, _, h, _⟩ => ⟨Sc, h⟩, fun ⟨Sc, h⟩ => ⟨Sc, (), h, trivial⟩⟩

omit [Nonempty Context] in
theorem certifiable_oracle_iff (ψ : Record Entry → Prop) :
    Certifiable oracle () ψ ↔ HasChecker ψ :=
  ⟨fun ⟨W, _, Chk, _, h⟩ => ⟨W, Chk, h⟩, fun ⟨W, Chk, h⟩ => ⟨W, (), Chk, trivial, h⟩⟩

/-- The unfibered oracle-stratum packaging of endurance: `φ` admits an enduring-sound
    scheme iff `φ` is `Determined`, oracle-certifiable at its determined projection,
    and `Monotone`, with no external `hd` hypothesis threaded in from outside the
    statement. It is `trichotomy_at` at the `oracle` stratum, read through the two
    adapters that drop the stratum's trivial encodings. -/
theorem trichotomy_ALL_iff {Comm : Type} (Γ : Factoring.Commitment (prefixGrowth Entry) Comm) (φ : Claim Entry Context) :
    (∃ S : Scheme Γ φ, EnduringSound S) ↔
      ∃ hd : Factoring.Determined φ, HasChecker (determinedProj φ hd) ∧ Factoring.Monotone (prefixGrowth Entry) φ := by
  rw [← enduringAt_oracle_iff, trichotomy_at oracle_closed (oracleCommitment Γ)]
  simp only [certifiable_oracle_iff]

omit [Nonempty Context] in
/-- **The characterization at the oracle.** A claim has an enduring scheme iff
    it is determined and monotone over prefix growth: `Factoring.trichotomy` at
    the oracle stratum, where certifiability is determination
    (`Factoring.oracle_certifiable_iff`). -/
theorem characterization_oracle {Comm : Type} (Γ : Factoring.Commitment (prefixGrowth Entry) Comm)
    (φ : Claim Entry Context) :
    (∃ S : Scheme Γ φ, EnduringSound S) ↔
      Factoring.Determined φ ∧ Factoring.Monotone (prefixGrowth Entry) φ :=
  (enduringAt_oracle_iff Γ φ).symm.trans (enduringAt_iff_verifiable.trans
    ((Factoring.trichotomy (eR := ()) oracle_closed Γ () trivial trivial φ).trans
      (and_congr_left' (Factoring.oracle_certifiable_iff φ))))

omit [Nonempty Context] in
/-- **The snapshot leg at the oracle.** A claim has a snapshot scheme iff it is
    determined: `Factoring.snapshot` at the oracle stratum, over the injectivity
    that prefix growth forces on every commitment (`prefix_commitment_binds`). -/
theorem snapshot_oracle {Comm : Type} (Γ : Factoring.Commitment (prefixGrowth Entry) Comm) (φ : Claim Entry Context) :
    (∃ S : Scheme Γ φ, SnapshotSound S) ↔ Factoring.Determined φ :=
  (snapshotAt_oracle_iff Γ φ).symm.trans (snapshotAt_iff_verifiable.trans
    ((Factoring.snapshot (eR := ()) oracle_closed Γ.C (prefix_commitment_binds Γ)
      trivial trivial φ).trans (Factoring.oracle_certifiable_iff φ)))

end EonEalm
