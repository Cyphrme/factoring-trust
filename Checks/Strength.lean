import Core
import Effective

/-!
# Checks.Strength — the collapsed forms prove the forms they replace

The list model restates the model's three conditions and its commitment in
its own terms, and states the characterization's forms over them. Collapsing
those restatements onto the model's own definitions changes the statements
of the cited forms. This module checks, before the collapse, that nothing is
lost: each new form is proved from the current development, and each current
form is recovered from its new one under the current form's own hypotheses.

The new forms are stated in this namespace under the names they take in the
library. Once the collapse lands, the current forms are gone and this module
goes with them.
-/

namespace Checks.Strength

open EonEalm TrichotomyComp

universe u

variable {Entry Context : Type}

/-! ## The conditions and the commitment are the model's -/

example (φ : Claim Entry Context) : EonEalm.Determined φ ↔ Factoring.Determined φ := Iff.rfl

example (φ : Claim Entry Context) :
    EonEalm.Monotone φ ↔ Factoring.Monotone (prefixGrowth Entry) φ := Iff.rfl

/-- The list model's commitment soundness, stated at commitment values, from
    the model's. -/
example {Comm : Type} (Γ : Factoring.Commitment (prefixGrowth Entry) Comm) :
    ∀ w₀ w h₀ h π, Γ.VC h₀ h π → h₀ = Γ.C w₀ → h = Γ.C w → w₀ ⊑ w := by
  rintro w₀ w _ _ π hvc rfl rfl
  exact Γ.sound w₀ w π hvc

/-- Binding, from the model's commitment at prefix growth. -/
example {Comm : Type} (Γ : Commitment Entry Comm) : ∀ w w', Γ.C w = Γ.C w' → w = w' :=
  prefix_commitment_binds Γ.extension

/-! ## Certifiability is the model's, on the claim itself -/

/-- A checker for a record predicate is certifiability of the context-free
    claim, at the oracle. -/
example (ψ : Record Entry → Prop) :
    HasChecker ψ ↔ Factoring.Certifiable oracle () (fun w (_ : Unit) => ψ w) :=
  ⟨fun ⟨W, Chk, h⟩ => ⟨W, (), Chk, trivial, fun w _ => h w⟩,
    fun ⟨W, _, Chk, _, h⟩ => ⟨W, Chk, fun w => h w ()⟩⟩

/-- The same at the computable stratum. -/
example [Primcodable Entry] (ψ : Record Entry → Prop) :
    ComputableMembership ψ ↔
      Factoring.Certifiable computable inferInstance (fun w (_ : Unit) => ψ w) :=
  ⟨fun ⟨W, eW, Chk, hChk, h⟩ => ⟨W, eW, Chk, hChk, fun w _ => h w⟩,
    fun ⟨W, eW, Chk, hChk, h⟩ => ⟨W, eW, Chk, hChk, fun w => h w ()⟩⟩

/-- Every checker fact about a determined claim's projection is certifiability
    of the claim: the statements about `stuckClaim`, `unsettledClaim`, the
    presence and absence claims, and the lift are this bridge at each claim. -/
example [Primcodable Entry] [Nonempty Context] (φ : Claim Entry Context)
    (hd : EonEalm.Determined φ) :
    ComputableMembership (determinedProj φ hd) ↔
      Factoring.Certifiable computable inferInstance φ :=
  ⟨fun h => certifiable_iff_proj.mpr ⟨hd, h⟩,
    fun h => let ⟨hd', h'⟩ := (certifiable_iff_proj (S := computable)).mp h; by
      cases proof_irrel hd hd'; exact h'⟩

/-- `hasChecker_trivial`, from certifiability at the oracle. -/
example (ψ : Record Entry → Prop) : HasChecker ψ :=
  let ⟨W, _, Chk, _, h⟩ :=
    (Factoring.oracle_certifiable_iff (fun w (_ : Unit) => ψ w)).mpr fun _ _ _ => Iff.rfl
  ⟨W, Chk, fun w => h w ()⟩

/-! ## The characterization's forms -/

/-- `trichotomy_at`, from `Factoring.trichotomy` at prefix growth. -/
example [Nonempty Context] {S : Stratum.{u}} (hS : S.Closed) {Comm : Type}
    {eR : S.Enc (Record Entry)} {eC : S.Enc Comm} {Γ : Commitment Entry Comm}
    (hΓ : CommitmentAt S eR eC Γ) (φ : Claim Entry Context) :
    EnduringAt S eC Γ φ ↔
      ∃ hd : EonEalm.Determined φ, EonEalm.Certifiable S eR (determinedProj φ hd) ∧
        EonEalm.Monotone φ :=
  enduringAt_iff_verifiable.trans
    ((Factoring.trichotomy hS Γ.extension hΓ.eπ hΓ.C_fn hΓ.VC_dec φ).trans
      ⟨fun ⟨hc, hm⟩ => let ⟨hd, h⟩ := certifiable_iff_proj.mp hc; ⟨hd, h, hm⟩,
        fun ⟨hd, h, hm⟩ => ⟨certifiable_iff_proj.mpr ⟨hd, h⟩, hm⟩⟩)

/-- `snapshot_at`, from `Factoring.snapshot` at the binding prefix growth
    forces. -/
example [Nonempty Context] {S : Stratum.{u}} (hS : S.Closed) {Comm : Type}
    {eR : S.Enc (Record Entry)} {eC : S.Enc Comm} {Γ : Commitment Entry Comm}
    (hC : S.Fn eR eC Γ.C) (hEq : S.Dec (S.prod eC eC) (fun p => p.1 = p.2))
    (φ : Claim Entry Context) :
    SnapshotAt S eC Γ φ ↔
      ∃ hd : EonEalm.Determined φ, EonEalm.Certifiable S eR (determinedProj φ hd) :=
  snapshotAt_iff_verifiable.trans
    ((Factoring.snapshot hS Γ.C (prefix_commitment_binds Γ.extension) hC hEq φ).trans
      certifiable_iff_proj)

/-- `trichotomy_ALL_iff`, from `characterization_oracle`. -/
example [Nonempty Context] {Comm : Type} (Γ : Commitment Entry Comm) (φ : Claim Entry Context) :
    (∃ S : Scheme Γ φ, EnduringSound S) ↔
      ∃ hd : EonEalm.Determined φ, HasChecker (determinedProj φ hd) ∧ EonEalm.Monotone φ :=
  (characterization_oracle Γ φ).trans
    ⟨fun ⟨hd, hm⟩ => ⟨hd, hasChecker_trivial _, hm⟩, fun ⟨hd, _, hm⟩ => ⟨hd, hm⟩⟩

/-- `snapshot_characterization`, from `snapshot_oracle`. -/
example [Nonempty Context] {Comm : Type} (Γ : Commitment Entry Comm) (φ : Claim Entry Context) :
    (∃ S : Scheme Γ φ, SnapshotSound S) ↔
      ∃ hd : EonEalm.Determined φ, HasChecker (determinedProj φ hd) :=
  (snapshot_oracle Γ φ).trans ⟨fun hd => ⟨hd, hasChecker_trivial _⟩, fun ⟨hd, _⟩ => hd⟩

/-- `snapshot_iff_determined_ALL`, which is `snapshot_oracle`. -/
example [Nonempty Context] {Comm : Type} (Γ : Commitment Entry Comm) (φ : Claim Entry Context) :
    (∃ S : Scheme Γ φ, SnapshotSound S) ↔ EonEalm.Determined φ :=
  snapshot_oracle Γ φ

/-- `endurance_iff_monotone`, with the vacuous checker hypothesis dropped. -/
theorem endurance_iff_monotone {Comm : Type} (Γ : Commitment Entry Comm)
    (φ : Claim Entry Context) (hd : Factoring.Determined φ) :
    (∃ S : Scheme Γ φ, EnduringSound S) ↔ Factoring.Monotone (prefixGrowth Entry) φ :=
  (characterization_oracle Γ φ).trans ⟨And.right, fun hm => ⟨hd, hm⟩⟩

example [Nonempty Context] {Comm : Type} (Γ : Commitment Entry Comm) (φ : Claim Entry Context)
    (hd : EonEalm.Determined φ) (_hnp : HasChecker (determinedProj φ hd)) :
    (∃ S : Scheme Γ φ, EnduringSound S) ↔ EonEalm.Monotone φ :=
  endurance_iff_monotone Γ φ hd

/-- `endurance_construction`, with the vacuous checker hypothesis dropped. -/
theorem endurance_construction {Comm : Type} (Γ : Commitment Entry Comm)
    (φ : Claim Entry Context) (hd : Factoring.Determined φ)
    (hm : Factoring.Monotone (prefixGrowth Entry) φ) : ∃ S : Scheme Γ φ, EnduringSound S :=
  (characterization_oracle Γ φ).mpr ⟨hd, hm⟩

example [Nonempty Context] {Comm : Type} (Γ : Commitment Entry Comm) (φ : Claim Entry Context)
    (hd : EonEalm.Determined φ) (hm : EonEalm.Monotone φ)
    (_hnp : HasChecker (determinedProj φ hd)) : ∃ S : Scheme Γ φ, EnduringSound S :=
  endurance_construction Γ φ hd hm

/-- The EON corner, with the vacuous checker hypothesis and determination both
    dropped: an enduring scheme forces monotonicity outright. -/
theorem eon_trilemma_impossibility {Comm : Type} (Γ : Commitment Entry Comm)
    (φ : Claim Entry Context) (hnm : ¬ Factoring.Monotone (prefixGrowth Entry) φ) :
    ¬ ∃ S : Scheme Γ φ, EnduringSound S :=
  fun h => hnm ((characterization_oracle Γ φ).mp h).2

example [Nonempty Context] {Comm : Type} (Γ : Commitment Entry Comm) (φ : Claim Entry Context)
    (hd : EonEalm.Determined φ) (_hnp : HasChecker (determinedProj φ hd))
    (hnm : ¬ EonEalm.Monotone φ) : ¬ ∃ S : Scheme Γ φ, EnduringSound S :=
  eon_trilemma_impossibility Γ φ hnm

/-- The restriction cure, with the vacuous checker hypothesis dropped. -/
theorem asOf_enduring {Comm : Type} (Γ : Commitment Entry Comm) (φ : Claim Entry Context)
    (hd : Factoring.Determined φ) (w_t : Record Entry) :
    ∃ S : Scheme Γ (asOf w_t φ), EnduringSound S :=
  (endurance_iff_monotone Γ (asOf w_t φ) (asOf_determined hd w_t)).mpr (asOf_monotone w_t φ)

example [Nonempty Context] {Comm : Type} (Γ : Commitment Entry Comm) (φ : Claim Entry Context)
    (hd : EonEalm.Determined φ) (_hnp : HasChecker (determinedProj φ hd)) (w_t : Record Entry) :
    ∃ S : Scheme Γ (asOf w_t φ), EnduringSound S :=
  asOf_enduring Γ φ hd w_t

/-- `endurance_forces_monotone`, from `endurance_iff_monotone`. -/
example [Nonempty Context] {Comm : Type} {Γ : Commitment Entry Comm} {φ : Claim Entry Context}
    (hd : EonEalm.Determined φ) (_hnp : HasChecker (determinedProj φ hd)) {S : Scheme Γ φ}
    (hsound : EnduringSound S) : EonEalm.Monotone φ :=
  (endurance_iff_monotone Γ φ hd).mp ⟨S, hsound⟩

/-- `endurance_iff_monotone_over`, from `Factoring.trichotomy` at the oracle
    over the growth it names. -/
example [Nonempty Context] (grow : Record Entry → Record Entry → Prop)
    (hrefl : ∀ w, grow w w) {Comm : Type} (C : Record Entry → Comm) (VCProof : Type)
    (VC : Comm → Comm → VCProof → Prop)
    (vc_sound : ∀ w₀ w h₀ h π, VC h₀ h π → h₀ = C w₀ → h = C w → grow w₀ w)
    (vc_complete : ∀ w₀ w, grow w₀ w → ∃ π, VC (C w₀) (C w) π)
    (φ : Claim Entry Context) (hd : EonEalm.Determined φ)
    (_hnp : HasChecker (determinedProj φ hd)) :
    (∃ (Proof : Type) (V : Comm → Proof → Prop),
        (∀ w ξ, φ w ξ → ∃ c, V (C w) c) ∧
        (∀ w c, V (C w) c → ∀ w' ξ, grow w w' → φ w' ξ))
      ↔ (∀ w w' ξ, φ w ξ → grow w w' → φ w' ξ) :=
  let G : Factoring.Growth (Record Entry) := ⟨grow, hrefl⟩
  let Γ : Factoring.Commitment G Comm :=
    ⟨C, VCProof, VC, fun w₀ w π h => vc_sound w₀ w _ _ π h rfl rfl, vc_complete⟩
  have h := (Factoring.trichotomy (eR := ()) (eC := ()) oracle_closed Γ () trivial trivial φ).trans
    (and_congr_left' (Factoring.oracle_certifiable_iff φ))
  ⟨fun ⟨P, V, hc, hs⟩ => (h.mp ⟨P, (), V, trivial, hc, hs⟩).2,
    fun hm => let ⟨P, _, V, _, hc, hs⟩ := h.mpr ⟨hd, hm⟩; ⟨P, V, hc, hs⟩⟩

/-- `endurance_iff_monotone_incl`, from `Factoring.trichotomy` at the oracle
    over inclusion growth. -/
example [Nonempty Context] {Comm : Type} (C : Record Entry → Comm) (VCProof : Type)
    (VC : Comm → Comm → VCProof → Prop)
    (vc_sound : ∀ w₀ w h₀ h π, VC h₀ h π → h₀ = C w₀ → h = C w → Incl w₀ w)
    (vc_complete : ∀ w₀ w, Incl w₀ w → ∃ π, VC (C w₀) (C w) π)
    (φ : Claim Entry Context) (hd : EonEalm.Determined φ)
    (_hnp : HasChecker (determinedProj φ hd)) :
    (∃ (Proof : Type) (V : Comm → Proof → Prop),
        (∀ w ξ, φ w ξ → ∃ c, V (C w) c) ∧
        (∀ w c, V (C w) c → ∀ w' ξ, Incl w w' → φ w' ξ))
      ↔ (∀ w w' ξ, φ w ξ → Incl w w' → φ w' ξ) :=
  let Γ : Factoring.Commitment (inclGrowth Entry) Comm :=
    ⟨C, VCProof, VC, fun w₀ w π h => vc_sound w₀ w _ _ π h rfl rfl, vc_complete⟩
  have h := (Factoring.trichotomy (eR := ()) (eC := ()) oracle_closed Γ () trivial trivial φ).trans
    (and_congr_left' (Factoring.oracle_certifiable_iff φ))
  ⟨fun ⟨P, V, hc, hs⟩ => (h.mp ⟨P, (), V, trivial, hc, hs⟩).2,
    fun hm => let ⟨P, _, V, _, hc, hs⟩ := h.mpr ⟨hd, hm⟩; ⟨P, V, hc, hs⟩⟩

/-- `snapshot_characterization_orderfree`, from `Factoring.snapshot` at the
    oracle. -/
example [Nonempty Context] {Comm : Type} (C : Record Entry → Comm)
    (hbind : ∀ w w', C w = C w' → w = w') (φ : Claim Entry Context) :
    (∃ (Proof : Type) (V : Comm → Proof → Prop),
        (∀ w ξ, φ w ξ → ∃ c, V (C w) c) ∧
        (∀ w c, V (C w) c → ∀ ξ, φ w ξ))
      ↔ ∃ hd : EonEalm.Determined φ, HasChecker (determinedProj φ hd) :=
  have h := (Factoring.snapshot (eR := ()) (eC := ()) oracle_closed C hbind trivial trivial φ).trans
    (Factoring.oracle_certifiable_iff φ)
  ⟨fun ⟨P, V, hc, hs⟩ =>
      let hd := h.mp ⟨P, (), V, trivial, hc, fun w c hv _ ξ hw => hw ▸ hs w c hv ξ⟩
      ⟨hd, hasChecker_trivial _⟩,
    fun ⟨hd, _⟩ => let ⟨P, _, V, _, hc, hs⟩ := h.mpr hd
      ⟨P, V, hc, fun w c hv ξ => hs w c hv w ξ rfl⟩⟩

/-! ## The computable stratum -/

/-- `comp_COMP_iff`, from `trichotomy_over` at prefix growth. -/
example [Primcodable Entry] [Nonempty Context] {Comm : Type} [Primcodable Comm]
    (Γ : Commitment Entry Comm) [iπ : Primcodable Γ.VCProof] (φ : Claim Entry Context)
    (hCComp : Computable Γ.C)
    (hVCComp : ComputablePred (fun p : Comm × Comm × Γ.VCProof => Γ.VC p.1 p.2.1 p.2.2)) :
    (∃ (S : Scheme Γ φ) (_ : Primcodable S.Proof), EnduringSound S ∧
        ComputablePred (fun p : Comm × S.Proof => S.V p.1 p.2)) ↔
      ∃ hd : EonEalm.Determined φ, ComputableMembership (determinedProj φ hd) ∧
        EonEalm.Monotone φ :=
  (enduringAt_iff_verifiable (S := computable) (eC := inferInstance)).trans
    ((@trichotomy_over _ Context Comm _ _ _ Γ.extension iπ hCComp hVCComp φ).trans
      ⟨fun ⟨hc, hm⟩ => let ⟨hd, h⟩ := certifiable_iff_proj.mp hc; ⟨hd, h, hm⟩,
        fun ⟨hd, h, hm⟩ => ⟨certifiable_iff_proj.mpr ⟨hd, h⟩, hm⟩⟩)

/-- `trichotomy_snap_COMP_iff`, from `Factoring.snapshot` at the computable
    stratum, whose equality on commitments is primitive recursive. -/
example [Primcodable Entry] [Nonempty Context] {Comm : Type} [Primcodable Comm]
    (Γ : Commitment Entry Comm) (φ : Claim Entry Context) (hCComp : Computable Γ.C) :
    (∃ (S : Scheme Γ φ) (_ : Primcodable S.Proof), SnapshotSound S ∧
        ComputablePred (fun p : Comm × S.Proof => S.V p.1 p.2)) ↔
      ∃ hd : EonEalm.Determined φ, ComputableMembership (determinedProj φ hd) :=
  (snapshotAt_iff_verifiable (S := computable) (eC := inferInstance)).trans
    ((Factoring.snapshot computable_closed Γ.C (prefix_commitment_binds Γ.extension) hCComp
      (PrimrecPred.computablePred (Primrec.eq : PrimrecRel (@Eq Comm))) φ).trans
        certifiable_iff_proj)

/-- The certifiability corner, on the claim itself: a claim not computably
    certifiable has no snapshot scheme with a computable verifier. Neither
    determination nor a witness context is assumed. -/
theorem certifiability_trilemma_impossibility [Primcodable Entry] {Comm : Type}
    [Primcodable Comm] (Γ : Commitment Entry Comm) (φ : Claim Entry Context)
    (hCComp : Computable Γ.C) (hnc : ¬ Factoring.Certifiable computable inferInstance φ) :
    ¬ ∃ (S : Scheme Γ φ) (_ : Primcodable S.Proof), SnapshotSound S ∧
        ComputablePred (fun p : Comm × S.Proof => S.V p.1 p.2) := fun ⟨Sc, eP, hs, hV⟩ =>
  hnc (Factoring.Verifiable.certifiable (eC := inferInstance) computable_closed hCComp
    (fun _ => rfl) ⟨Sc.Proof, eP, Sc.V, hV, Sc.completeness, fun w c hc _ ξ hw => hw ▸ hs w c hc ξ⟩)

example [Primcodable Entry] [Nonempty Context] {Comm : Type} [Primcodable Comm]
    (Γ : Commitment Entry Comm) (φ : Claim Entry Context) (hCComp : Computable Γ.C)
    (hd : EonEalm.Determined φ) (hnc : ¬ ComputableMembership (determinedProj φ hd)) :
    ¬ ∃ (S : Scheme Γ φ) (_ : Primcodable S.Proof), SnapshotSound S ∧
        ComputablePred (fun p : Comm × S.Proof => S.V p.1 p.2) :=
  certifiability_trilemma_impossibility Γ φ hCComp fun hc =>
    let ⟨hd', h⟩ := (certifiable_iff_proj (S := computable) (eR := inferInstance)).mp hc
    hnc (by cases proof_irrel hd hd'; exact h)

/-! ## Erasure over the named class -/

/-- Erasure's current form, with the class written out, from its form over
    `ErasesNothing`. -/
example [Nonempty Context] (G : Factoring.Growth (Record Entry)) {Comm : Type}
    (Γ : Factoring.Commitment G Comm) :
    (∀ w w', G.grow w w' → Incl w w') ↔
      ∀ e, Factoring.Verifiable oracle () Γ.C G.grow (present Context e) :=
  presence_endures_iff_erases_nothing G Γ

example [Nonempty Context] {S : Stratum.{u}} (G : Factoring.Growth (Record Entry))
    {Comm : Type} {eC : S.Enc Comm} {C : Record Entry → Comm}
    (h : ∀ e, Factoring.Verifiable S eC C G.grow (present Context e)) :
    ∀ w w', G.grow w w' → Incl w w' :=
  erases_nothing_of_presence_verifiable G h

example [Primcodable Entry] [Nonempty Context] (G : Factoring.Growth (Record Entry))
    {Comm : Type} [Primcodable Comm] (Γ : Factoring.Commitment G Comm) [Primcodable Γ.VCProof]
    (hC : Computable Γ.C)
    (hVC : ComputablePred (fun p : Comm × Comm × Γ.VCProof => Γ.VC p.1 p.2.1 p.2.2)) :
    (∀ w w', G.grow w w' → Incl w w') ↔
      ∀ e, Factoring.Verifiable computable (inferInstance : Primcodable Comm) Γ.C G.grow
        (present Context e) :=
  presence_endures_iff_erases_nothing_COMP G Γ hC hVC

end Checks.Strength
