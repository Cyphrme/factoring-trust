import Core.Maps.Reindex
import Core.Maps.Formers
import Core.Given.Erasure

/-!
# Core.Maps.Image — a claim settled in one record, read in another

**Rank: maps (2).** It reads the foundation (the anchor construction
`enduringScheme`, `Core.Foundation.Characterization`), the given (Erasure's
`positive_presence_monotone`, `Core.Given.Erasure`) and the maps
(`Core.Maps.Reindex`'s image, `Core.Maps.Formers`). It contributes carrying,
the second of the transport laws beside Conservation: a claim settled over
one record is read over another through the first's verifier alone, and the
verifier that reads the lift is forced to be complete and image-sound
(`forced_of_readsLift`); the criterion for the anchor construction to be
image-sound is the commitment's extension proof being so
(`enduringScheme_imageSound_iff`). Those two are the law, Image. The lift's
monotonicity and the chains are theorems of this rank, and the computable
stratum reads them in `Effective.Lifting`.

A claim `ψ` settled over one record of entries (A) is read in a second record
of entries (B) through A's verifier alone: B never interprets A's claim
language, only a recorded commitment and A's verdict on it.

## The lift is an existential image

`wB` carries an A record `wA` when some entry of `wB` is `embed`'s image of the
commitment `CA` assigns to `wA` (`Carries`). The lift is defined once, as the
existential image of a claim along the carrying relation (`liftC`, through
`Factoring.image`), which is the image along the commitment `CA` followed by
the image along "the record carries this entry". A claim that reads no
context lifts as `liftC` read in none (`lift`, and `liftedClaim` in any
context): the lift of ψ holds of `wB` exactly when some A record it carries
satisfies ψ (`lift_iff_exists_carries`). Carrying is a presence claim, so the relation is
up-closed in its target over every growth of B that erases nothing, and the
lift is monotone there for every ψ (`lift_monotone`, through
`positive_presence_monotone`). It is determined for free (`lift_determined`).
As an existential image it distributes over `∧` one way only (`lift_and_imp`,
`lift_and_not_of_and`), and its negation is not monotone (at the log,
`Core.Maps.AtTheLog`).

## Reading the lift

`ReadsLift` says a verifier predicate `V` over A's commitments, with no
completeness and no soundness bundled, reads the lift: the lift holds of `wB`
exactly when `wB` carries a commitment `V` accepts. Image-soundness is stated
once (`ImageSound`): every certificate `V` accepts, at any committed value,
names a record with that commitment satisfying the claim; a scheme is
image-sound when its verifier is (`Scheme.ImageSound`). Complete and
image-sound gives `ReadsLift` (`readsLift_of`), and when B's carrier entry is injective it gives
both back (`forced_of_readsLift`): its acceptance set is the image of ψ along
`CA`. The same necessity holds at the scheme level, in the commitment-equality
form over a binding commitment function (`forced_at_snapshot_scheme_level`)
and in the extension-proof form over a growth that erases nothing
(`forced_at_enduring_scheme_level`).

## Chains compose

A verifier lifted one record further stays complete and image-sound
(`liftedVerifier_complete`, `liftedVerifier_imageSound`), and so does one that
also conjoins a claim native to the new record with its own checker
(`liftedAndVerifier`). `LiftChain` iterates this to any finite depth;
`LiftChain.verifierOf` is the scheme it builds and `LiftChain.verifierOf_spec`
proves it image-sound. Lifting a context-reading claim neither cures nor
introduces a determination failure
(`liftC_determined_iff`, under injective `embed` and `CA`).

## The lift as an enduring scheme

Over any commitment to a growth of B, the lift is an enduring scheme whose
verifier reads only `embed`, `V` and the commitment (`liftingScheme`), and it
is enduring-sound when the growth erases nothing (`liftingScheme_enduringSound`).
Conjoined with a native claim, so is the chain at its last record
(`liftingChainScheme`, `LiftChain.andScheme` and their enduring soundness). The
snapshot construction, the anchor construction at equality, is complete
and image-sound for every determined claim, so every claim it verifies over A
lifts to an enduringly sound claim over B (`verified_lifts`). The anchor
construction's own verifier is image-sound for every monotone determined
claim exactly when the commitment's extension proof is image-sound from
committed values (`enduringScheme_imageSound_iff`), and that is not automatic
(`enduringScheme_not_imageSound`).

`liftC` reads φ at the same context as B's claim; a claim whose A-side context
differs from B's is not addressed. `embed : CommA → EB` is always a hypothesis:
`EB` carries no inhabitant of its own, so an embedding into it must be
supplied. The computable stratum's form is `Effective.Lifting`.
-/

namespace Factoring

universe u

variable {Context : Type} [Nonempty Context]

section Generic

variable {EA EB CommA : Type}

/-! ## The lift, an existential image -/

/-- `wB` carries an A record `wA`: some entry of `wB` is `embed`'s image of the
    commitment `CA` assigns to `wA`. -/
def Carries (embed : CommA → EB) (CA : Record EA → CommA) (wB : Record EB)
    (wA : Record EA) : Prop := ∃ h, embed h ∈ wB ∧ CA wA = h

/-- **The lift** of a claim `φ` settled over A, read over B: its existential
    image along `Carries` (`Factoring.image`). It holds of `wB` in a context
    exactly when some A record `wB` carries satisfies `φ` there. -/
def liftC (embed : CommA → EB) (CA : Record EA → CommA) (φ : Claim EA Context) :
    Claim EB Context :=
  image (fun wA wB => Carries embed CA wB wA) φ

/-- The lift of a claim `ψ` that reads no context: `liftC` at `ψ`, read in
    none. -/
abbrev lift (embed : CommA → EB) (CA : Record EA → CommA) (ψ : Record EA → Prop) :
    Record EB → Prop := fun wB => liftC (Context := Unit) embed CA (fun w _ => ψ w) wB ()

/-- **Image-soundness.** A verifier predicate `V` over commitments is
    image-sound for `ψ` along `C`: a certificate it accepts at any committed
    value, not only at a commitment the verifier has seen made, names a record
    with that commitment at which `ψ` holds. -/
def ImageSound {R Comm P : Type} (C : R → Comm) (ψ : R → Prop) (V : Comm → P → Prop) :
    Prop :=
  ∀ h c, V h c → ∃ w, C w = h ∧ ψ w

/-- A scheme is image-sound when its verifier is, for the claim in every
    context. -/
abbrev Scheme.ImageSound {R X : Type} {S : Stratum.{u}} {Comm : Type} {eC : S.Enc Comm}
    {C : R → Comm} {φ : R → X → Prop} (s : Scheme S eC C φ) : Prop :=
  Factoring.ImageSound C (fun w => ∀ ξ, φ w ξ) s.V

omit [Nonempty Context] in
/-- Determination of the lift is free: it never mentions a context. -/
theorem lift_determined (embed : CommA → EB) (CA : Record EA → CommA) (ψ) :
    Factoring.Determined (fun wB (_ : Context) => lift embed CA ψ wB) := fun _ _ _ => Iff.rfl

omit [Nonempty Context] in
/-- **Monotonicity of the lift is free** over any growth that erases nothing,
    with no hypothesis on ψ: the lift reads only which entries are present
    (`positive_presence_monotone`), so the carrying relation is up-closed in
    its target. -/
theorem lift_monotone {G : Growth (Record EB)} (hG : ErasesNothing G) (embed : CommA → EB)
    (CA : Record EA → CommA) (ψ) :
    Monotone G (fun wB (_ : Context) => lift embed CA ψ wB) :=
  positive_presence_monotone hG fun _ _ _ hi ⟨wA, ⟨h, hm, hc⟩, hψ⟩ => ⟨wA, ⟨h, hi _ hm, hc⟩, hψ⟩

/-- **The lift is the existential image of ψ along `Carries`.** `wB` satisfies the
    lift of ψ iff some A record `wA` it carries satisfies ψ: `lift`'s
    definition, read. -/
theorem lift_iff_exists_carries (embed : CommA → EB) (CA : Record EA → CommA) (ψ)
    (wB : Record EB) : lift embed CA ψ wB ↔ ∃ wA, Carries embed CA wB wA ∧ ψ wA :=
  Iff.rfl

/-! ## The verifier and `ReadsLift` -/

/-- B reads the lift through a verifier predicate `V` over A's commitments,
    with no completeness and no soundness bundled: those are what
    `forced_of_readsLift` derives. The right-hand side names B's record,
    `embed`, and `V` only — never `CA`, an A record, or ψ. This iff is the content;
    a bare checker would be vacuous, since every determined claim has one at this
    stratum (`Factoring.oracle_certifiable_iff`). -/
def ReadsLift (embed : CommA → EB) (CA : Record EA → CommA) (ψ : Record EA → Prop)
    {P : Type} (V : CommA → P → Prop) : Prop :=
  ∀ wB, lift embed CA ψ wB ↔ ∃ h c, embed h ∈ wB ∧ V h c

/-- **The lift, sufficiency.** Complete and image-sound ⟹ the verifier reads the lift. -/
theorem readsLift_of (embed : CommA → EB) (CA : Record EA → CommA) {ψ : Record EA → Prop}
    {P : Type} (V : CommA → P → Prop)
    (complete : ∀ wA, ψ wA → ∃ c, V (CA wA) c) (imageSound : ImageSound CA ψ V) :
    ReadsLift embed CA ψ V := by
  intro wB; constructor
  · rintro ⟨wA, ⟨h, hm, rfl⟩, hψ⟩
    obtain ⟨c, hc⟩ := complete wA hψ
    exact ⟨CA wA, c, hm, hc⟩
  · rintro ⟨h, c, hm, hv⟩
    obtain ⟨wA, hc, hψ⟩ := imageSound h c hv
    exact ⟨wA, ⟨h, hm, hc⟩, hψ⟩

/-- **The lift, necessity.** If B's carrier entry is injective, a verifier that
    reads the lift is complete and image-sound. Neither clause is a modeling choice. -/
theorem forced_of_readsLift (embed : CommA → EB) (hinj : ∀ h h', embed h = embed h' → h = h')
    (CA : Record EA → CommA) {ψ : Record EA → Prop} {P : Type} (V : CommA → P → Prop)
    (hr : ReadsLift embed CA ψ V) :
    (∀ wA, ψ wA → ∃ c, V (CA wA) c) ∧ ImageSound CA ψ V := by
  constructor
  · intro wA hψ
    obtain ⟨h, c, hm, hv⟩ := (hr [embed (CA wA)]).mp ⟨wA, ⟨CA wA, by simp, rfl⟩, hψ⟩
    have : h = CA wA := hinj _ _ (by simpa using hm)
    exact ⟨c, this ▸ hv⟩
  · intro h c hv
    obtain ⟨wA, ⟨h', hm, hc⟩, hψ⟩ := (hr [embed h]).mpr ⟨h, c, by simp, hv⟩
    have : h' = h := hinj _ _ (by simpa using hm)
    exact ⟨wA, hc.trans this, hψ⟩

/-! ## The Boolean structure -/

theorem lift_and_imp (embed : CommA → EB) (CA : Record EA → CommA) (ψ χ) (wB) :
    lift embed CA (fun w => ψ w ∧ χ w) wB → lift embed CA ψ wB ∧ lift embed CA χ wB :=
  fun ⟨wA, hc, hψ, hχ⟩ => ⟨⟨wA, hc, hψ⟩, ⟨wA, hc, hχ⟩⟩

/-- The converse fails: two A snapshots recorded in B can each satisfy one conjunct
    while no single snapshot satisfies both. -/
theorem lift_and_not_of_and :
    ∃ (embed : Record Unit → Record Unit) (CA : Record Unit → Record Unit)
      (ψ χ : Record Unit → Prop) (wB : Record (Record Unit)),
      lift embed CA ψ wB ∧ lift embed CA χ wB ∧ ¬ lift embed CA (fun w => ψ w ∧ χ w) wB := by
  refine ⟨id, id, fun w => w.length = 1, fun w => w.length = 2, [[()], [(), ()]], ?_, ?_, ?_⟩
  · exact ⟨[()], ⟨[()], by simp, rfl⟩, rfl⟩
  · exact ⟨[(), ()], ⟨[(), ()], by simp, rfl⟩, rfl⟩
  · rintro ⟨wA, _, h1, h2⟩
    omega

/-! ## Chains compose -/

variable {CommB : Type}

/-- The verifier over `CommB` for a further-lifted claim: a certificate carries a B
    record, an A commitment, and a `V`-certificate for it; acceptance checks the B
    record's commitment and that the record actually carries the lifted A
    commitment. No injectivity of `CB` is needed anywhere below. -/
def liftedVerifier (embed : CommA → EB) (CB : Record EB → CommB) {P : Type}
    (V : CommA → P → Prop) : CommB → Record EB × CommA × P → Prop :=
  fun hB c => CB c.1 = hB ∧ embed c.2.1 ∈ c.1 ∧ V c.2.1 c.2.2

/-- Completeness survives a further lift. -/
theorem liftedVerifier_complete (embed : CommA → EB) (CA : Record EA → CommA)
    (CB : Record EB → CommB) {ψ : Record EA → Prop} {P : Type} (V : CommA → P → Prop)
    (hcomplete : ∀ wA, ψ wA → ∃ c, V (CA wA) c) :
    ∀ wB, lift embed CA ψ wB → ∃ c, liftedVerifier embed CB V (CB wB) c := by
  rintro wB ⟨wA, ⟨h, hm, rfl⟩, hψ⟩
  obtain ⟨cS, hcS⟩ := hcomplete wA hψ
  exact ⟨(wB, CA wA, cS), rfl, hm, hcS⟩

/-- Image soundness survives a further lift. -/
theorem liftedVerifier_imageSound (embed : CommA → EB) (CA : Record EA → CommA)
    (CB : Record EB → CommB) {ψ : Record EA → Prop} {P : Type} (V : CommA → P → Prop)
    (himageSound : ImageSound CA ψ V) :
    ImageSound CB (lift embed CA ψ) (liftedVerifier embed CB V) := by
  rintro hB ⟨wB, h, cS⟩ ⟨hcb, hm, hv⟩
  obtain ⟨wA, hca, hψ⟩ := himageSound h cS hv
  exact ⟨wB, hcb, wA, ⟨h, hm, hca⟩, hψ⟩

/-- The verifier over `CommB` for `lift ψ ∧ φ`: A's verifier through the carried
    commitment, exactly as `liftedVerifier`, plus φ's own explicit checker `Chk`
    on the certificate's B record. -/
def liftedAndVerifier (embed : CommA → EB) (CB : Record EB → CommB) {P : Type}
    (V : CommA → P → Prop) (W : Type) (Chk : Record EB → W → Prop) :
    CommB → Record EB × CommA × P × W → Prop :=
  fun hB c => CB c.1 = hB ∧ embed c.2.1 ∈ c.1 ∧ V c.2.1 c.2.2.1 ∧ Chk c.1 c.2.2.2

/-- Completeness survives a further lift conjoined with a native claim carrying
    its own explicit checker. -/
theorem liftedAndVerifier_complete (embed : CommA → EB) (CA : Record EA → CommA)
    (CB : Record EB → CommB) {ψ : Record EA → Prop} {P : Type} (V : CommA → P → Prop)
    (hcomplete : ∀ wA, ψ wA → ∃ c, V (CA wA) c) {φ : Record EB → Prop} (W : Type)
    (Chk : Record EB → W → Prop) (hφ : ∀ w, φ w ↔ ∃ t, Chk w t) :
    ∀ wB, (lift embed CA ψ wB ∧ φ wB) → ∃ c, liftedAndVerifier embed CB V W Chk (CB wB) c := by
  rintro wB ⟨⟨wA, ⟨h, hm, rfl⟩, hψ⟩, hφw⟩
  obtain ⟨cS, hcS⟩ := hcomplete wA hψ
  obtain ⟨t, ht⟩ := (hφ wB).mp hφw
  exact ⟨(wB, CA wA, cS, t), rfl, hm, hcS, ht⟩

/-- Image soundness survives a further lift conjoined with a native claim
    carrying its own explicit checker. -/
theorem liftedAndVerifier_imageSound (embed : CommA → EB) (CA : Record EA → CommA)
    (CB : Record EB → CommB) {ψ : Record EA → Prop} {P : Type} (V : CommA → P → Prop)
    (himageSound : ImageSound CA ψ V) {φ : Record EB → Prop} (W : Type)
    (Chk : Record EB → W → Prop) (hφ : ∀ w, φ w ↔ ∃ t, Chk w t) :
    ImageSound CB (fun wB => lift embed CA ψ wB ∧ φ wB) (liftedAndVerifier embed CB V W Chk) := by
  rintro hB ⟨wB, h, cS, t⟩ ⟨hcb, hm, hv, ht⟩
  obtain ⟨wA, hca, hψ⟩ := himageSound h cS hv
  exact ⟨wB, hcb, ⟨wA, ⟨h, hm, hca⟩, hψ⟩, (hφ wB).mpr ⟨t, ht⟩⟩

/-- A claim reachable by finitely many hops from a claim with an image-sound
    scheme, carried with the commitment each record uses. Each hop either lifts
    alone (`step`) or conjoins a claim native to the new record with its own
    explicit checker (`stepAnd`). The claims are read in no context, so a
    scheme for `ψ` is one for `fun w (_ : Unit) => ψ w`. -/
inductive LiftChain : (E : Type) → (Comm : Type) → (Record E → Comm) → (Record E → Prop) → Type 1
  | base {E Comm : Type} (C : Record E → Comm) (ψ : Record E → Prop)
      (s : Scheme oracle () C (fun w (_ : Unit) => ψ w)) (imageSound : s.ImageSound) :
      LiftChain E Comm C ψ
  | step {EA CommA EB CommB : Type} {CA : Record EA → CommA} {ψ : Record EA → Prop}
      (prev : LiftChain EA CommA CA ψ) (embed : CommA → EB) (CB : Record EB → CommB) :
      LiftChain EB CommB CB (lift embed CA ψ)
  | stepAnd {EA CommA EB CommB : Type} {CA : Record EA → CommA} {ψ : Record EA → Prop}
      (prev : LiftChain EA CommA CA ψ) (embed : CommA → EB) (CB : Record EB → CommB)
      (φ : Record EB → Prop) (W : Type) (Chk : Record EB → W → Prop)
      (hφ : ∀ w, φ w ↔ ∃ t, Chk w t) :
      LiftChain EB CommB CB (fun w => lift embed CA ψ w ∧ φ w)

/-- The scheme at any depth: structural recursion over the chain — `base`
    gives the base scheme, `step` the scheme whose verifier is `liftedVerifier`
    applied to the previous depth's, `stepAnd` the one whose verifier is
    `liftedAndVerifier` applied to it and the hop's own checker — so the
    construction is visible in the statement, not merely asserted to exist.
    Completeness at each depth is the previous depth's, carried by
    `liftedVerifier_complete` or `liftedAndVerifier_complete`. -/
def LiftChain.verifierOf : ∀ {E Comm : Type} {C : Record E → Comm} {ψ : Record E → Prop},
    LiftChain E Comm C ψ → Scheme oracle () C (fun w (_ : Unit) => ψ w)
  | _, _, _, _, .base _ _ s _ => s
  | _, _, _, _, .step prev embed CB =>
    { Proof := _, eP := (), V := liftedVerifier embed CB prev.verifierOf.V, dec := trivial
      complete := fun w _ =>
        liftedVerifier_complete embed _ CB prev.verifierOf.V
          (fun wA => prev.verifierOf.complete wA ()) w }
  | _, _, _, _, .stepAnd prev embed CB _ W Chk hφ =>
    { Proof := _, eP := (), V := liftedAndVerifier embed CB prev.verifierOf.V W Chk
      dec := trivial
      complete := fun w _ =>
        liftedAndVerifier_complete embed _ CB prev.verifierOf.V
          (fun wA => prev.verifierOf.complete wA ()) W Chk hφ w }

/-- Every claim a `LiftChain` reaches, at any finite depth, has `verifierOf`
    — the explicit iterated scheme itself, never merely its existence —
    image-sound for it; it is complete by construction. Proved by induction on
    the chain, from the base scheme through `liftedVerifier_imageSound` at each
    `step` and `liftedAndVerifier_imageSound` at each `stepAnd`. -/
theorem LiftChain.verifierOf_spec :
    ∀ {E Comm : Type} {C : Record E → Comm} {ψ : Record E → Prop} (ch : LiftChain E Comm C ψ),
      ch.verifierOf.ImageSound
  | _, _, _, _, .base _ _ _ hi => hi
  | _, _, _, _, .step prev embed CB => fun h c hv =>
      let ⟨w, hw, hl⟩ := liftedVerifier_imageSound embed _ CB prev.verifierOf.V
        (fun h c hv => let ⟨w, hw, hψ⟩ := prev.verifierOf_spec h c hv; ⟨w, hw, hψ ()⟩) h c hv
      ⟨w, hw, fun _ => hl⟩
  | _, _, _, _, .stepAnd prev embed CB _ W Chk hφ => fun h c hv =>
      let ⟨w, hw, hl⟩ := liftedAndVerifier_imageSound embed _ CB prev.verifierOf.V
        (fun h c hv => let ⟨w, hw, hψ⟩ := prev.verifierOf_spec h c hv; ⟨w, hw, hψ ()⟩)
        W Chk hφ h c hv
      ⟨w, hw, fun _ => hl⟩

/-! ## Determination, preserved and reflected -/

omit [Nonempty Context] in
theorem liftC_single (embed : CommA → EB) (hinjE : ∀ h h', embed h = embed h' → h = h')
    (CA : Record EA → CommA) (hinjC : ∀ w w', CA w = CA w' → w = w')
    (φ : Claim EA Context) (wA : Record EA) (ξ : Context) :
    liftC embed CA φ [embed (CA wA)] ξ ↔ φ wA ξ := by
  constructor
  · rintro ⟨wA', ⟨h, hm, hc⟩, hφ⟩
    have h1 : h = CA wA := hinjE _ _ (by simpa using hm)
    have h2 : wA' = wA := hinjC _ _ (hc.trans h1)
    exact h2 ▸ hφ
  · intro hφ
    exact ⟨wA, ⟨CA wA, by simp, rfl⟩, hφ⟩

omit [Nonempty Context] in
theorem liftC_determined_iff (embed : CommA → EB) (hinjE : ∀ h h', embed h = embed h' → h = h')
    (CA : Record EA → CommA) (hinjC : ∀ w w', CA w = CA w' → w = w') (φ : Claim EA Context) :
    Factoring.Determined (liftC embed CA φ) ↔ Factoring.Determined φ := by
  constructor
  · intro hd wA ξ ξ'
    rw [← liftC_single embed hinjE CA hinjC φ wA ξ, ← liftC_single embed hinjE CA hinjC φ wA ξ']
    exact hd _ ξ ξ'
  · intro hd wB ξ ξ'
    constructor
    · rintro ⟨wA, hc, hφ⟩; exact ⟨wA, hc, (hd wA ξ ξ').mp hφ⟩
    · rintro ⟨wA, hc, hφ⟩; exact ⟨wA, hc, (hd wA ξ ξ').mpr hφ⟩

omit [Nonempty Context] in
/-- The lift of a context-reading claim is monotone over any growth that
    erases nothing, as the bare lift is. -/
theorem liftC_monotone {G : Growth (Record EB)} (hG : ErasesNothing G) (embed : CommA → EB)
    (CA : Record EA → CommA) (φ : Claim EA Context) : Monotone G (liftC embed CA φ) :=
  positive_presence_monotone hG fun _ _ _ hi ⟨wA, ⟨h, hm, hc⟩, hφ⟩ => ⟨wA, ⟨h, hi _ hm, hc⟩, hφ⟩

/-- `lift`'s single-record reduction, `liftC_single` itself rather than a
    second proof: `lift` is `liftC` at `Unit`, over an A-claim that ignores
    its context. -/
theorem lift_single (embed : CommA → EB)
    (hinjE : ∀ h h', embed h = embed h' → h = h')
    (CA : Record EA → CommA) (hinjC : ∀ w w', CA w = CA w' → w = w')
    (ψ : Record EA → Prop) (wA : Record EA) :
    lift embed CA ψ [embed (CA wA)] ↔ ψ wA :=
  liftC_single embed hinjE CA hinjC (Context := Unit) (fun w _ => ψ w) wA ()

end Generic

section CorePart

/-! ## The lift as an enduring scheme

`lift embed CA ψ : Record EB → Prop` has the type of a claim's record
argument for any `EB`, so every general result applies to it directly. -/

variable {EA EB CommA CommB : Type}

/-- The lifted claim in any context: `liftC` at `ψ`, which reads none. -/
abbrev liftedClaim (embed : CommA → EB) (CA : Record EA → CommA)
    (ψ : Record EA → Prop) : Factoring.Claim EB Context := liftC embed CA (fun w _ => ψ w)

omit [Nonempty Context] in
theorem liftedClaim_monotone {G : Growth (Record EB)} (hG : ErasesNothing G)
    (embed : CommA → EB) (CA : Record EA → CommA) (ψ : Record EA → Prop) :
    Monotone G (liftedClaim (Context := Context) embed CA ψ) :=
  lift_monotone hG embed CA ψ

omit [Nonempty Context] in
/-- The explicit checker `enduringScheme` needs, curried out of `ReadsLift` at
    `readsLift_of`'s own hypotheses — no existential checker anywhere. -/
theorem liftedClaim_checker (embed : CommA → EB) (CA : Record EA → CommA)
    {ψ : Record EA → Prop} {P : Type} (V : CommA → P → Prop)
    (hcomplete : ∀ wA, ψ wA → ∃ c, V (CA wA) c)
    (himageSound : ImageSound CA ψ V) (w : Factoring.Record EB)
    (ξ : Context) :
    liftedClaim (Context := Context) embed CA ψ w ξ ↔
      ∃ t : CommA × P, embed t.1 ∈ w ∧ V t.1 t.2 := by
  have hreads := readsLift_of embed CA V hcomplete himageSound
  show lift embed CA ψ w ↔ ∃ t : CommA × P, embed t.1 ∈ w ∧ V t.1 t.2
  rw [hreads w]
  constructor
  · rintro ⟨h, c, hm, hv⟩
    exact ⟨(h, c), hm, hv⟩
  · rintro ⟨⟨h, c⟩, hm, hv⟩
    exact ⟨h, c, hm, hv⟩

omit [Nonempty Context] in
/-- **The lift as a Core enduring scheme.** Explicit witness `CommA × P`,
    explicit checker `embed t.1 ∈ w ∧ V t.1 t.2` — its verifier names only
    `embed`, `V`, and `Γ` (through `Γ.C`/`Γ.VC`), never `CA`, an A record,
    or `ψ`. -/
def liftingScheme (embed : CommA → EB) (CA : Record EA → CommA)
    {ψ : Record EA → Prop} {P : Type} (V : CommA → P → Prop)
    (hcomplete : ∀ wA, ψ wA → ∃ c, V (CA wA) c)
    (himageSound : ImageSound CA ψ V)
    {G : Growth (Record EB)} (Γ : Commitment G CommB) :
    Scheme oracle () Γ.C (liftedClaim (Context := Context) embed CA ψ) :=
  Factoring.enduringScheme Γ (liftedClaim embed CA ψ)
    (CommA × P) (fun w t => embed t.1 ∈ w ∧ V t.1 t.2)
    (liftedClaim_checker embed CA V hcomplete himageSound)

omit [Nonempty Context] in
theorem liftingScheme_enduringSound {G : Growth (Record EB)} (hG : ErasesNothing G)
    (embed : CommA → EB) (CA : Record EA → CommA)
    {ψ : Record EA → Prop} {P : Type} (V : CommA → P → Prop)
    (hcomplete : ∀ wA, ψ wA → ∃ c, V (CA wA) c)
    (himageSound : ImageSound CA ψ V) (Γ : Commitment G CommB) :
    EnduringSound G (liftingScheme (Context := Context) embed CA V hcomplete himageSound Γ) :=
  enduringScheme_enduringSound Γ (liftedClaim embed CA ψ)
    (liftedClaim_monotone hG embed CA ψ)
    (CommA × P) (fun w t => embed t.1 ∈ w ∧ V t.1 t.2)
    (liftedClaim_checker embed CA V hcomplete himageSound)

/-- **Necessity at the snapshot scheme level.** A verifier whose certificate
    carries a B record, an A commitment, and an A certificate, accepted when
    that record commits to the same value as B's record (`C c.1 = C w`) and
    carries the A commitment that `V` accepts, that is complete and sound for
    the lifted claim over a binding commitment function forces A's own
    verifier complete and image-sound. This is the commitment-equality form,
    not `liftingScheme`'s extension-proof form, which
    `forced_at_enduring_scheme_level` gives instead. Binding identifies the
    certificate's B record with the committed one, which reduces the scheme
    level to `forced_of_readsLift`. -/
theorem forced_at_snapshot_scheme_level (embed : CommA → EB)
    (hinj : ∀ h h', embed h = embed h' → h = h') (CA : Record EA → CommA)
    {ψ : Record EA → Prop} {P : Type} (V : CommA → P → Prop) (C : Record EB → CommB)
    (hbind : ∀ w w', C w = C w' → w = w')
    (hcomplete : ∀ w, lift embed CA ψ w →
      ∃ c : Record EB × CommA × P, C c.1 = C w ∧ embed c.2.1 ∈ c.1 ∧ V c.2.1 c.2.2)
    (hsound : ∀ (w : Record EB) (c : Record EB × CommA × P),
        C c.1 = C w ∧ embed c.2.1 ∈ c.1 ∧ V c.2.1 c.2.2 → lift embed CA ψ w) :
    (∀ wA, ψ wA → ∃ c, V (CA wA) c) ∧ ImageSound CA ψ V := by
  apply forced_of_readsLift embed hinj CA V
  intro w
  constructor
  · intro hl
    obtain ⟨⟨w', h, c⟩, hC, hm, hv⟩ := hcomplete w hl
    have : w' = w := hbind _ _ hC
    subst this
    exact ⟨h, c, hm, hv⟩
  · rintro ⟨h, c, hm, hv⟩
    exact hsound w (w, h, c) ⟨rfl, hm, hv⟩

/-- **Necessity at the enduring scheme level.** A verifier whose certificate
    takes `liftingScheme`'s own form, a B record, an A commitment with its
    certificate, and an extension proof, accepted on an extension proof from
    that record to B's and carrying the A commitment that `V` accepts, that is
    complete and sound for the lifted claim over a commitment to a growth that
    erases nothing forces A's own verifier complete and image-sound.
    `Γ.sound` and erasing nothing put the carried A commitment inside B's
    record, and `Γ.complete` at reflexivity supplies the proof in the other
    direction, which reduces it to `forced_of_readsLift`. -/
theorem forced_at_enduring_scheme_level {G : Growth (Record EB)} (hG : ErasesNothing G)
    (embed : CommA → EB)
    (hinj : ∀ h h', embed h = embed h' → h = h') (CA : Record EA → CommA)
    {ψ : Record EA → Prop} {P : Type} (V : CommA → P → Prop) (Γ : Commitment G CommB)
    (hcomplete : ∀ w, lift embed CA ψ w →
      ∃ c : Record EB × (CommA × P) × Γ.VCProof,
        (embed c.2.1.1 ∈ c.1 ∧ V c.2.1.1 c.2.1.2) ∧ Γ.VC (Γ.C c.1) (Γ.C w) c.2.2)
    (hsound : ∀ (w : Record EB) (c : Record EB × (CommA × P) × Γ.VCProof),
        (embed c.2.1.1 ∈ c.1 ∧ V c.2.1.1 c.2.1.2) ∧ Γ.VC (Γ.C c.1) (Γ.C w) c.2.2 →
        lift embed CA ψ w) :
    (∀ wA, ψ wA → ∃ c, V (CA wA) c) ∧ ImageSound CA ψ V := by
  apply forced_of_readsLift embed hinj CA V
  intro w
  constructor
  · intro hl
    obtain ⟨⟨w', ⟨h, c⟩, π⟩, ⟨hm, hv⟩, hvc⟩ := hcomplete w hl
    exact ⟨h, c, hG w' w (Γ.sound w' w π hvc) _ hm, hv⟩
  · rintro ⟨h, c, hm, hv⟩
    obtain ⟨π, hπ⟩ := Γ.complete w w (G.refl w)
    exact hsound w (w, (h, c), π) ⟨⟨hm, hv⟩, hπ⟩

/-! ## The chain at scheme level

`Factoring.Claim.and` conjoins a lift with a claim native to the last
record. -/

omit [Nonempty Context] in
/-- The explicit paired checker `enduringScheme` needs for
    `Claim.and (liftedClaim embed CA ψ) φ`: the lift's checker paired with `φ`'s
    own, curried the same way `liftedClaim_checker` is. -/
theorem liftingChain_checker (embed : CommA → EB) (CA : Record EA → CommA)
    {ψ : Record EA → Prop} {P : Type} (V : CommA → P → Prop)
    (hcomplete : ∀ wA, ψ wA → ∃ c, V (CA wA) c)
    (himageSound : ImageSound CA ψ V)
    {φ : Factoring.Claim EB Context} (W : Type) (Chk : Factoring.Record EB → W → Prop)
    (hChkφ : ∀ w ξ, φ w ξ ↔ ∃ t, Chk w t) (w : Factoring.Record EB) (ξ : Context) :
    Claim.and (liftedClaim embed CA ψ) φ w ξ ↔
      ∃ t : (CommA × P) × W, (embed t.1.1 ∈ w ∧ V t.1.1 t.1.2) ∧ Chk w t.2 := by
  show liftedClaim embed CA ψ w ξ ∧ φ w ξ ↔ _
  rw [liftedClaim_checker embed CA V hcomplete himageSound w ξ, hChkφ w ξ]
  constructor
  · rintro ⟨⟨t1, ht1⟩, ⟨t2, ht2⟩⟩
    exact ⟨(t1, t2), ht1, ht2⟩
  · rintro ⟨⟨t1, t2⟩, ht1, ht2⟩
    exact ⟨⟨t1, ht1⟩, ⟨t2, ht2⟩⟩

/-- **The chain at scheme level.** A native Core claim `φ` with an explicit
    checker `(W, Chk, hChkφ)`, conjoined with the lift: a named enduring scheme
    for `Claim.and (liftedClaim embed CA ψ) φ`. -/
def liftingChainScheme (embed : CommA → EB) (CA : Record EA → CommA)
    {ψ : Record EA → Prop} {P : Type} (V : CommA → P → Prop)
    (hcomplete : ∀ wA, ψ wA → ∃ c, V (CA wA) c)
    (himageSound : ImageSound CA ψ V)
    {φ : Factoring.Claim EB Context} (W : Type) (Chk : Factoring.Record EB → W → Prop)
    (hChkφ : ∀ w ξ, φ w ξ ↔ ∃ t, Chk w t) {G : Growth (Record EB)} (Γ : Commitment G CommB) :
    Scheme oracle () Γ.C (Claim.and (liftedClaim embed CA ψ) φ) :=
  Factoring.enduringScheme Γ (Claim.and (liftedClaim embed CA ψ) φ)
    ((CommA × P) × W) (fun w t => (embed t.1.1 ∈ w ∧ V t.1.1 t.1.2) ∧ Chk w t.2)
    (liftingChain_checker embed CA V hcomplete himageSound W Chk hChkφ)

omit [Nonempty Context] in
/-- `liftingChainScheme`'s `EnduringSound`: `φ`'s own monotonicity is the only
    further hypothesis needed, since the lift half is free (`liftedClaim_monotone`). -/
theorem liftingChainScheme_enduringSound {G : Growth (Record EB)} (hG : ErasesNothing G)
    (embed : CommA → EB)
    (CA : Record EA → CommA) {ψ : Record EA → Prop} {P : Type} (V : CommA → P → Prop)
    (hcomplete : ∀ wA, ψ wA → ∃ c, V (CA wA) c)
    (himageSound : ImageSound CA ψ V)
    {φ : Claim EB Context} (hmφ : Monotone G φ)
    (W : Type) (Chk : Record EB → W → Prop) (hChkφ : ∀ w ξ, φ w ξ ↔ ∃ t, Chk w t)
    (Γ : Commitment G CommB) :
    EnduringSound G (liftingChainScheme embed CA V hcomplete himageSound W Chk hChkφ Γ) :=
  enduringScheme_enduringSound Γ (Claim.and (liftedClaim embed CA ψ) φ)
    (and_monotone (liftedClaim_monotone hG embed CA ψ) hmφ)
    ((CommA × P) × W) (fun w t => (embed t.1.1 ∈ w ∧ V t.1.1 t.1.2) ∧ Chk w t.2)
    (liftingChain_checker embed CA V hcomplete himageSound W Chk hChkφ)

/-- **A chain verified at its own last record**: results reached through a
    chain of any depth, conjoined with claims native to the last record — the
    record a final `stepAnd` hop would reach — have an enduringly sound scheme
    over that record's own commitment. One application of `liftingChainScheme`
    over `prev.verifierOf` — the chain's own iterated verifier — needs no
    further induction on the chain. -/
def LiftChain.andScheme {EA CommA EB CommB : Type} {CA : Record EA → CommA}
    {ψ : Record EA → Prop} (prev : LiftChain EA CommA CA ψ) (embed : CommA → EB)
    {φ : Claim EB Context} (W : Type) (Chk : Record EB → W → Prop)
    (hChkφ : ∀ w ξ, φ w ξ ↔ ∃ t, Chk w t) {G : Growth (Record EB)} (Γ : Commitment G CommB) :
    Scheme oracle () Γ.C (Claim.and (liftedClaim embed CA ψ) φ) :=
  liftingChainScheme embed CA prev.verifierOf.V (fun wA => prev.verifierOf.complete wA ())
    (fun h c hv => let ⟨w, hw, hψ⟩ := prev.verifierOf_spec h c hv; ⟨w, hw, hψ ()⟩)
    W Chk hChkφ Γ

omit [Nonempty Context] in
/-- `LiftChain.andScheme`'s `EnduringSound`, the same way: the chain's claim,
    carried to its last record and conjoined there with that record's own
    claims, is verified by an enduring-sound scheme over that record's own
    commitment. -/
theorem LiftChain.andScheme_enduringSound {EA CommA EB CommB : Type} {CA : Record EA → CommA}
    {ψ : Record EA → Prop} {G : Growth (Record EB)} (hG : ErasesNothing G)
    (prev : LiftChain EA CommA CA ψ) (embed : CommA → EB)
    {φ : Claim EB Context} (hmφ : Monotone G φ) (W : Type)
    (Chk : Record EB → W → Prop) (hChkφ : ∀ w ξ, φ w ξ ↔ ∃ t, Chk w t)
    (Γ : Commitment G CommB) :
    EnduringSound G (prev.andScheme (Context := Context) embed W Chk hChkφ Γ) :=
  liftingChainScheme_enduringSound hG embed CA prev.verifierOf.V
    (fun wA => prev.verifierOf.complete wA ())
    (fun h c hv => let ⟨w, hw, hψ⟩ := prev.verifierOf_spec h c hv; ⟨w, hw, hψ ()⟩)
    hmφ W Chk hChkφ Γ

/-! ## The snapshot construction, complete and image-sound

Unlike the rest of `CorePart`, this part is not about a lift at all. The
snapshot construction is the anchor construction at equality
(`enduringScheme` at `eqCommitment C hbind`, over any binding commitment
function): its verifier is complete and image-sound for every determined
claim with an explicit checker, so every claim it verifies over A lifts to
an enduringly sound claim over B. -/

section Snapshot

variable {R Comm : Type}

theorem snapshotScheme_complete (C : R → Comm) (hbind : ∀ w w', C w = C w' → w = w')
    (φ : R → Context → Prop) (hd : Determined φ) (W : Type) (Chk : R → W → Prop)
    (hChk : ∀ w ξ, φ w ξ ↔ ∃ t, Chk w t) :
    ∀ w, determinedProj φ hd w →
      ∃ c, (enduringScheme (eqCommitment C hbind) φ W Chk hChk).V (C w) c := by
  intro w hw
  obtain ⟨t, ht⟩ := (hChk w _).mp hw
  exact ⟨(w, t, C w), ht, rfl⟩

theorem snapshotScheme_imageSound (C : R → Comm) (hbind : ∀ w w', C w = C w' → w = w')
    (φ : R → Context → Prop) (hd : Determined φ) (W : Type) (Chk : R → W → Prop)
    (hChk : ∀ w ξ, φ w ξ ↔ ∃ t, Chk w t) :
    ImageSound C (determinedProj φ hd) (enduringScheme (eqCommitment C hbind) φ W Chk hChk).V := by
  rintro h ⟨w, t, π⟩ ⟨ht, hC⟩
  exact ⟨w, hC, (hChk w _).mpr ⟨t, ht⟩⟩

end Snapshot

variable {Comm : Type}

/-- Every claim the snapshot construction verifies over A lifts, through that
    same scheme, to an enduring claim over B, over any growth of B that erases
    nothing. A's commitment function and claim range over their own alphabet
    `EA`, never forced to share B's. -/
theorem verified_lifts {G : Growth (Record EB)} (hG : ErasesNothing G) (embed : Comm → EB)
    (C : Record EA → Comm) (hbind : ∀ w w', C w = C w' → w = w')
    (φ : Claim EA Context) (hd : Determined φ) (W : Type) (Chk : Record EA → W → Prop)
    (hChk : ∀ w ξ, φ w ξ ↔ ∃ t, Chk w t) (ΓB : Commitment G CommB) :
    EnduringSound G
      (liftingScheme (EA := EA) (Context := Context) embed C
        (enduringScheme (eqCommitment C hbind) φ W Chk hChk).V
        (snapshotScheme_complete C hbind φ hd W Chk hChk)
        (snapshotScheme_imageSound C hbind φ hd W Chk hChk) ΓB) :=
  liftingScheme_enduringSound hG _ _ _ _ _ ΓB

section ImageSound

variable {R Comm : Type}

/-- The extension proof is image-sound in its target: a proof accepted from a
    committed value names a value some record commits to. -/
def VCImageSound {G : Growth R} (Γ : Commitment G Comm) : Prop :=
  ∀ w₀ h π, Γ.VC (Γ.C w₀) h π → ∃ w, Γ.C w = h

theorem enduringScheme_imageSound_of {G : Growth R} (Γ : Commitment G Comm)
    (hΓ : VCImageSound Γ) (φ : R → Context → Prop) (hd : Determined φ)
    (hm : Monotone G φ) (W : Type) (Chk : R → W → Prop)
    (hChk : ∀ w ξ, φ w ξ ↔ ∃ t, Chk w t) :
    ImageSound Γ.C (determinedProj φ hd) (enduringScheme Γ φ W Chk hChk).V := by
  rintro h ⟨w₀, t, π⟩ ⟨hchk, hvc⟩
  obtain ⟨w, rfl⟩ := hΓ w₀ _ _ hvc
  have hg : G.grow w₀ w := Γ.sound w₀ w π hvc
  have h0 : determinedProj φ hd w₀ := (hChk w₀ _).mpr ⟨t, hchk⟩
  refine ⟨w, rfl, ?_⟩
  exact (determinedProj_iff hd w Classical.ofNonempty).mpr
    (hm w₀ w _ ((determinedProj_iff hd w₀ _).mp h0) hg)

theorem vcImageSound_of_enduringScheme_imageSound {G : Growth R} (Γ : Commitment G Comm)
    (h : ImageSound Γ.C
        (determinedProj (X := Context) (fun _ _ => True) (fun _ _ _ => Iff.rfl))
        (enduringScheme Γ (fun _ (_ : Context) => True) Unit (fun _ _ => True)
          (fun _ _ => ⟨fun _ => ⟨(), trivial⟩, fun _ => trivial⟩)).V) :
    VCImageSound Γ := by
  intro w₀ hh π hvc
  obtain ⟨w, hw, _⟩ := h hh (w₀, (), π) ⟨trivial, hvc⟩
  exact ⟨w, hw⟩

/-- **The image-soundness criterion.** The anchor construction's verifier is
    image-sound for every monotone determined claim exactly when the extension
    proof is image-sound from committed values, over any growth. -/
theorem enduringScheme_imageSound_iff {G : Growth R} (Γ : Commitment G Comm) :
    VCImageSound Γ ↔
      ∀ (φ : R → Context → Prop) (hd : Determined φ), Monotone G φ →
        ∀ (W : Type) (Chk : R → W → Prop) (hChk : ∀ w ξ, φ w ξ ↔ ∃ t, Chk w t),
          ImageSound Γ.C (determinedProj φ hd) (enduringScheme Γ φ W Chk hChk).V :=
  ⟨fun hΓ φ hd hm W Chk hChk => enduringScheme_imageSound_of Γ hΓ φ hd hm W Chk hChk,
   fun h => vcImageSound_of_enduringScheme_imageSound Γ
     (h _ _ (fun _ _ _ hx _ => hx) Unit _ _)⟩

omit [Nonempty Context] in
/-- The anchor construction's verifier is NOT image-sound in general, over
    any growth with a record: `VC` soundness says nothing at values outside
    the commitment's image. The image-soundness criterion above names exactly
    what closes this gap; this is the demonstration that it is not closed by
    itself. -/
theorem enduringScheme_not_imageSound (G : Growth R) (w₀ : R) :
    ∃ (Γ : Commitment G (Option R)) (hChk : ∀ (_ : R) (_ : Context), True ↔ ∃ _t : Unit, True),
      ∃ c, (enduringScheme Γ (fun _ _ => True) Unit (fun _ _ => True) hChk).V none c ∧
        ¬ ∃ w, Γ.C w = none := by
  let Γ : Commitment G (Option R) :=
    { C := some
      VCProof := Unit
      VC := fun h₀ h _ => h = none ∨ ∃ a b, h₀ = some a ∧ h = some b ∧ G.grow a b
      sound := by
        rintro a b _ (h | ⟨a', b', h0, hh, hab⟩)
        · exact absurd h (Option.some_ne_none b)
        · obtain rfl := Option.some.inj h0
          obtain rfl := Option.some.inj hh
          exact hab
      complete := fun a b hg => ⟨(), Or.inr ⟨a, b, rfl, rfl, hg⟩⟩ }
  refine ⟨Γ, fun _ _ => ⟨fun _ => ⟨(), trivial⟩, fun _ => trivial⟩, (w₀, (), ()),
    ⟨trivial, Or.inl rfl⟩, ?_⟩
  rintro ⟨w, hw⟩; simp [Γ] at hw

end ImageSound

end CorePart

end Factoring
