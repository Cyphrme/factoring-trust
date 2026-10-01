import Transport.Conservation
import Core.Corollaries
import Monimic.Composition

/-!
# Lifting — a claim settled in one record, read in another

A claim `ψ` settled over one record's alphabet (A) is read, checked, and enduringly
verified in a second record's alphabet (B) through A's verifier alone — B never
interprets A's claim language, only a recorded commitment and A's verdict on it.

Namespace `Transport`, same as `Transport.Conservation`: the lift is
built entirely from that module's `Record`/`Ext`/`Determined`/`Monotone`, so
it belongs beside it rather than in a sub-namespace.

The lift is the existential image of ψ along `Carries` (`lift_iff_exists_carries`):
`wB` carries an A record `wA` when some entry of `wB` is `embed`'s image of the
commitment `CA` assigns to `wA`, and the lift of ψ holds of `wB` exactly when some
A record it carries satisfies ψ. That is the diamond of modal logic: `lift_and_imp`
and `lift_and_not_of_and` state that the lift of a conjunction implies the
conjunction of lifts and not conversely — it distributes over ∧ one way only —
and `not_lift_not_monotone` states that the negated lift is not monotone as B's
record grows. The rest of the module concerns the verifier side: which
verifiers read the lift, forced complete and image-sound at the
reading level (`forced_of_readsLift`) and the scheme level, both the
commitment-equality form (`forced_at_snapshot_scheme_level`) and
`liftingScheme`'s own extension-proof form
(`forced_at_enduring_scheme_level`), the schemes built from A's verifier
alone, and preservation under a further lift.

## What this module shows

`section Generic` (over two abstract alphabets `EA`/`EB`): the lift of an A-claim
into B, its free determination and monotonicity, and `ReadsLift` — the
characterization of when a verifier predicate `V` over A's commitments, with
no completeness and no soundness bundled, reads the lift, stated as an iff naming only B's record, the carrier
entry, and the verifier (never `CA`, an A record, or `ψ` — a bare checker would
be vacuous at this stratum, where certifiability is determination,
`Factoring.oracle_certifiable_iff`). `readsLift_of`/
`forced_of_readsLift` give both directions; `Carries` and
`lift_iff_exists_carries` exhibit the lift itself as an existential image; and
the Boolean lemmas show ∧ lifts conditionally.

**Determination is preserved and reflected.** `liftC` lifts a
context-dependent A-claim (`Claim EA Context`, unlike `lift`'s bare
`Record EA → Prop`), reading φ at the same context `ξ` as B's claim, since
both alphabets share the one ambient `Context` parameter. `liftC_record` shows it agrees with
`lift` when the A-claim ignores context, and `liftC_single`, under injective
`embed` and `CA`, reduces it to `φ` itself over the single-entry record
`[embed (CA wA)]`.
`liftC_determined_iff` uses that reduction both ways: the lift is determined
iff `φ` is — lifting can neither cure nor introduce a determination failure.
`liftC_monotone` gives monotonicity unconditionally, as `lift_monotone` does
for the bare lift.

**Chains compose.** Given a second commitment `CB` on B (no injectivity needed)
and a verifier predicate `V` reading A's claim, `liftedVerifier` builds a
verifier predicate over `CommB` whose certificate carries a B record, an A
commitment, and a `V`-certificate. `liftedVerifier_complete`/`liftedVerifier_imageSound` show
completeness and image soundness both **survive a further lift**: a verifier one
hop away is exactly as complete and image-sound as the one it wraps.
`liftedAndVerifier` builds the analogous verifier for a hop that also conjoins a
claim `φ` native to B, its certificate carrying an extra witness for `φ`'s own
explicit checker `Chk`; `liftedAndVerifier_complete`/`liftedAndVerifier_imageSound`
show the same survival for that conjoined claim. The preservation lemmas make
no assumption about how many times a
verifier has already been lifted, so a fourth alphabet and beyond follow the
same way, by re-instantiating them again — and `LiftChain` mechanizes exactly
that, at any finite depth: an inductive sequence of hops from a base claim with
an image-sound scheme (`Factoring.Scheme` at the oracle, complete by
construction, `Factoring.Scheme.ImageSound`), where each hop either lifts alone
(`step`) or conjoins a claim native to the new record with its own explicit
checker (`stepAnd`). `LiftChain.verifierOf` names the scheme this construction
actually produces — its verifier `liftedVerifier` for a `step`,
`liftedAndVerifier` for a `stepAnd`, each applied to the previous depth's,
visible in the statement rather than asserted to exist; its completeness is
the previous depth's, carried by the `_complete` lemmas — and
`LiftChain.verifierOf_spec` proves it image-sound for the claim the chain
reaches, by induction from the base scheme through `liftedVerifier_imageSound`
or `liftedAndVerifier_imageSound` at each step. `LiftChain.andScheme` packages
`prev.verifierOf`'s verifier through
`liftingChainScheme`, conjoining a native Core claim `φ` at that record — the
record a final `stepAnd` hop would reach, which is the sense in which the
chain is verified "at its own last record" — and
`LiftChain.andScheme_enduringSound` gives its `EnduringSound` the same way —
one application, at any depth, no second induction.

`section CorePart` (B's alphabet generic, `EB`, rather than fixed to one axiomatized
type — `Core`'s own `Record`/`Claim`/`Determined`/`Monotone`/`Scheme` are used
directly, since they are generic now too, so every Core theorem applies to B's
claims with no translation and no bridge lemma is needed):
`liftingScheme` — the lift packaged as a genuine `enduringScheme` over any Core
commitment `Γ`, with an explicit witness type (`CommA × P`) and checker
naming only `embed` and `V` (never `CA`, an
A record, or `ψ`), and its `EnduringSound`. `liftingChainScheme` — the lift
conjoined, at scheme level, with a native Core claim `φ` carrying its own explicit
checker, again with an explicit paired witness and its `EnduringSound`.
`forced_at_snapshot_scheme_level` gives necessity at that level for the
commitment-equality form: a verifier whose certificate carries a B record, an
A commitment and an A certificate, accepted when that record commits to the
same value as B's record (`Γ.C c.1 = Γ.C w`) and carries the A commitment
that `V` accepts. `forced_at_enduring_scheme_level` gives the same necessity
for `liftingScheme`'s own extension-proof form: a certificate carrying a B
record, an A commitment with its certificate, and an extension proof,
accepted on an extension proof from that record to B's and carries the A
commitment that `V` accepts. Both reduce to `forced_of_readsLift`.

**The trichotomy's own snapshot construction is complete and image-sound.**
`schemeVerifier` reads any Core `Scheme`'s verifier as the bare predicate the
lifting results take;
`snapshotScheme_complete` and `snapshotScheme_imageSound` show
`Factoring.snapshotScheme`'s own verifier is complete and image-sound for any
determined claim with an explicit checker — no lift involved yet.
`verified_lifts` combines that with `liftingScheme`: every claim the
snapshot construction verifies over A, ranging over A's own alphabet rather
than forced to share B's, lifts through that same scheme to an enduringly
sound claim over B.

**When is the enduring construction's own verifier image-sound?** `VCImageSound`
names the condition directly on the commitment: a proof `Γ.VC` accepted from a
committed value `Γ.C w₀` names a value `h` that some record commits to.
`enduringScheme_imageSound_iff` is the characterization: the enduring
construction's verifier is image-sound for every monotone determined claim
exactly when `Γ` has that property. `enduringScheme_not_imageSound`
demonstrates the condition is not automatic — a lawful commitment whose `VC`
accepts outside its own image — which is why `verified_lifts` runs the link
through the snapshot construction rather than the enduring one directly.

## What this module does NOT show

No polynomial stratum: every witness/checker pair here is a bare existence
claim, never bounded by a resource measure. The computable stratum — a
checker that is not just an existence claim but `ComputablePred` — is shown
separately, in `Effective/Lifting.lean`, built on this module's `lift`.
`embed : CommA → EB` is a hypothesis throughout `CorePart`, in the
same position as `Effective`'s `[Denumerable Entry]` section variable — `EB`
carries no inhabitant of its own, so an `embed` into it must be supplied, never
manufactured. `Checks.lean` instantiates
`readsLift_of`/`liftingScheme_enduringSound` at concrete alphabets with a
genuine, non-constant verifier — the concrete non-vacuity witness this
module's own generic result does not restate.

No multi-step scheme composition is needed for a chain of any mix of `step`
and `stepAnd` hops. A scheme for the chain's claim conjoined, at
the record a final `stepAnd` hop would reach, with a native Core claim is
`LiftChain.andScheme`:
one application of `liftingChainScheme` over `prev.verifierOf`, the
already-iterated verifier, needing no second induction — the sense in which
the chain is verified *at its own last record*. What
this declaration shows is not `liftingChainScheme` itself iterated — chained
applications of it, each feeding one into the next — since `LiftChain.andScheme`
applies it exactly once. A `LiftChain.stepAnd` hop conjoins at the plainer
verifier-predicate/`Chk` level of `liftedAndVerifier` instead, one hop at a time,
wrapped into a Core scheme only afterward, by whichever scheme
the whole chain's verifier is finally packaged through.

`liftC` reads φ at the same context `ξ` as B's claim, since both alphabets
share the one ambient `Context` parameter. A claim whose A-side context differs from B's is not
addressed. The bare `lift` behind every Boolean, chain, and verifier result
above still takes no context argument, and none of those results is restated
for `liftC`. `LiftChain.stepAnd`'s native claims are likewise bare record
predicates `Record EB → Prop`, like `lift` itself, never `Claim EB Context` —
the context limit above covers them too.
-/

namespace Transport

open Factoring

variable {Context : Type} [Nonempty Context]

section Generic

variable {EA EB CommA : Type}

/-! ## The lift, and its free properties -/

/-- ψ about A, read in B: some recorded commitment names an A record satisfying ψ. -/
def lift (embed : CommA → EB) (CA : Record EA → CommA) (ψ : Record EA → Prop) :
    Record EB → Prop := fun wB => ∃ h, embed h ∈ wB ∧ ∃ wA, CA wA = h ∧ ψ wA

omit [Nonempty Context] in
/-- Determination of the lift is free: it never mentions a context. -/
theorem lift_determined (embed : CommA → EB) (CA : Record EA → CommA) (ψ) :
    Factoring.Determined (fun wB (_ : Context) => lift embed CA ψ wB) := fun _ _ _ => Iff.rfl

omit [Nonempty Context] in
/-- Monotonicity of the lift is free: no hypothesis on ψ. -/
theorem lift_monotone (embed : CommA → EB) (CA : Record EA → CommA) (ψ) :
    Factoring.Monotone (prefixGrowth EB) (fun wB (_ : Context) => lift embed CA ψ wB) := by
  rintro wB wB' _ ⟨h, hm, rest⟩ ⟨u, rfl⟩
  exact ⟨h, List.mem_append_left u hm, rest⟩

/-! ## The lift as an existential image -/

/-- `wB` carries an A record `wA`: some entry of `wB` is `embed`'s image of the
    commitment `CA` assigns to `wA`. -/
def Carries (embed : CommA → EB) (CA : Record EA → CommA) (wB : Record EB)
    (wA : Record EA) : Prop := ∃ h, embed h ∈ wB ∧ CA wA = h

/-- **The lift is the existential image of ψ along `Carries`.** `wB` satisfies the
    lift of ψ iff some A record `wA` it carries satisfies ψ. -/
theorem lift_iff_exists_carries (embed : CommA → EB) (CA : Record EA → CommA) (ψ)
    (wB : Record EB) : lift embed CA ψ wB ↔ ∃ wA, Carries embed CA wB wA ∧ ψ wA := by
  unfold lift Carries
  constructor
  · rintro ⟨h, hm, wA, hc, hψ⟩
    exact ⟨wA, ⟨h, hm, hc⟩, hψ⟩
  · rintro ⟨wA, ⟨h, hm, hc⟩, hψ⟩
    exact ⟨h, hm, wA, hc, hψ⟩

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
    (complete : ∀ wA, ψ wA → ∃ c, V (CA wA) c)
    (imageSound : ∀ h c, V h c → ∃ wA, CA wA = h ∧ ψ wA) :
    ReadsLift embed CA ψ V := by
  intro wB; constructor
  · rintro ⟨h, hm, wA, rfl, hψ⟩
    obtain ⟨c, hc⟩ := complete wA hψ
    exact ⟨CA wA, c, hm, hc⟩
  · rintro ⟨h, c, hm, hv⟩
    exact ⟨h, hm, imageSound h c hv⟩

/-- **The lift, necessity.** If B's carrier entry is injective, a verifier that
    reads the lift is complete and image-sound. Neither clause is a modeling choice. -/
theorem forced_of_readsLift (embed : CommA → EB) (hinj : ∀ h h', embed h = embed h' → h = h')
    (CA : Record EA → CommA) {ψ : Record EA → Prop} {P : Type} (V : CommA → P → Prop)
    (hr : ReadsLift embed CA ψ V) :
    (∀ wA, ψ wA → ∃ c, V (CA wA) c) ∧ (∀ h c, V h c → ∃ wA, CA wA = h ∧ ψ wA) := by
  constructor
  · intro wA hψ
    obtain ⟨h, c, hm, hv⟩ := (hr [embed (CA wA)]).mp ⟨CA wA, by simp, wA, rfl, hψ⟩
    have : h = CA wA := hinj _ _ (by simpa using hm)
    exact ⟨c, this ▸ hv⟩
  · intro h c hv
    obtain ⟨h', hm, wA, hc, hψ⟩ := (hr [embed h]).mpr ⟨h, c, by simp, hv⟩
    have : h' = h := hinj _ _ (by simpa using hm)
    exact ⟨wA, hc.trans this, hψ⟩

/-! ## The Boolean structure -/

theorem lift_and_imp (embed : CommA → EB) (CA : Record EA → CommA) (ψ χ) (wB) :
    lift embed CA (fun w => ψ w ∧ χ w) wB → lift embed CA ψ wB ∧ lift embed CA χ wB :=
  fun ⟨h, hm, wA, hc, hψ, hχ⟩ => ⟨⟨h, hm, wA, hc, hψ⟩, ⟨h, hm, wA, hc, hχ⟩⟩

/-- The converse fails: two A snapshots recorded in B can each satisfy one conjunct
    while no single snapshot satisfies both. -/
theorem lift_and_not_of_and :
    ∃ (embed : Record Unit → Record Unit) (CA : Record Unit → Record Unit)
      (ψ χ : Record Unit → Prop) (wB : Record (Record Unit)),
      lift embed CA ψ wB ∧ lift embed CA χ wB ∧ ¬ lift embed CA (fun w => ψ w ∧ χ w) wB := by
  refine ⟨id, id, fun w => w.length = 1, fun w => w.length = 2, [[()], [(), ()]], ?_, ?_, ?_⟩
  · exact ⟨[()], by simp, [()], rfl, rfl⟩
  · exact ⟨[(), ()], by simp, [(), ()], rfl, rfl⟩
  · rintro ⟨h, _, wA, rfl, h1, h2⟩
    omega

/-- Negation does not lift: "no recorded A snapshot satisfies ψ" is not monotone in B. -/
theorem not_lift_not_monotone :
    ∃ (embed : Record Unit → Record Unit) (ψ : Record Unit → Prop),
      ¬ Factoring.Monotone (prefixGrowth (Record Unit)) (fun (wB : Record (Record Unit)) (_ : Context) => ¬ lift embed id ψ wB) := by
  refine ⟨id, fun _ => True, fun hm => ?_⟩
  have := hm [] [[]] (Classical.ofNonempty) (fun ⟨_, hm, _⟩ => by simp at hm) ⟨[[]], rfl⟩
  exact this ⟨[], by simp, [], rfl, trivial⟩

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
  rintro wB ⟨h, hm, wA, rfl, hψ⟩
  obtain ⟨cS, hcS⟩ := hcomplete wA hψ
  exact ⟨(wB, CA wA, cS), rfl, hm, hcS⟩

/-- Image soundness survives a further lift. -/
theorem liftedVerifier_imageSound (embed : CommA → EB) (CA : Record EA → CommA)
    (CB : Record EB → CommB) {ψ : Record EA → Prop} {P : Type} (V : CommA → P → Prop)
    (himageSound : ∀ h c, V h c → ∃ wA, CA wA = h ∧ ψ wA) :
    ∀ hB c, liftedVerifier embed CB V hB c → ∃ wB, CB wB = hB ∧ lift embed CA ψ wB := by
  rintro hB ⟨wB, h, cS⟩ ⟨hcb, hm, hv⟩
  obtain ⟨wA, hca, hψ⟩ := himageSound h cS hv
  exact ⟨wB, hcb, h, hm, wA, hca, hψ⟩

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
  rintro wB ⟨⟨h, hm, wA, rfl, hψ⟩, hφw⟩
  obtain ⟨cS, hcS⟩ := hcomplete wA hψ
  obtain ⟨t, ht⟩ := (hφ wB).mp hφw
  exact ⟨(wB, CA wA, cS, t), rfl, hm, hcS, ht⟩

/-- Image soundness survives a further lift conjoined with a native claim
    carrying its own explicit checker. -/
theorem liftedAndVerifier_imageSound (embed : CommA → EB) (CA : Record EA → CommA)
    (CB : Record EB → CommB) {ψ : Record EA → Prop} {P : Type} (V : CommA → P → Prop)
    (himageSound : ∀ h c, V h c → ∃ wA, CA wA = h ∧ ψ wA) {φ : Record EB → Prop} (W : Type)
    (Chk : Record EB → W → Prop) (hφ : ∀ w, φ w ↔ ∃ t, Chk w t) :
    ∀ hB c, liftedAndVerifier embed CB V W Chk hB c →
      ∃ wB, CB wB = hB ∧ (lift embed CA ψ wB ∧ φ wB) := by
  rintro hB ⟨wB, h, cS, t⟩ ⟨hcb, hm, hv, ht⟩
  obtain ⟨wA, hca, hψ⟩ := himageSound h cS hv
  exact ⟨wB, hcb, ⟨h, hm, wA, hca, hψ⟩, (hφ wB).mpr ⟨t, ht⟩⟩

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

/-- The lift of a claim that may read the context. -/
def liftC (embed : CommA → EB) (CA : Record EA → CommA) (φ : Claim EA Context) : Claim EB Context :=
  fun wB ξ => ∃ h, embed h ∈ wB ∧ ∃ wA, CA wA = h ∧ φ wA ξ

omit [Nonempty Context] in
theorem liftC_record (embed : CommA → EB) (CA : Record EA → CommA) (ψ : Record EA → Prop) :
    liftC (Context := Context) embed CA (fun w _ => ψ w) = fun wB _ => lift embed CA ψ wB := rfl

omit [Nonempty Context] in
theorem liftC_single (embed : CommA → EB) (hinjE : ∀ h h', embed h = embed h' → h = h')
    (CA : Record EA → CommA) (hinjC : ∀ w w', CA w = CA w' → w = w')
    (φ : Claim EA Context) (wA : Record EA) (ξ : Context) :
    liftC embed CA φ [embed (CA wA)] ξ ↔ φ wA ξ := by
  constructor
  · rintro ⟨h, hm, wA', hc, hφ⟩
    have h1 : h = CA wA := hinjE _ _ (by simpa using hm)
    have h2 : wA' = wA := hinjC _ _ (hc.trans h1)
    exact h2 ▸ hφ
  · intro hφ
    exact ⟨CA wA, by simp, wA, rfl, hφ⟩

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
    · rintro ⟨h, hm, wA, hc, hφ⟩; exact ⟨h, hm, wA, hc, (hd wA ξ ξ').mp hφ⟩
    · rintro ⟨h, hm, wA, hc, hφ⟩; exact ⟨h, hm, wA, hc, (hd wA ξ ξ').mpr hφ⟩

omit [Nonempty Context] in
theorem liftC_monotone (embed : CommA → EB) (CA : Record EA → CommA) (φ : Claim EA Context) :
    Factoring.Monotone (prefixGrowth EB) (liftC embed CA φ) := by
  rintro wB wB' ξ ⟨h, hm, rest⟩ ⟨u, rfl⟩
  exact ⟨h, List.mem_append_left u hm, rest⟩

/-- `lift`'s single-record reduction, derived from `liftC_single` and
    `liftC_record` rather than reproved: `lift`'s context-free claim is
    `liftC`'s over an A-claim ignoring context, so the two share one proof. -/
theorem lift_single (embed : CommA → EB)
    (hinjE : ∀ h h', embed h = embed h' → h = h')
    (CA : Record EA → CommA) (hinjC : ∀ w w', CA w = CA w' → w = w')
    (ψ : Record EA → Prop) (wA : Record EA) :
    lift embed CA ψ [embed (CA wA)] ↔ ψ wA := by
  simpa [liftC_record] using
    liftC_single embed hinjE CA hinjC (Context := Unit) (fun w _ => ψ w) wA (Classical.ofNonempty)

end Generic

section CorePart

/-! ## The lift as an enduring scheme

`lift embed CA ψ : Record EB → Prop` already has the type a Core `Claim`'s record
argument expects, for *any* `EB` — `Core`'s own `Record`/`Claim`/`Determined`/
`Monotone`/`Scheme` are generic now, so every Core theorem below applies to it
directly, with no bridge lemma and no translation. -/

variable {EA EB CommA CommB : Type}

/-- The lifted Core claim: ψ settled in A, read through `embed` in Core's alphabet. -/
def liftedClaim (embed : CommA → EB) (CA : Record EA → CommA)
    (ψ : Record EA → Prop) : Factoring.Claim EB Context := fun w _ => lift embed CA ψ w

omit [Nonempty Context] in
theorem liftedClaim_determined (embed : CommA → EB) (CA : Record EA → CommA)
    (ψ : Record EA → Prop) :
    Factoring.Determined (liftedClaim (Context := Context) embed CA ψ) :=
  lift_determined embed CA ψ

omit [Nonempty Context] in
theorem liftedClaim_monotone (embed : CommA → EB) (CA : Record EA → CommA)
    (ψ : Record EA → Prop) :
    Factoring.Monotone (Factoring.prefixGrowth EB) (liftedClaim (Context := Context) embed CA ψ) :=
  lift_monotone embed CA ψ

omit [Nonempty Context] in
/-- The explicit checker `enduringScheme` needs, curried out of `ReadsLift` at
    `readsLift_of`'s own hypotheses — no existential checker anywhere. -/
theorem liftedClaim_checker (embed : CommA → EB) (CA : Record EA → CommA)
    {ψ : Record EA → Prop} {P : Type} (V : CommA → P → Prop)
    (hcomplete : ∀ wA, ψ wA → ∃ c, V (CA wA) c)
    (himageSound : ∀ h c, V h c → ∃ wA, CA wA = h ∧ ψ wA) (w : Factoring.Record EB)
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
    (himageSound : ∀ h c, V h c → ∃ wA, CA wA = h ∧ ψ wA)
    (Γ : Factoring.Commitment (Factoring.prefixGrowth EB) CommB) :
    Factoring.Scheme oracle () Γ.C (liftedClaim (Context := Context) embed CA ψ) :=
  Factoring.enduringScheme Γ (liftedClaim embed CA ψ)
    (CommA × P) (fun w t => embed t.1 ∈ w ∧ V t.1 t.2)
    (liftedClaim_checker embed CA V hcomplete himageSound)

omit [Nonempty Context] in
theorem liftingScheme_enduringSound (embed : CommA → EB) (CA : Record EA → CommA)
    {ψ : Record EA → Prop} {P : Type} (V : CommA → P → Prop)
    (hcomplete : ∀ wA, ψ wA → ∃ c, V (CA wA) c)
    (himageSound : ∀ h c, V h c → ∃ wA, CA wA = h ∧ ψ wA)
    (Γ : Factoring.Commitment (Factoring.prefixGrowth EB) CommB) :
    Factoring.EnduringSound (Factoring.prefixGrowth EB)
      (liftingScheme (Context := Context) embed CA V hcomplete himageSound Γ) :=
  Factoring.enduringScheme_enduringSound Γ (liftedClaim embed CA ψ)
    (liftedClaim_monotone embed CA ψ)
    (CommA × P) (fun w t => embed t.1 ∈ w ∧ V t.1 t.2)
    (liftedClaim_checker embed CA V hcomplete himageSound)

/-- **Necessity at the snapshot scheme level.** A verifier whose certificate
    carries a B record, an A commitment, and an A certificate — accepted when
    that record commits to the same value as B's record (`Γ.C c.1 = Γ.C w`)
    and carries the A commitment that `V` accepts — that is complete and
    sound for the lifted claim over genuine commitments forces A's own
    verifier complete and image-sound. This is the commitment-equality form,
    not `liftingScheme`'s extension-proof form, which
    `forced_at_enduring_scheme_level` gives instead. Γ's binding identifies
    the certificate's B record with the committed one, which reduces the
    scheme level to `forced_of_readsLift`. -/
theorem forced_at_snapshot_scheme_level (embed : CommA → EB)
    (hinj : ∀ h h', embed h = embed h' → h = h') (CA : Record EA → CommA)
    {ψ : Record EA → Prop} {P : Type} (V : CommA → P → Prop) (Γ : Factoring.Commitment (Factoring.prefixGrowth EB) CommB)
    (hcomplete : ∀ w, lift embed CA ψ w →
      ∃ c : Factoring.Record EB × CommA × P,
        Γ.C c.1 = Γ.C w ∧ embed c.2.1 ∈ c.1 ∧ V c.2.1 c.2.2)
    (hsound : ∀ (w : Factoring.Record EB) (c : Factoring.Record EB × CommA × P),
        Γ.C c.1 = Γ.C w ∧ embed c.2.1 ∈ c.1 ∧ V c.2.1 c.2.2 → lift embed CA ψ w) :
    (∀ wA, ψ wA → ∃ c, V (CA wA) c) ∧ (∀ h c, V h c → ∃ wA, CA wA = h ∧ ψ wA) := by
  apply forced_of_readsLift embed hinj CA V
  intro w
  constructor
  · intro hl
    obtain ⟨⟨w', h, c⟩, hC, hm, hv⟩ := hcomplete w hl
    have : w' = w := Factoring.prefix_commitment_binds Γ _ _ hC
    subst this
    exact ⟨h, c, hm, hv⟩
  · rintro ⟨h, c, hm, hv⟩
    exact hsound w (w, h, c) ⟨rfl, hm, hv⟩

/-- **Necessity at the enduring scheme level.** A verifier whose certificate
    takes `liftingScheme`'s own form — a B record, an A commitment with its
    certificate, and an extension proof — accepted on an extension proof from
    that record to B's and carries the A commitment that `V` accepts, that is
    complete and sound for the lifted claim over genuine commitments forces
    A's own verifier complete and image-sound. `Γ.sound` puts the carried
    A commitment inside B's record, and `Γ.complete` at reflexivity
    supplies the proof in the other direction, which reduces it to
    `forced_of_readsLift`. -/
theorem forced_at_enduring_scheme_level (embed : CommA → EB)
    (hinj : ∀ h h', embed h = embed h' → h = h') (CA : Record EA → CommA)
    {ψ : Record EA → Prop} {P : Type} (V : CommA → P → Prop) (Γ : Factoring.Commitment (Factoring.prefixGrowth EB) CommB)
    (hcomplete : ∀ w, lift embed CA ψ w →
      ∃ c : Factoring.Record EB × (CommA × P) × Γ.VCProof,
        (embed c.2.1.1 ∈ c.1 ∧ V c.2.1.1 c.2.1.2) ∧ Γ.VC (Γ.C c.1) (Γ.C w) c.2.2)
    (hsound : ∀ (w : Factoring.Record EB) (c : Factoring.Record EB × (CommA × P) × Γ.VCProof),
        (embed c.2.1.1 ∈ c.1 ∧ V c.2.1.1 c.2.1.2) ∧ Γ.VC (Γ.C c.1) (Γ.C w) c.2.2 →
        lift embed CA ψ w) :
    (∀ wA, ψ wA → ∃ c, V (CA wA) c) ∧ (∀ h c, V h c → ∃ wA, CA wA = h ∧ ψ wA) := by
  apply forced_of_readsLift embed hinj CA V
  intro w
  constructor
  · intro hl
    obtain ⟨⟨w', ⟨h, c⟩, π⟩, ⟨hm, hv⟩, hvc⟩ := hcomplete w hl
    obtain ⟨u, rfl⟩ := Γ.sound w' w π hvc
    exact ⟨h, c, List.mem_append_left u hm, hv⟩
  · rintro ⟨h, c, hm, hv⟩
    obtain ⟨π, hπ⟩ := Γ.complete w w (Factoring.ext_refl w)
    exact hsound w (w, (h, c), π) ⟨⟨hm, hv⟩, hπ⟩

/-! ## The chain at scheme level

`Monimic.Composition.Claim.and` conjoins a lift with a native Core claim; no
import cycle arises (`Monimic.Composition` never imports `Transport`), so the
conjunction is genuine sugar rather than an inlined ad hoc `∧`. -/

open Monimic.Composition

omit [Nonempty Context] in
/-- The explicit paired checker `enduringScheme` needs for
    `Claim.and (liftedClaim embed CA ψ) φ`: the lift's checker paired with `φ`'s
    own, curried the same way `liftedClaim_checker` is. -/
theorem liftingChain_checker (embed : CommA → EB) (CA : Record EA → CommA)
    {ψ : Record EA → Prop} {P : Type} (V : CommA → P → Prop)
    (hcomplete : ∀ wA, ψ wA → ∃ c, V (CA wA) c)
    (himageSound : ∀ h c, V h c → ∃ wA, CA wA = h ∧ ψ wA)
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
    (himageSound : ∀ h c, V h c → ∃ wA, CA wA = h ∧ ψ wA)
    {φ : Factoring.Claim EB Context} (W : Type) (Chk : Factoring.Record EB → W → Prop)
    (hChkφ : ∀ w ξ, φ w ξ ↔ ∃ t, Chk w t)
    (Γ : Factoring.Commitment (Factoring.prefixGrowth EB) CommB) :
    Factoring.Scheme oracle () Γ.C (Claim.and (liftedClaim embed CA ψ) φ) :=
  Factoring.enduringScheme Γ (Claim.and (liftedClaim embed CA ψ) φ)
    ((CommA × P) × W) (fun w t => (embed t.1.1 ∈ w ∧ V t.1.1 t.1.2) ∧ Chk w t.2)
    (liftingChain_checker embed CA V hcomplete himageSound W Chk hChkφ)

omit [Nonempty Context] in
/-- `liftingChainScheme`'s `EnduringSound`: `φ`'s own monotonicity is the only
    further hypothesis needed, since the lift half is free (`liftedClaim_monotone`). -/
theorem liftingChainScheme_enduringSound (embed : CommA → EB)
    (CA : Record EA → CommA) {ψ : Record EA → Prop} {P : Type} (V : CommA → P → Prop)
    (hcomplete : ∀ wA, ψ wA → ∃ c, V (CA wA) c)
    (himageSound : ∀ h c, V h c → ∃ wA, CA wA = h ∧ ψ wA)
    {φ : Factoring.Claim EB Context} (hmφ : Factoring.Monotone (Factoring.prefixGrowth EB) φ)
    (W : Type) (Chk : Factoring.Record EB → W → Prop) (hChkφ : ∀ w ξ, φ w ξ ↔ ∃ t, Chk w t)
    (Γ : Factoring.Commitment (Factoring.prefixGrowth EB) CommB) :
    Factoring.EnduringSound (Factoring.prefixGrowth EB)
      (liftingChainScheme embed CA V hcomplete himageSound W Chk hChkφ Γ) :=
  Factoring.enduringScheme_enduringSound Γ (Claim.and (liftedClaim embed CA ψ) φ)
    (and_monotone (liftedClaim_monotone embed CA ψ) hmφ)
    ((CommA × P) × W) (fun w t => (embed t.1.1 ∈ w ∧ V t.1.1 t.1.2) ∧ Chk w t.2)
    (liftingChain_checker embed CA V hcomplete himageSound W Chk hChkφ)

/-- **The head's chain verified at its own last record**: results reached through a
    chain of any depth, conjoined with claims native to the last record — the
    record a final `stepAnd` hop would reach — have an enduringly sound scheme
    over that record's own commitment. One application of `liftingChainScheme`
    over `prev.verifierOf` — the chain's own iterated verifier — needs no
    further induction on the chain. -/
def LiftChain.andScheme {EA CommA EB CommB : Type} {CA : Record EA → CommA}
    {ψ : Record EA → Prop} (prev : LiftChain EA CommA CA ψ) (embed : CommA → EB)
    {φ : Claim EB Context} (W : Type) (Chk : Record EB → W → Prop)
    (hChkφ : ∀ w ξ, φ w ξ ↔ ∃ t, Chk w t) (Γ : Factoring.Commitment (prefixGrowth EB) CommB) :
    Scheme oracle () Γ.C (Monimic.Composition.Claim.and (liftedClaim embed CA ψ) φ) :=
  liftingChainScheme embed CA prev.verifierOf.V (fun wA => prev.verifierOf.complete wA ())
    (fun h c hv => let ⟨w, hw, hψ⟩ := prev.verifierOf_spec h c hv; ⟨w, hw, hψ ()⟩)
    W Chk hChkφ Γ

omit [Nonempty Context] in
/-- `LiftChain.andScheme`'s `EnduringSound`, the same way: the chain's claim, carried
    to its last record and conjoined there with that record's own claims, is
    enduringly verified by that record's own commitment. -/
theorem LiftChain.andScheme_enduringSound {EA CommA EB CommB : Type} {CA : Record EA → CommA}
    {ψ : Record EA → Prop} (prev : LiftChain EA CommA CA ψ) (embed : CommA → EB)
    {φ : Claim EB Context} (hmφ : Factoring.Monotone (prefixGrowth EB) φ) (W : Type)
    (Chk : Record EB → W → Prop) (hChkφ : ∀ w ξ, φ w ξ ↔ ∃ t, Chk w t)
    (Γ : Factoring.Commitment (prefixGrowth EB) CommB) :
    EnduringSound (prefixGrowth EB) (prev.andScheme (Context := Context) embed W Chk hChkφ Γ) :=
  liftingChainScheme_enduringSound embed CA prev.verifierOf.V
    (fun wA => prev.verifierOf.complete wA ())
    (fun h c hv => let ⟨w, hw, hψ⟩ := prev.verifierOf_spec h c hv; ⟨w, hw, hψ ()⟩)
    hmφ W Chk hChkφ Γ

/-! ## The trichotomy's snapshot construction, complete and image-sound

Unlike the rest of `CorePart`, this part is not about a lift at all: it states
two properties of `Factoring.snapshotScheme` itself, then combines them with
`liftingScheme` to show every claim that construction verifies over A lifts to
an enduringly sound claim over B. -/

variable {Comm : Type}

/-- A scheme's verifier, as the bare predicate the lifting results read. -/
def schemeVerifier {Γ : Factoring.Commitment (Factoring.prefixGrowth EB) Comm}
    {φ : Factoring.Claim EB Context} (s : Factoring.Scheme oracle () Γ.C φ) :
    Comm → s.Proof → Prop :=
  s.V

theorem snapshotScheme_complete (Γ : Factoring.Commitment (Factoring.prefixGrowth EB) Comm) (φ : Factoring.Claim EB Context)
    (hd : Factoring.Determined φ) (W : Type) (Chk : Factoring.Record EB → W → Prop)
    (hChk : ∀ w ξ, φ w ξ ↔ ∃ t, Chk w t) :
    ∀ w, Factoring.determinedProj φ hd w →
      ∃ c, (schemeVerifier (Factoring.snapshotScheme Γ φ W Chk hChk)) (Γ.C w) c := by
  intro w hw
  obtain ⟨t, ht⟩ := (hChk w _).mp hw
  exact ⟨(w, t), rfl, ht⟩

theorem snapshotScheme_imageSound (Γ : Factoring.Commitment (Factoring.prefixGrowth EB) Comm) (φ : Factoring.Claim EB Context)
    (hd : Factoring.Determined φ) (W : Type) (Chk : Factoring.Record EB → W → Prop)
    (hChk : ∀ w ξ, φ w ξ ↔ ∃ t, Chk w t) :
    ∀ h c, (schemeVerifier (Factoring.snapshotScheme Γ φ W Chk hChk)) h c →
      ∃ w, Γ.C w = h ∧ Factoring.determinedProj φ hd w := by
  rintro h ⟨w, t⟩ ⟨hC, ht⟩
  exact ⟨w, hC, (hChk w _).mpr ⟨t, ht⟩⟩

/-- Every claim the snapshot construction verifies over A lifts, through that same
    scheme, to an enduringly verifiable claim over B. A's commitment and claim range
    over their own alphabet `EA`, never forced to share B's. -/
theorem verified_lifts (embed : Comm → EB) (Γ : Factoring.Commitment (Factoring.prefixGrowth EA) Comm)
    (φ : Factoring.Claim EA Context) (hd : Factoring.Determined φ) (W : Type)
    (Chk : Factoring.Record EA → W → Prop)
    (hChk : ∀ w ξ, φ w ξ ↔ ∃ t, Chk w t) (ΓB : Factoring.Commitment (Factoring.prefixGrowth EB) CommB) :
    Factoring.EnduringSound (Factoring.prefixGrowth EB)
      (liftingScheme (EA := EA) (Context := Context) embed Γ.C
        (schemeVerifier (Factoring.snapshotScheme Γ φ W Chk hChk))
        (snapshotScheme_complete Γ φ hd W Chk hChk)
        (snapshotScheme_imageSound Γ φ hd W Chk hChk) ΓB) :=
  liftingScheme_enduringSound _ _ _ _ _ ΓB

/-- The extension proof is image-sound in its target: a proof accepted from a
    committed value names a value some record commits to. -/
def VCImageSound {E Comm : Type} (Γ : Factoring.Commitment (Factoring.prefixGrowth E) Comm) : Prop :=
  ∀ w₀ h π, Γ.VC (Γ.C w₀) h π → ∃ w, Γ.C w = h

theorem enduringScheme_imageSound_of {E Comm : Type} (Γ : Factoring.Commitment (Factoring.prefixGrowth E) Comm)
    (hΓ : VCImageSound Γ) (φ : Factoring.Claim E Context) (hd : Factoring.Determined φ)
    (hm : Factoring.Monotone (Factoring.prefixGrowth E) φ) (W : Type) (Chk : Factoring.Record E → W → Prop)
    (hChk : ∀ w ξ, φ w ξ ↔ ∃ t, Chk w t) :
    ∀ h c, (schemeVerifier (Factoring.enduringScheme Γ φ W Chk hChk)) h c →
      ∃ w, Γ.C w = h ∧ Factoring.determinedProj φ hd w := by
  rintro h ⟨w₀, t, π⟩ ⟨hchk, hvc⟩
  obtain ⟨w, rfl⟩ := hΓ w₀ _ _ hvc
  have hext : w₀ ⊑ w := Γ.sound w₀ w π hvc
  have h0 : Factoring.determinedProj φ hd w₀ := (hChk w₀ _).mpr ⟨t, hchk⟩
  refine ⟨w, rfl, ?_⟩
  exact (Factoring.determinedProj_iff hd w Classical.ofNonempty).mpr
    (hm w₀ w _ ((Factoring.determinedProj_iff hd w₀ _).mp h0) hext)

theorem vcImageSound_of_enduringScheme_imageSound {E Comm : Type}
    (Γ : Factoring.Commitment (Factoring.prefixGrowth E) Comm)
    (h : ∀ h c, (schemeVerifier (Factoring.enduringScheme Γ (fun _ (_ : Context) => True)
        Unit (fun _ _ => True)
        (fun _ _ => ⟨fun _ => ⟨(), trivial⟩, fun _ => trivial⟩))) h c →
      ∃ w, Γ.C w = h ∧ Factoring.determinedProj (Context := Context) (fun _ _ => True)
        (fun _ _ _ => Iff.rfl) w) :
    VCImageSound Γ := by
  intro w₀ hh π hvc
  obtain ⟨w, hw, _⟩ := h hh (w₀, (), π) ⟨trivial, hvc⟩
  exact ⟨w, hw⟩

/-- The characterization: the enduring construction's verifier is image-sound for
    every monotone determined claim exactly when the extension proof is image-sound
    from committed values. -/
theorem enduringScheme_imageSound_iff {E Comm : Type} (Γ : Factoring.Commitment (Factoring.prefixGrowth E) Comm) :
    VCImageSound Γ ↔
      ∀ (φ : Factoring.Claim E Context) (hd : Factoring.Determined φ), Factoring.Monotone (Factoring.prefixGrowth E) φ →
        ∀ (W : Type) (Chk : Factoring.Record E → W → Prop)
          (hChk : ∀ w ξ, φ w ξ ↔ ∃ t, Chk w t),
        ∀ h c, (schemeVerifier (Factoring.enduringScheme Γ φ W Chk hChk)) h c →
          ∃ w, Γ.C w = h ∧ Factoring.determinedProj φ hd w :=
  ⟨fun hΓ φ hd hm W Chk hChk => enduringScheme_imageSound_of Γ hΓ φ hd hm W Chk hChk,
   fun h => vcImageSound_of_enduringScheme_imageSound Γ
     (h _ _ (fun _ _ _ hx _ => hx) Unit _ _)⟩

omit [Nonempty Context] in
/-- The enduring construction's verifier is NOT image-sound in general: `VC`
    soundness says nothing at values outside the commitment's image. The
    characterization above names exactly what closes this gap; this is the
    demonstration that the gap is not automatically closed. -/
theorem enduringScheme_not_imageSound :
    ∃ (Γ : Factoring.Commitment (Factoring.prefixGrowth EB) (Option (Factoring.Record EB)))
      (hChk : ∀ (_ : Factoring.Record EB) (_ : Context), True ↔ ∃ _t : Unit, True),
      ∃ c, (schemeVerifier (Factoring.enduringScheme Γ (fun _ _ => True)
          Unit (fun _ _ => True) hChk)) none c ∧ ¬ ∃ w, Γ.C w = none := by
  let Γ : Factoring.Commitment (Factoring.prefixGrowth EB) (Option (Factoring.Record EB)) :=
    { C := some
      VCProof := Unit
      VC := fun h₀ h _ => h = none ∨ ∃ w₀ w, h₀ = some w₀ ∧ h = some w ∧ Factoring.Ext w₀ w
      sound := by
        rintro w₀ w _ (h | ⟨a, b, h0, hh, hab⟩)
        · exact absurd h (Option.some_ne_none w)
        · obtain rfl := Option.some.inj h0
          obtain rfl := Option.some.inj hh
          exact hab
      complete := fun w₀ w hext => ⟨(), Or.inr ⟨w₀, w, rfl, rfl, hext⟩⟩ }
  refine ⟨Γ, fun _ _ => ⟨fun _ => ⟨(), trivial⟩, fun _ => trivial⟩, ([], (), ()),
    ⟨trivial, Or.inl rfl⟩, ?_⟩
  rintro ⟨w, hw⟩; simp [Γ] at hw

end CorePart

end Transport
