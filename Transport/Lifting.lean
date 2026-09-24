import Transport.Transport
import Core.Endurance
import Witness.Composition

/-!
# Lifting — a claim settled in one record, read in another

A claim `ψ` settled over one record's alphabet (A) is read, checked, and enduringly
verified in a second record's alphabet (B) through A's verifier alone — B never
interprets A's claim language, only a recorded commitment and A's verdict on it.

Namespace `Trichotomy.Transport`, same as `Transport.Transport`: the lift is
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
into B, its free determination and monotonicity, a bare `Verifier` over A's
commitments, and `ReadsLift` — the characterization of when a verifier over A's
commitments reads the lift, stated as an iff naming only B's record, the carrier
entry, and the verifier (never `CA`, an A record, or `ψ` — a bare `HasChecker`
would be vacuous at this stratum, `EonEalm.hasChecker_trivial`). `readsLift_of`/
`forced_of_readsLift` give both directions; `imageSound_not_implied` and
`readsLift_nonvacuous` bound the characterization; `Carries` and
`lift_iff_exists_carries` exhibit the lift itself as an existential image; and
the Boolean lemmas and the chain of four results settled in A and three claims
native to B (`chain_reads`/`chain_monotone`) show ∧ lifts conditionally and ¬
does not lift at all.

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
and a verifier `S` reading A's claim, `liftedVerifier` builds a verifier over
`CommB` whose certificate carries a B record, an A commitment, and an
`S`-certificate. `liftedVerifier_complete`/`liftedVerifier_imageSound` show
completeness and image soundness both **survive a further lift**: a verifier one
hop away is exactly as complete and image-sound as the one it wraps.
`liftedAndVerifier` builds the analogous verifier for a hop that also conjoins a
claim `φ` native to B, its certificate carrying an extra witness for `φ`'s own
explicit checker `Chk`; `liftedAndVerifier_complete`/`liftedAndVerifier_imageSound`
show the same survival for that conjoined claim. `readsLift_lifted` feeds the
pure-lift pair straight back into `readsLift_of` to read the *twice*-lifted claim
from a third alphabet: one further lift past the first, stated here for three
records. The preservation lemmas make no assumption about how many times a
verifier has already been lifted, so a fourth alphabet and beyond follow the
same way, by re-instantiating them again — and `LiftChain` mechanizes exactly
that, at any finite depth: an inductive sequence of hops from a base claim with
a complete, image-sound verifier, where each hop either lifts alone (`step`) or
conjoins a claim native to the new record with its own explicit checker
(`stepAnd`). `LiftChain.verifierOf` names the verifier this construction
actually produces — `liftedVerifier` for a `step`, `liftedAndVerifier` for a
`stepAnd`, each applied to the previous depth's verifier, visible in the
statement rather than asserted to exist — and `LiftChain.verifierOf_spec`
proves it complete and image-sound for the claim the chain reaches, by
induction from the base verifier through `liftedVerifier` or `liftedAndVerifier`
at each step. `LiftChain.scheme` packages `ch.verifierOf` and `verifierOf_spec`
as one `liftingScheme` application into any further Core commitment, and
`LiftChain.scheme_enduringSound` gives its `EnduringSound`: at any depth the
scheme is the lifting scheme over the iterated verifier, with no second
induction once the verifier is explicit — `stepAnd` hops included, since
neither declaration inspects which constructor built `ch.verifierOf`.
**Both schemes verify one hop past the chain they are given:**
`LiftChain.andScheme` instead packages `prev.verifierOf` through
`liftingChainScheme`, conjoining a native Core claim `φ` at that record — the
record a final `stepAnd` hop would reach, which is the sense in which the
chain is verified "at its own last record" — and
`LiftChain.andScheme_enduringSound` gives its `EnduringSound` the same way —
again one application, at any depth, no second induction.

`section CorePart` (B's alphabet generic, `EB`, rather than fixed to one axiomatized
type — `Core`'s own `Record`/`Claim`/`Determined`/`Monotone`/`Scheme` are used
directly, since they are generic now too, so every Core theorem applies to B's
claims with no translation and no bridge lemma is needed):
`liftingScheme` — the lift packaged as a genuine `enduringScheme` over any Core
commitment `Γ`, with an explicit witness type (`CommA × S.Proof`) and checker
naming only `embed` and `S.V` (`liftingScheme_V_iff` exhibits it: never `CA`, an
A record, or `ψ`), and its `EnduringSound`. `liftingChainScheme` — the lift
conjoined, at scheme level, with a native Core claim `φ` carrying its own explicit
checker, again with an explicit paired witness and its `EnduringSound`.
`forced_at_snapshot_scheme_level` gives necessity at that level for the
commitment-equality form: a verifier whose certificate carries a B record, an
A commitment and an A certificate, accepted when that record commits to the
same value as B's record (`Γ.C c.1 = Γ.C w`) and carries the A commitment
that `S` accepts. `forced_at_enduring_scheme_level` gives the same necessity
for `liftingScheme`'s own extension-proof form: a certificate carrying a B
record, an A commitment with its certificate, and an extension proof,
accepted on an extension proof from that record to B's and carries the A
commitment that `S` accepts. Both reduce to `forced_of_readsLift`.

**The trichotomy's own snapshot construction is complete and image-sound.**
`schemeVerifier` packages any Core `Scheme` as a bare `Verifier`;
`snapshotScheme_complete` and `snapshotScheme_imageSound` show
`EonEalm.snapshotScheme`'s own verifier is complete and image-sound for any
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
manufactured. Non-vacuity is witnessed at the generic level by
`readsLift_nonvacuous`; `Checks.lean` separately instantiates
`readsLift_of`/`liftingScheme_enduringSound` at concrete alphabets with a
genuine, non-constant verifier — the concrete witness this module's own
generic result does not restate.

No multi-step scheme composition is needed for a chain of any mix of `step`
and `stepAnd` hops. `LiftChain.scheme` verifies the chain's final claim
lifted into a *further* record's commitment, reaching every depth in one
application once `ch.verifierOf` is explicit — through `liftingScheme` alone,
with no native claim conjoined. A scheme for the chain's claim conjoined, at
that same further record, with a native Core claim is `LiftChain.andScheme`:
one application of `liftingChainScheme` over `prev.verifierOf`, the
already-iterated verifier, again needing no second induction — the record
that application reaches is the one a final `stepAnd` hop would reach, which
is the sense in which the chain is verified *at its own last record*. What
neither declaration shows is `liftingChainScheme` itself iterated — chained
applications of it, each feeding one into the next — since `LiftChain.andScheme`
applies it exactly once. A `LiftChain.stepAnd` hop conjoins at the plainer
`Verifier`/`Chk` level of `liftedAndVerifier` instead, one hop at a time,
wrapped into a Core scheme only afterward, by whichever of the two schemes
above the whole chain's verifier is finally packaged through.

`liftC` reads φ at the same context `ξ` as B's claim, since both alphabets
share the one ambient `Context` parameter. A claim whose A-side context differs from B's is not
addressed. The bare `lift` behind every Boolean, chain, and verifier result
above still takes no context argument, and none of those results is restated
for `liftC`. `LiftChain.stepAnd`'s native claims are likewise bare record
predicates `Record EB → Prop`, like `lift` itself, never `Claim EB Context` —
the context limit above covers them too.
-/

namespace Trichotomy.Transport

open EonEalm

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
    Determined (fun wB (_ : Context) => lift embed CA ψ wB) := fun _ _ _ => Iff.rfl

omit [Nonempty Context] in
/-- Monotonicity of the lift is free: no hypothesis on ψ. -/
theorem lift_monotone (embed : CommA → EB) (CA : Record EA → CommA) (ψ) :
    Monotone (fun wB (_ : Context) => lift embed CA ψ wB) := by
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

/-- A verifier over all of `CommA`, no soundness clause bundled. -/
structure Verifier (CommA : Type) where
  Proof : Type
  V : CommA → Proof → Prop

/-- B reads the lift through A's verifier. The right-hand side names B's record,
    `embed`, and `V` only — never `CA`, an A record, or ψ. This iff is the content;
    a bare `HasChecker` would be vacuous, since it holds of every predicate at this
    stratum (`hasChecker_trivial`, Core/Corollaries.lean:42). -/
def ReadsLift (embed : CommA → EB) (CA : Record EA → CommA) (ψ : Record EA → Prop)
    (S : Verifier CommA) : Prop :=
  ∀ wB, lift embed CA ψ wB ↔ ∃ h c, embed h ∈ wB ∧ S.V h c

/-- **The lift, sufficiency.** Complete and image-sound ⟹ the verifier reads the lift. -/
theorem readsLift_of (embed : CommA → EB) (CA : Record EA → CommA) {ψ : Record EA → Prop}
    (S : Verifier CommA)
    (complete : ∀ wA, ψ wA → ∃ c, S.V (CA wA) c)
    (imageSound : ∀ h c, S.V h c → ∃ wA, CA wA = h ∧ ψ wA) :
    ReadsLift embed CA ψ S := by
  intro wB; constructor
  · rintro ⟨h, hm, wA, rfl, hψ⟩
    obtain ⟨c, hc⟩ := complete wA hψ
    exact ⟨CA wA, c, hm, hc⟩
  · rintro ⟨h, c, hm, hv⟩
    exact ⟨h, hm, imageSound h c hv⟩

/-- **The lift, necessity.** If B's carrier entry is injective, a verifier that
    reads the lift is complete and image-sound. Neither clause is a modeling choice. -/
theorem forced_of_readsLift (embed : CommA → EB) (hinj : ∀ h h', embed h = embed h' → h = h')
    (CA : Record EA → CommA) {ψ : Record EA → Prop} (S : Verifier CommA)
    (hr : ReadsLift embed CA ψ S) :
    (∀ wA, ψ wA → ∃ c, S.V (CA wA) c) ∧ (∀ h c, S.V h c → ∃ wA, CA wA = h ∧ ψ wA) := by
  constructor
  · intro wA hψ
    obtain ⟨h, c, hm, hv⟩ := (hr [embed (CA wA)]).mp ⟨CA wA, by simp, wA, rfl, hψ⟩
    have : h = CA wA := hinj _ _ (by simpa using hm)
    exact ⟨c, this ▸ hv⟩
  · intro h c hv
    obtain ⟨h', hm, wA, hc, hψ⟩ := (hr [embed h]).mpr ⟨h, c, by simp, hv⟩
    have : h' = h := hinj _ _ (by simpa using hm)
    exact ⟨wA, hc.trans this, hψ⟩

/-- Plain soundness (over genuine commitments only) does not give image soundness. -/
theorem imageSound_not_implied :
    ∃ (CA : Record Unit → Option (Record Unit)) (V : Option (Record Unit) → Unit → Prop)
      (ψ : Record Unit → Prop),
      (∀ w c, V (CA w) c → ψ w) ∧ V none () ∧ ¬ ∃ w, CA w = none ∧ ψ w :=
  ⟨some, fun h _ => h = none, fun _ => False,
   fun w _ hv => by simp at hv, rfl, fun ⟨w, hw, _⟩ => by simp at hw⟩

/-- Non-vacuity: a verifier that reads the lift exists (identity commitment). -/
theorem readsLift_nonvacuous (embed : Record EA → EB) (ψ : Record EA → Prop) :
    ∃ S : Verifier (Record EA), ReadsLift embed id ψ S :=
  ⟨⟨Unit, fun h _ => ψ h⟩, readsLift_of embed id _
    (fun _ hψ => ⟨(), hψ⟩) (fun h _ hv => ⟨h, rfl, hv⟩)⟩

/-! ## The Boolean structure, and four lifted A-results alongside three B-claims -/

/-- **Four results settled in A, three claims native to B**: ψ₁..ψ₄ settled in A,
    φ₁..φ₃ native to B. Over B the composite is exactly "A's verifier accepts some
    recorded commitment for the four, and B's three hold". This is the same
    four-into-three shape `LiftChain.stepAnd` carries at the verifier level, at
    any depth, with the native claims given an explicit checker and each hop
    committed by `CB` — `chain_reads` states it instead at the reading level, for
    one hop, with bare native claims and no checker; neither instantiates the
    other. -/
theorem chain_reads (embed : CommA → EB) (CA : Record EA → CommA)
    {ψ₁ ψ₂ ψ₃ ψ₄ : Record EA → Prop} {φ₁ φ₂ φ₃ : Record EB → Prop} (S : Verifier CommA)
    (hr : ReadsLift embed CA (fun w => ψ₁ w ∧ ψ₂ w ∧ ψ₃ w ∧ ψ₄ w) S) (wB : Record EB) :
    (lift embed CA (fun w => ψ₁ w ∧ ψ₂ w ∧ ψ₃ w ∧ ψ₄ w) wB ∧ φ₁ wB ∧ φ₂ wB ∧ φ₃ wB) ↔
      ((∃ h c, embed h ∈ wB ∧ S.V h c) ∧ φ₁ wB ∧ φ₂ wB ∧ φ₃ wB) := by
  rw [hr wB]

omit [Nonempty Context] in
/-- The chain is monotone in B whenever B's own part is: A's part is never the obstacle. -/
theorem chain_monotone (embed : CommA → EB) (CA : Record EA → CommA) (ψ : Record EA → Prop)
    {φ : Claim EB Context} (hφ : Monotone φ) :
    Monotone (fun wB ξ => lift embed CA ψ wB ∧ φ wB ξ) :=
  fun wB wB' ξ ⟨hl, hp⟩ hext =>
    ⟨lift_monotone embed CA ψ wB wB' ξ hl hext, hφ wB wB' ξ hp hext⟩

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
      ¬ Monotone (fun (wB : Record (Record Unit)) (_ : Context) => ¬ lift embed id ψ wB) := by
  refine ⟨id, fun _ => True, fun hm => ?_⟩
  have := hm [] [[]] (Classical.ofNonempty) (fun ⟨_, hm, _⟩ => by simp at hm) ⟨[[]], rfl⟩
  exact this ⟨[], by simp, [], rfl, trivial⟩

/-! ## Chains compose -/

variable {CommB : Type}

/-- The verifier over `CommB` for a further-lifted claim: a certificate carries a B
    record, an A commitment, and an `S`-certificate for it; acceptance checks the B
    record's commitment and that the record actually carries the lifted A
    commitment. No injectivity of `CB` is needed anywhere below. -/
def liftedVerifier (embed : CommA → EB) (CB : Record EB → CommB) (S : Verifier CommA) :
    Verifier CommB where
  Proof := Record EB × CommA × S.Proof
  V := fun hB c => CB c.1 = hB ∧ embed c.2.1 ∈ c.1 ∧ S.V c.2.1 c.2.2

/-- Completeness survives a further lift. -/
theorem liftedVerifier_complete (embed : CommA → EB) (CA : Record EA → CommA)
    (CB : Record EB → CommB) {ψ : Record EA → Prop} (S : Verifier CommA)
    (hcomplete : ∀ wA, ψ wA → ∃ c, S.V (CA wA) c) :
    ∀ wB, lift embed CA ψ wB → ∃ c, (liftedVerifier embed CB S).V (CB wB) c := by
  rintro wB ⟨h, hm, wA, rfl, hψ⟩
  obtain ⟨cS, hcS⟩ := hcomplete wA hψ
  exact ⟨(wB, CA wA, cS), rfl, hm, hcS⟩

/-- Image soundness survives a further lift. -/
theorem liftedVerifier_imageSound (embed : CommA → EB) (CA : Record EA → CommA)
    (CB : Record EB → CommB) {ψ : Record EA → Prop} (S : Verifier CommA)
    (himageSound : ∀ h c, S.V h c → ∃ wA, CA wA = h ∧ ψ wA) :
    ∀ hB c, (liftedVerifier embed CB S).V hB c → ∃ wB, CB wB = hB ∧ lift embed CA ψ wB := by
  rintro hB ⟨wB, h, cS⟩ ⟨hcb, hm, hv⟩
  obtain ⟨wA, hca, hψ⟩ := himageSound h cS hv
  exact ⟨wB, hcb, h, hm, wA, hca, hψ⟩

/-- **The three-record theorem.** A C record carrying B commitments reads the
    twice-lifted A-claim through the lifted verifier: image soundness is
    *preserved* under a further lift (the two lemmas above). This is one further
    lift past the first, stated here for three records; `LiftChain.verifierOf`
    below mechanizes a fourth alphabet and beyond, iterating `liftedVerifier`
    once per step of a chain of any finite depth, with `verifierOf_spec`
    proving the iterated verifier complete and image-sound by re-instantiating
    the two lemmas above at each step. -/
theorem readsLift_lifted {EC : Type} (embed : CommA → EB) (CA : Record EA → CommA)
    (CB : Record EB → CommB) {ψ : Record EA → Prop} (S : Verifier CommA)
    (hcomplete : ∀ wA, ψ wA → ∃ c, S.V (CA wA) c)
    (himageSound : ∀ h c, S.V h c → ∃ wA, CA wA = h ∧ ψ wA) (embed' : CommB → EC) :
    ReadsLift embed' CB (lift embed CA ψ) (liftedVerifier embed CB S) :=
  readsLift_of embed' CB (liftedVerifier embed CB S)
    (liftedVerifier_complete embed CA CB S hcomplete)
    (liftedVerifier_imageSound embed CA CB S himageSound)

/-- The verifier over `CommB` for `lift ψ ∧ φ`: A's verifier through the carried
    commitment, exactly as `liftedVerifier`, plus φ's own explicit checker `Chk`
    on the certificate's B record. -/
def liftedAndVerifier (embed : CommA → EB) (CB : Record EB → CommB) (S : Verifier CommA)
    (W : Type) (Chk : Record EB → W → Prop) : Verifier CommB where
  Proof := Record EB × CommA × S.Proof × W
  V := fun hB c => CB c.1 = hB ∧ embed c.2.1 ∈ c.1 ∧ S.V c.2.1 c.2.2.1 ∧ Chk c.1 c.2.2.2

/-- Completeness survives a further lift conjoined with a native claim carrying
    its own explicit checker. -/
theorem liftedAndVerifier_complete (embed : CommA → EB) (CA : Record EA → CommA)
    (CB : Record EB → CommB) {ψ : Record EA → Prop} (S : Verifier CommA)
    (hcomplete : ∀ wA, ψ wA → ∃ c, S.V (CA wA) c) {φ : Record EB → Prop} (W : Type)
    (Chk : Record EB → W → Prop) (hφ : ∀ w, φ w ↔ ∃ t, Chk w t) :
    ∀ wB, (lift embed CA ψ wB ∧ φ wB) → ∃ c, (liftedAndVerifier embed CB S W Chk).V (CB wB) c := by
  rintro wB ⟨⟨h, hm, wA, rfl, hψ⟩, hφw⟩
  obtain ⟨cS, hcS⟩ := hcomplete wA hψ
  obtain ⟨t, ht⟩ := (hφ wB).mp hφw
  exact ⟨(wB, CA wA, cS, t), rfl, hm, hcS, ht⟩

/-- Image soundness survives a further lift conjoined with a native claim
    carrying its own explicit checker. -/
theorem liftedAndVerifier_imageSound (embed : CommA → EB) (CA : Record EA → CommA)
    (CB : Record EB → CommB) {ψ : Record EA → Prop} (S : Verifier CommA)
    (himageSound : ∀ h c, S.V h c → ∃ wA, CA wA = h ∧ ψ wA) {φ : Record EB → Prop} (W : Type)
    (Chk : Record EB → W → Prop) (hφ : ∀ w, φ w ↔ ∃ t, Chk w t) :
    ∀ hB c, (liftedAndVerifier embed CB S W Chk).V hB c →
      ∃ wB, CB wB = hB ∧ (lift embed CA ψ wB ∧ φ wB) := by
  rintro hB ⟨wB, h, cS, t⟩ ⟨hcb, hm, hv, ht⟩
  obtain ⟨wA, hca, hψ⟩ := himageSound h cS hv
  exact ⟨wB, hcb, ⟨h, hm, wA, hca, hψ⟩, (hφ wB).mpr ⟨t, ht⟩⟩

/-- A claim reachable by finitely many hops from a claim with a complete,
    image-sound verifier, carried with the commitment each record uses. Each
    hop either lifts alone (`step`) or conjoins a claim native to the new
    record with its own explicit checker (`stepAnd`). -/
inductive LiftChain : (E : Type) → (Comm : Type) → (Record E → Comm) → (Record E → Prop) → Type 1
  | base {E Comm : Type} (C : Record E → Comm) (ψ : Record E → Prop) (S : Verifier Comm)
      (complete : ∀ w, ψ w → ∃ c, S.V (C w) c)
      (imageSound : ∀ h c, S.V h c → ∃ w, C w = h ∧ ψ w) : LiftChain E Comm C ψ
  | step {EA CommA EB CommB : Type} {CA : Record EA → CommA} {ψ : Record EA → Prop}
      (prev : LiftChain EA CommA CA ψ) (embed : CommA → EB) (CB : Record EB → CommB) :
      LiftChain EB CommB CB (lift embed CA ψ)
  | stepAnd {EA CommA EB CommB : Type} {CA : Record EA → CommA} {ψ : Record EA → Prop}
      (prev : LiftChain EA CommA CA ψ) (embed : CommA → EB) (CB : Record EB → CommB)
      (φ : Record EB → Prop) (W : Type) (Chk : Record EB → W → Prop)
      (hφ : ∀ w, φ w ↔ ∃ t, Chk w t) :
      LiftChain EB CommB CB (fun w => lift embed CA ψ w ∧ φ w)

/-- The verifier at any depth: structural recursion over the chain — `base`
    gives the base verifier, `step` gives `liftedVerifier` applied to the
    previous depth's verifier, `stepAnd` gives `liftedAndVerifier` applied to
    it and the hop's own checker — so the construction is visible in the
    statement, not merely asserted to exist. -/
def LiftChain.verifierOf : ∀ {E Comm : Type} {C : Record E → Comm} {ψ : Record E → Prop},
    LiftChain E Comm C ψ → Verifier Comm
  | _, _, _, _, .base _ _ S _ _ => S
  | _, _, _, _, .step prev embed CB => liftedVerifier embed CB prev.verifierOf
  | _, _, _, _, .stepAnd prev embed CB _ W Chk _ => liftedAndVerifier embed CB prev.verifierOf W Chk

/-- The step case computes to `liftedVerifier` applied to the previous depth's
    verifier — `rfl`, so `verifierOf`'s recursive shape is checked, not just
    described. -/
theorem LiftChain.verifierOf_step {EA CommA EB CommB : Type} {CA : Record EA → CommA}
    {ψ : Record EA → Prop} (prev : LiftChain EA CommA CA ψ) (embed : CommA → EB)
    (CB : Record EB → CommB) :
    (LiftChain.step prev embed CB).verifierOf = liftedVerifier embed CB prev.verifierOf := rfl

/-- The stepAnd case computes to `liftedAndVerifier` applied to the previous
    depth's verifier — `rfl`, so this case of `verifierOf`'s recursive shape
    is checked too, not just described. -/
theorem LiftChain.verifierOf_stepAnd {EA CommA EB CommB : Type} {CA : Record EA → CommA}
    {ψ : Record EA → Prop} (prev : LiftChain EA CommA CA ψ) (embed : CommA → EB)
    (CB : Record EB → CommB) (φ : Record EB → Prop) (W : Type) (Chk : Record EB → W → Prop)
    (hφ : ∀ w, φ w ↔ ∃ t, Chk w t) :
    (LiftChain.stepAnd prev embed CB φ W Chk hφ).verifierOf =
      liftedAndVerifier embed CB prev.verifierOf W Chk := rfl

/-- Every claim a `LiftChain` reaches, at any finite depth, has `verifierOf`
    — the explicit iterated verifier itself, never merely its existence —
    complete and image-sound for it. Proved by induction on the chain, from
    the base verifier through `liftedVerifier` at each `step` and
    `liftedAndVerifier` at each `stepAnd`. -/
theorem LiftChain.verifierOf_spec :
    ∀ {E Comm : Type} {C : Record E → Comm} {ψ : Record E → Prop} (ch : LiftChain E Comm C ψ),
      (∀ w, ψ w → ∃ c, ch.verifierOf.V (C w) c) ∧
        (∀ h c, ch.verifierOf.V h c → ∃ w, C w = h ∧ ψ w)
  | _, _, _, _, .base _ _ _ hc hi => ⟨hc, hi⟩
  | _, _, _, _, .step prev embed CB =>
      ⟨liftedVerifier_complete embed _ CB prev.verifierOf prev.verifierOf_spec.1,
        liftedVerifier_imageSound embed _ CB prev.verifierOf prev.verifierOf_spec.2⟩
  | _, _, _, _, .stepAnd prev embed CB _ W Chk hφ =>
      ⟨liftedAndVerifier_complete embed _ CB prev.verifierOf prev.verifierOf_spec.1 W Chk hφ,
        liftedAndVerifier_imageSound embed _ CB prev.verifierOf prev.verifierOf_spec.2 W Chk hφ⟩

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
    Determined (liftC embed CA φ) ↔ Determined φ := by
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
    Monotone (liftC embed CA φ) := by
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
    (ψ : Record EA → Prop) : EonEalm.Claim EB Context := fun w _ => lift embed CA ψ w

omit [Nonempty Context] in
theorem liftedClaim_determined (embed : CommA → EB) (CA : Record EA → CommA)
    (ψ : Record EA → Prop) :
    EonEalm.Determined (liftedClaim (Context := Context) embed CA ψ) :=
  lift_determined embed CA ψ

omit [Nonempty Context] in
theorem liftedClaim_monotone (embed : CommA → EB) (CA : Record EA → CommA)
    (ψ : Record EA → Prop) :
    EonEalm.Monotone (liftedClaim (Context := Context) embed CA ψ) :=
  lift_monotone embed CA ψ

/-- The explicit checker `hnp` `enduringScheme` needs, curried out of `ReadsLift` at
    `readsLift_of`'s own hypotheses — no existential `HasChecker` anywhere. -/
theorem liftedClaim_hnp (embed : CommA → EB) (CA : Record EA → CommA)
    {ψ : Record EA → Prop} (S : Verifier CommA)
    (hcomplete : ∀ wA, ψ wA → ∃ c, S.V (CA wA) c)
    (himageSound : ∀ h c, S.V h c → ∃ wA, CA wA = h ∧ ψ wA) (w : EonEalm.Record EB) :
    EonEalm.determinedProj (liftedClaim (Context := Context) embed CA ψ)
        (liftedClaim_determined embed CA ψ) w ↔
      ∃ t : CommA × S.Proof, embed t.1 ∈ w ∧ S.V t.1 t.2 := by
  have hreads := readsLift_of embed CA S hcomplete himageSound
  show lift embed CA ψ w ↔ ∃ t : CommA × S.Proof, embed t.1 ∈ w ∧ S.V t.1 t.2
  rw [hreads w]
  constructor
  · rintro ⟨h, c, hm, hv⟩
    exact ⟨(h, c), hm, hv⟩
  · rintro ⟨⟨h, c⟩, hm, hv⟩
    exact ⟨h, c, hm, hv⟩

/-- **The lift as a Core enduring scheme.** Explicit witness `CommA × S.Proof`,
    explicit checker `embed t.1 ∈ w ∧ S.V t.1 t.2` — see `liftingScheme_V_iff` for
    what its verifier actually names. -/
def liftingScheme (embed : CommA → EB) (CA : Record EA → CommA)
    {ψ : Record EA → Prop} (S : Verifier CommA)
    (hcomplete : ∀ wA, ψ wA → ∃ c, S.V (CA wA) c)
    (himageSound : ∀ h c, S.V h c → ∃ wA, CA wA = h ∧ ψ wA)
    (Γ : EonEalm.Commitment EB CommB) :
    EonEalm.Scheme Γ (liftedClaim (Context := Context) embed CA ψ) :=
  EonEalm.enduringScheme Γ (liftedClaim embed CA ψ) (liftedClaim_determined embed CA ψ)
    (CommA × S.Proof) (fun w t => embed t.1 ∈ w ∧ S.V t.1 t.2)
    (liftedClaim_hnp embed CA S hcomplete himageSound)

theorem liftingScheme_enduringSound (embed : CommA → EB) (CA : Record EA → CommA)
    {ψ : Record EA → Prop} (S : Verifier CommA)
    (hcomplete : ∀ wA, ψ wA → ∃ c, S.V (CA wA) c)
    (himageSound : ∀ h c, S.V h c → ∃ wA, CA wA = h ∧ ψ wA)
    (Γ : EonEalm.Commitment EB CommB) :
    EonEalm.EnduringSound (liftingScheme (Context := Context) embed CA S hcomplete himageSound Γ) :=
  EonEalm.enduringScheme_enduringSound Γ (liftedClaim embed CA ψ)
    (liftedClaim_determined embed CA ψ) (liftedClaim_monotone embed CA ψ)
    (CommA × S.Proof) (fun w t => embed t.1 ∈ w ∧ S.V t.1 t.2)
    (liftedClaim_hnp embed CA S hcomplete himageSound)

/-- `liftingScheme`'s verifier, exhibited: it names only `embed`, `S.V`, and `Γ`
    (through `Γ.C`/`Γ.VC`) — never `CA`, an A record, or `ψ`. -/
theorem liftingScheme_V_iff (embed : CommA → EB) (CA : Record EA → CommA)
    {ψ : Record EA → Prop} (S : Verifier CommA)
    (hcomplete : ∀ wA, ψ wA → ∃ c, S.V (CA wA) c)
    (himageSound : ∀ h c, S.V h c → ∃ wA, CA wA = h ∧ ψ wA)
    (Γ : EonEalm.Commitment EB CommB) (h : CommB)
    (c : EonEalm.Record EB × (CommA × S.Proof) × Γ.VCProof) :
    (liftingScheme (Context := Context) embed CA S hcomplete himageSound Γ).V h c ↔
      (embed c.2.1.1 ∈ c.1 ∧ S.V c.2.1.1 c.2.1.2) ∧ Γ.VC (Γ.C c.1) h c.2.2 := Iff.rfl

/-- **The chain's own scheme, at any depth.** `verifierOf`/`verifierOf_spec`
    already name the explicit iterated verifier, so packaging it through
    `liftingScheme` needs no further induction on the chain: one application
    reaches every depth. At any depth the scheme is the lifting scheme over
    the iterated base verifier. -/
def LiftChain.scheme {E Comm : Type} {C : Record E → Comm} {ψ : Record E → Prop}
    (ch : LiftChain E Comm C ψ) (embed : Comm → EB) (Γ : EonEalm.Commitment EB CommB) :
    EonEalm.Scheme Γ (liftedClaim (Context := Context) embed C ψ) :=
  liftingScheme (Context := Context) embed C ch.verifierOf ch.verifierOf_spec.1
    ch.verifierOf_spec.2 Γ

/-- `LiftChain.scheme`'s `EnduringSound`, the same way. -/
theorem LiftChain.scheme_enduringSound {E Comm : Type} {C : Record E → Comm}
    {ψ : Record E → Prop} (ch : LiftChain E Comm C ψ) (embed : Comm → EB)
    (Γ : EonEalm.Commitment EB CommB) :
    EonEalm.EnduringSound (ch.scheme (Context := Context) embed Γ) :=
  liftingScheme_enduringSound (Context := Context) embed C ch.verifierOf ch.verifierOf_spec.1
    ch.verifierOf_spec.2 Γ

/-- **Necessity at the snapshot scheme level.** A verifier whose certificate
    carries a B record, an A commitment, and an A certificate — accepted when
    that record commits to the same value as B's record (`Γ.C c.1 = Γ.C w`)
    and carries the A commitment that `S` accepts — that is complete and
    sound for the lifted claim over genuine commitments forces A's own
    verifier complete and image-sound. This is the commitment-equality form,
    not `liftingScheme`'s extension-proof form, which
    `forced_at_enduring_scheme_level` gives instead. Γ's binding identifies
    the certificate's B record with the committed one, which reduces the
    scheme level to `forced_of_readsLift`. -/
theorem forced_at_snapshot_scheme_level (embed : CommA → EB)
    (hinj : ∀ h h', embed h = embed h' → h = h') (CA : Record EA → CommA)
    {ψ : Record EA → Prop} (S : Verifier CommA) (Γ : EonEalm.Commitment EB CommB)
    (hcomplete : ∀ w, lift embed CA ψ w →
      ∃ c : EonEalm.Record EB × CommA × S.Proof,
        Γ.C c.1 = Γ.C w ∧ embed c.2.1 ∈ c.1 ∧ S.V c.2.1 c.2.2)
    (hsound : ∀ (w : EonEalm.Record EB) (c : EonEalm.Record EB × CommA × S.Proof),
        Γ.C c.1 = Γ.C w ∧ embed c.2.1 ∈ c.1 ∧ S.V c.2.1 c.2.2 → lift embed CA ψ w) :
    (∀ wA, ψ wA → ∃ c, S.V (CA wA) c) ∧ (∀ h c, S.V h c → ∃ wA, CA wA = h ∧ ψ wA) := by
  apply forced_of_readsLift embed hinj CA S
  intro w
  constructor
  · intro hl
    obtain ⟨⟨w', h, c⟩, hC, hm, hv⟩ := hcomplete w hl
    have : w' = w := Γ.binding _ _ hC
    subst this
    exact ⟨h, c, hm, hv⟩
  · rintro ⟨h, c, hm, hv⟩
    exact hsound w (w, h, c) ⟨rfl, hm, hv⟩

/-- **Necessity at the enduring scheme level.** A verifier whose certificate
    takes `liftingScheme`'s own form — a B record, an A commitment with its
    certificate, and an extension proof — accepted on an extension proof from
    that record to B's and carries the A commitment that `S` accepts, that is
    complete and sound for the lifted claim over genuine commitments forces
    A's own verifier complete and image-sound. `Γ.soundness` puts the carried
    A commitment inside B's record, and `Γ.completeness` at reflexivity
    supplies the proof in the other direction, which reduces it to
    `forced_of_readsLift`. -/
theorem forced_at_enduring_scheme_level (embed : CommA → EB)
    (hinj : ∀ h h', embed h = embed h' → h = h') (CA : Record EA → CommA)
    {ψ : Record EA → Prop} (S : Verifier CommA) (Γ : EonEalm.Commitment EB CommB)
    (hcomplete : ∀ w, lift embed CA ψ w →
      ∃ c : EonEalm.Record EB × (CommA × S.Proof) × Γ.VCProof,
        (embed c.2.1.1 ∈ c.1 ∧ S.V c.2.1.1 c.2.1.2) ∧ Γ.VC (Γ.C c.1) (Γ.C w) c.2.2)
    (hsound : ∀ (w : EonEalm.Record EB) (c : EonEalm.Record EB × (CommA × S.Proof) × Γ.VCProof),
        (embed c.2.1.1 ∈ c.1 ∧ S.V c.2.1.1 c.2.1.2) ∧ Γ.VC (Γ.C c.1) (Γ.C w) c.2.2 →
        lift embed CA ψ w) :
    (∀ wA, ψ wA → ∃ c, S.V (CA wA) c) ∧ (∀ h c, S.V h c → ∃ wA, CA wA = h ∧ ψ wA) := by
  apply forced_of_readsLift embed hinj CA S
  intro w
  constructor
  · intro hl
    obtain ⟨⟨w', ⟨h, c⟩, π⟩, ⟨hm, hv⟩, hvc⟩ := hcomplete w hl
    obtain ⟨u, rfl⟩ := Γ.soundness w' w (Γ.C w') (Γ.C w) π hvc rfl rfl
    exact ⟨h, c, List.mem_append_left u hm, hv⟩
  · rintro ⟨h, c, hm, hv⟩
    obtain ⟨π, hπ⟩ := Γ.completeness w w (EonEalm.ext_refl w)
    exact hsound w (w, (h, c), π) ⟨⟨hm, hv⟩, hπ⟩

/-! ## The chain at scheme level

`Witness.Composition.Claim.and` conjoins a lift with a native Core claim; no
import cycle arises (`Witness.Composition` never imports `Transport`), so the
conjunction is genuine sugar rather than an inlined ad hoc `∧`. -/

open Witness.Composition

/-- The explicit paired checker `enduringScheme` needs for
    `Claim.and (liftedClaim embed CA ψ) φ`: the lift's checker paired with `φ`'s
    own, curried the same way `liftedClaim_hnp` is. -/
theorem liftingChain_hnp (embed : CommA → EB) (CA : Record EA → CommA)
    {ψ : Record EA → Prop} (S : Verifier CommA)
    (hcomplete : ∀ wA, ψ wA → ∃ c, S.V (CA wA) c)
    (himageSound : ∀ h c, S.V h c → ∃ wA, CA wA = h ∧ ψ wA)
    {φ : EonEalm.Claim EB Context} (hdφ : EonEalm.Determined φ) (W : Type)
    (Chk : EonEalm.Record EB → W → Prop)
    (hnpφ : ∀ w, EonEalm.determinedProj φ hdφ w ↔ ∃ t, Chk w t) (w : EonEalm.Record EB) :
    EonEalm.determinedProj (Claim.and (liftedClaim embed CA ψ) φ)
        (and_determined (liftedClaim_determined embed CA ψ) hdφ) w ↔
      ∃ t : (CommA × S.Proof) × W, (embed t.1.1 ∈ w ∧ S.V t.1.1 t.1.2) ∧ Chk w t.2 := by
  rw [determinedProj_and (liftedClaim_determined embed CA ψ) hdφ
      (and_determined (liftedClaim_determined embed CA ψ) hdφ) w,
    liftedClaim_hnp embed CA S hcomplete himageSound w, hnpφ w]
  constructor
  · rintro ⟨⟨t1, ht1⟩, ⟨t2, ht2⟩⟩
    exact ⟨(t1, t2), ht1, ht2⟩
  · rintro ⟨⟨t1, t2⟩, ht1, ht2⟩
    exact ⟨⟨t1, ht1⟩, ⟨t2, ht2⟩⟩

/-- **The chain at scheme level.** A native Core claim `φ`, `Determined` with an
    explicit checker `(W, Chk, hnpφ)`, conjoined with the lift: a named enduring
    scheme for `Claim.and (liftedClaim embed CA ψ) φ`. -/
def liftingChainScheme (embed : CommA → EB) (CA : Record EA → CommA)
    {ψ : Record EA → Prop} (S : Verifier CommA)
    (hcomplete : ∀ wA, ψ wA → ∃ c, S.V (CA wA) c)
    (himageSound : ∀ h c, S.V h c → ∃ wA, CA wA = h ∧ ψ wA)
    {φ : EonEalm.Claim EB Context} (hdφ : EonEalm.Determined φ) (W : Type)
    (Chk : EonEalm.Record EB → W → Prop)
    (hnpφ : ∀ w, EonEalm.determinedProj φ hdφ w ↔ ∃ t, Chk w t)
    (Γ : EonEalm.Commitment EB CommB) :
    EonEalm.Scheme Γ (Claim.and (liftedClaim embed CA ψ) φ) :=
  EonEalm.enduringScheme Γ (Claim.and (liftedClaim embed CA ψ) φ)
    (and_determined (liftedClaim_determined embed CA ψ) hdφ)
    ((CommA × S.Proof) × W) (fun w t => (embed t.1.1 ∈ w ∧ S.V t.1.1 t.1.2) ∧ Chk w t.2)
    (liftingChain_hnp embed CA S hcomplete himageSound hdφ W Chk hnpφ)

/-- `liftingChainScheme`'s `EnduringSound`: `φ`'s own monotonicity is the only
    further hypothesis needed, since the lift half is free (`liftedClaim_monotone`). -/
theorem liftingChainScheme_enduringSound (embed : CommA → EB)
    (CA : Record EA → CommA) {ψ : Record EA → Prop} (S : Verifier CommA)
    (hcomplete : ∀ wA, ψ wA → ∃ c, S.V (CA wA) c)
    (himageSound : ∀ h c, S.V h c → ∃ wA, CA wA = h ∧ ψ wA)
    {φ : EonEalm.Claim EB Context} (hdφ : EonEalm.Determined φ) (hmφ : EonEalm.Monotone φ) (W : Type)
    (Chk : EonEalm.Record EB → W → Prop)
    (hnpφ : ∀ w, EonEalm.determinedProj φ hdφ w ↔ ∃ t, Chk w t)
    (Γ : EonEalm.Commitment EB CommB) :
    EonEalm.EnduringSound
      (liftingChainScheme embed CA S hcomplete himageSound hdφ W Chk hnpφ Γ) :=
  EonEalm.enduringScheme_enduringSound Γ (Claim.and (liftedClaim embed CA ψ) φ)
    (and_determined (liftedClaim_determined embed CA ψ) hdφ)
    (and_monotone (liftedClaim_monotone embed CA ψ) hmφ)
    ((CommA × S.Proof) × W) (fun w t => (embed t.1.1 ∈ w ∧ S.V t.1.1 t.1.2) ∧ Chk w t.2)
    (liftingChain_hnp embed CA S hcomplete himageSound hdφ W Chk hnpφ)

/-- **The head's chain verified at its own last record**: results reached through a
    chain of any depth, conjoined with claims native to the last record — the
    record a final `stepAnd` hop would reach — have an enduringly sound scheme
    over that record's own commitment. One application of `liftingChainScheme`
    over `prev.verifierOf` — the chain's own iterated verifier — needs no
    further induction on the chain. -/
def LiftChain.andScheme {EA CommA EB CommB : Type} {CA : Record EA → CommA}
    {ψ : Record EA → Prop} (prev : LiftChain EA CommA CA ψ) (embed : CommA → EB)
    {φ : Claim EB Context} (hdφ : Determined φ) (W : Type) (Chk : Record EB → W → Prop)
    (hnpφ : ∀ w, determinedProj φ hdφ w ↔ ∃ t, Chk w t) (Γ : Commitment EB CommB) :
    Scheme Γ (Witness.Composition.Claim.and (liftedClaim embed CA ψ) φ) :=
  liftingChainScheme embed CA prev.verifierOf prev.verifierOf_spec.1 prev.verifierOf_spec.2
    hdφ W Chk hnpφ Γ

/-- `LiftChain.andScheme`'s `EnduringSound`, the same way: the chain's claim, carried
    to its last record and conjoined there with that record's own claims, is
    enduringly verified by that record's own commitment. -/
theorem LiftChain.andScheme_enduringSound {EA CommA EB CommB : Type} {CA : Record EA → CommA}
    {ψ : Record EA → Prop} (prev : LiftChain EA CommA CA ψ) (embed : CommA → EB)
    {φ : Claim EB Context} (hdφ : Determined φ) (hmφ : Monotone φ) (W : Type)
    (Chk : Record EB → W → Prop) (hnpφ : ∀ w, determinedProj φ hdφ w ↔ ∃ t, Chk w t)
    (Γ : Commitment EB CommB) :
    EnduringSound (prev.andScheme (Context := Context) embed hdφ W Chk hnpφ Γ) :=
  liftingChainScheme_enduringSound embed CA prev.verifierOf prev.verifierOf_spec.1
    prev.verifierOf_spec.2 hdφ hmφ W Chk hnpφ Γ

/-! ## The trichotomy's snapshot construction, complete and image-sound

Unlike the rest of `CorePart`, this part is not about a lift at all: it states
two properties of `EonEalm.snapshotScheme` itself, then combines them with
`liftingScheme` to show every claim that construction verifies over A lifts to
an enduringly sound claim over B. -/

variable {Comm : Type}

def schemeVerifier {Γ : EonEalm.Commitment EB Comm} {φ : EonEalm.Claim EB Context}
    (S : EonEalm.Scheme Γ φ) : Verifier Comm := ⟨S.Proof, S.V⟩

theorem snapshotScheme_complete (Γ : EonEalm.Commitment EB Comm) (φ : EonEalm.Claim EB Context)
    (hd : EonEalm.Determined φ) (W : Type) (Chk : EonEalm.Record EB → W → Prop)
    (hnp : ∀ w, EonEalm.determinedProj φ hd w ↔ ∃ t, Chk w t) :
    ∀ w, EonEalm.determinedProj φ hd w →
      ∃ c, (schemeVerifier (EonEalm.snapshotScheme Γ φ hd W Chk hnp)).V (Γ.C w) c := by
  intro w hw
  obtain ⟨t, ht⟩ := (hnp w).mp hw
  exact ⟨(w, t), rfl, ht⟩

theorem snapshotScheme_imageSound (Γ : EonEalm.Commitment EB Comm) (φ : EonEalm.Claim EB Context)
    (hd : EonEalm.Determined φ) (W : Type) (Chk : EonEalm.Record EB → W → Prop)
    (hnp : ∀ w, EonEalm.determinedProj φ hd w ↔ ∃ t, Chk w t) :
    ∀ h c, (schemeVerifier (EonEalm.snapshotScheme Γ φ hd W Chk hnp)).V h c →
      ∃ w, Γ.C w = h ∧ EonEalm.determinedProj φ hd w := by
  rintro h ⟨w, t⟩ ⟨hC, ht⟩
  exact ⟨w, hC, (hnp w).mpr ⟨t, ht⟩⟩

/-- Every claim the snapshot construction verifies over A lifts, through that same
    scheme, to an enduringly verifiable claim over B. A's commitment and claim range
    over their own alphabet `EA`, never forced to share B's. -/
theorem verified_lifts (embed : Comm → EB) (Γ : EonEalm.Commitment EA Comm)
    (φ : EonEalm.Claim EA Context) (hd : EonEalm.Determined φ) (W : Type)
    (Chk : EonEalm.Record EA → W → Prop)
    (hnp : ∀ w, EonEalm.determinedProj φ hd w ↔ ∃ t, Chk w t) (ΓB : EonEalm.Commitment EB CommB) :
    EonEalm.EnduringSound
      (liftingScheme (EA := EA) (Context := Context) embed Γ.C
        (schemeVerifier (EonEalm.snapshotScheme Γ φ hd W Chk hnp))
        (snapshotScheme_complete Γ φ hd W Chk hnp)
        (snapshotScheme_imageSound Γ φ hd W Chk hnp) ΓB) :=
  liftingScheme_enduringSound _ _ _ _ _ ΓB

/-- The extension proof is image-sound in its target: a proof accepted from a
    committed value names a value some record commits to. -/
def VCImageSound {E Comm : Type} (Γ : EonEalm.Commitment E Comm) : Prop :=
  ∀ w₀ h π, Γ.VC (Γ.C w₀) h π → ∃ w, Γ.C w = h

theorem enduringScheme_imageSound_of {E Comm : Type} (Γ : EonEalm.Commitment E Comm)
    (hΓ : VCImageSound Γ) (φ : EonEalm.Claim E Context) (hd : EonEalm.Determined φ)
    (hm : EonEalm.Monotone φ) (W : Type) (Chk : EonEalm.Record E → W → Prop)
    (hnp : ∀ w, EonEalm.determinedProj φ hd w ↔ ∃ t, Chk w t) :
    ∀ h c, (schemeVerifier (EonEalm.enduringScheme Γ φ hd W Chk hnp)).V h c →
      ∃ w, Γ.C w = h ∧ EonEalm.determinedProj φ hd w := by
  rintro h ⟨w₀, t, π⟩ ⟨hchk, hvc⟩
  obtain ⟨w, rfl⟩ := hΓ w₀ _ _ hvc
  have hext : w₀ ⊑ w := Γ.soundness w₀ w _ _ π hvc rfl rfl
  have h0 : EonEalm.determinedProj φ hd w₀ := (hnp w₀).mpr ⟨t, hchk⟩
  refine ⟨w, rfl, ?_⟩
  exact (EonEalm.determinedProj_iff hd w Classical.ofNonempty).mpr
    (hm w₀ w _ ((EonEalm.determinedProj_iff hd w₀ _).mp h0) hext)

theorem vcImageSound_of_enduringScheme_imageSound {E Comm : Type}
    (Γ : EonEalm.Commitment E Comm)
    (h : ∀ h c, (schemeVerifier (EonEalm.enduringScheme Γ (Context := Context) (fun _ _ => True)
        (fun _ _ _ => Iff.rfl) Unit (fun _ _ => True)
        (fun _ => ⟨fun _ => ⟨(), trivial⟩, fun _ => trivial⟩))).V h c →
      ∃ w, Γ.C w = h ∧ EonEalm.determinedProj (Context := Context) (fun _ _ => True)
        (fun _ _ _ => Iff.rfl) w) :
    VCImageSound Γ := by
  intro w₀ hh π hvc
  obtain ⟨w, hw, _⟩ := h hh (w₀, (), π) ⟨trivial, hvc⟩
  exact ⟨w, hw⟩

/-- The characterization: the enduring construction's verifier is image-sound for
    every monotone determined claim exactly when the extension proof is image-sound
    from committed values. -/
theorem enduringScheme_imageSound_iff {E Comm : Type} (Γ : EonEalm.Commitment E Comm) :
    VCImageSound Γ ↔
      ∀ (φ : EonEalm.Claim E Context) (hd : EonEalm.Determined φ), EonEalm.Monotone φ →
        ∀ (W : Type) (Chk : EonEalm.Record E → W → Prop)
          (hnp : ∀ w, EonEalm.determinedProj φ hd w ↔ ∃ t, Chk w t),
        ∀ h c, (schemeVerifier (EonEalm.enduringScheme Γ φ hd W Chk hnp)).V h c →
          ∃ w, Γ.C w = h ∧ EonEalm.determinedProj φ hd w :=
  ⟨fun hΓ φ hd hm W Chk hnp => enduringScheme_imageSound_of Γ hΓ φ hd hm W Chk hnp,
   fun h => vcImageSound_of_enduringScheme_imageSound Γ
     (h _ _ (fun _ _ _ hx _ => hx) Unit _ _)⟩

/-- The enduring construction's verifier is NOT image-sound in general: `VC`
    soundness says nothing at values outside the commitment's image. The
    characterization above names exactly what closes this gap; this is the
    demonstration that the gap is not automatically closed. -/
theorem enduringScheme_not_imageSound :
    ∃ (Γ : EonEalm.Commitment EB (Option (EonEalm.Record EB))) (hnp : ∀ w,
        EonEalm.determinedProj (Context := Context) (fun _ _ => True) (fun _ _ _ => Iff.rfl) w ↔
          ∃ _t : Unit, True),
      ∃ c, (schemeVerifier (EonEalm.enduringScheme Γ (fun _ _ => True) (fun _ _ _ => Iff.rfl)
          Unit (fun _ _ => True) hnp)).V none c ∧ ¬ ∃ w, Γ.C w = none := by
  let Γ : EonEalm.Commitment EB (Option (EonEalm.Record EB)) :=
    { VCProof := Unit
      C := some
      VC := fun h₀ h _ => h = none ∨ ∃ w₀ w, h₀ = some w₀ ∧ h = some w ∧ EonEalm.Ext w₀ w
      binding := fun _ _ h => Option.some.inj h
      soundness := by
        rintro w₀ w h₀ h _ (rfl | ⟨a, b, rfl, rfl, hab⟩) h0 hh
        · simp at hh
        · simp at h0 hh; subst h0; subst hh; exact hab
      completeness := fun w₀ w hext => ⟨(), Or.inr ⟨w₀, w, rfl, rfl, hext⟩⟩ }
  refine ⟨Γ, fun w => ⟨fun _ => ⟨(), trivial⟩, fun _ => trivial⟩, ([], (), ()),
    ⟨trivial, Or.inl rfl⟩, ?_⟩
  rintro ⟨w, hw⟩; simp [Γ] at hw

end CorePart

end Trichotomy.Transport
