import Core
import Log
import Effective
import Evidence
import Checks.Roots
import Checks.Laws
import Checks.AxiomScan
import Checks.Hypotheses
import Checks.Tags
import Checks.ListsOnly
import Checks.Directions
import Checks.CorePath
import Lean.Elab.Command

/-!
# Checks — the front matter, and what the build guarantees

The development adds no axiom to Lean's own three (`propext`,
`Classical.choice`, `Quot.sound`), and this file fails the build otherwise.
It is the artifact's front matter: the reading order, the names, the laws
and what each rests on, and every flagship pinned part by part, by its
statement and its axiom footprint. It imports every library, so it is a
library of its own, and `lake build` runs it every time.

## Reading order

The development is one argument in eight parts. Each library opens with its
part's question, says which components of the model the part forces,
absorbs or takes as given, and maps its modules in reading order.

1. When is a claim enduring? `Core.Verification`: the model,
   the three conditions, and the characterization.
2. Why is the model what it is? `Core.Parameters`, opening with the
   component table (`Core.Parameters.Signature`): each component of the
   model is forced, absorbed, one of the three settings, a clause of the
   problem, the first grant, cohesion of the commitment function along the
   reach, or a clause of the verifier's running; one premise more serves
   only disjunction, and the extension check belongs to the deployed
   instance.
3. What happens to a claim under operations? `Core.Operations`.
4. When verification fails, whom must you trust? `Core.Owed`.
5. What happens when a claim is carried to another record? `Core.Carrying`.
6. The log, and the claims with small certificates. `Log`.
7. The evidence record, and what an artifact stands on. `Evidence`.
8. The computable stratum. `Effective`, the one library that imports
   Mathlib.

Parts 1, 2, 3 and 5 of `Core` end with their running example, the log, in a
module of their own named `AtTheLog`; part 4's forms at the log are read in
part 6 (`Log.ListModel`). The checks below run last; each gate's module
states its rule (`Checks.Laws`, `Checks.AxiomScan`, `Checks.Roots`,
`Checks.ListsOnly`, `Checks.Directions`, `Checks.CorePath`,
`Checks.Hypotheses`, `Checks.Tags`).

## The core path

The headline rests on five modules of parts 1, 3 and 4:
`Core.Verification.Model`, `Core.Verification.Characterization`,
`Core.Operations.Design`, `Core.Owed.Owes` and `Core.Owed.NonCrossing`. They
are the import closure of the representation theorem, and they state the
characterization (`characterization_cohesive`), the eight settings
(`non_crossing`), its verdict form (`verdictAt_iff_live`), trust owed read
off the settings (`owes_iff_setting`) and faithfulness, trust owed as what
the verdicts depend on (`verdicts_iff_profile`, stated on the profile, the
conditions met). The image of the representation is the one fact of the
headline proved at a reading: at the computable stratum every live pattern
is some claim's, so the verdict vectors are exactly the local vectors and
none of the three conditions can be dropped
(`Effective.Profiles.completeness`). Every other module refines or
instantiates these. `#core_path_guard` (`Checks.CorePath`) fails the build
when the import closure is not this list.

## Names

One entry per word the paper uses, with the Lean it names. Names are in
`Factoring` unless qualified.

* *enduring*: a claim is enduring when it verifies for good: its
  verification endures, some scheme for it being sound along the growth
  (`Verifiable` at `G.grow`, soundness `EnduringSound`, written ⊢⁺). Along
  equality the same word is not used: that is a snapshot (`SnapshotSound`,
  written ⊢).
* *the characterization*: over a commitment function cohesive along the
  growth, `characterization_cohesive`, a claim is enduring exactly when it is
  determined, certifiable given its context and monotone (in certifiable
  form `verifiable_iff_certifiable_monotone`); its snapshot leg is `snapshot`
  over a binding function. Over a commitment, the deployed verifier's object,
  it is `characterization`. No other factoring of that shape exists
  (`unique_fibred`).
* *the first grant*: the deployed commitment function is cohesive along the
  reach (`Cohesive`, at a setting `Setting.Grant`), which at equality is
  binding (`cohesive_discrete_iff_binding`), and binding at the log, which
  is equivalent to carrying an exact extension check
  (`prefix_cohesive_iff_binding`).
  A commitment, whose extension check is exact, supplies it
  (`Commitment.cohesive`); such a check exists exactly when the commitment
  function identifies only neighbourhood-equivalent records
  (`commitment_iff_ker_nbhd`). Without binding, verification is at the
  pullback along the commitment function (`verifiable_iff_pullback`,
  `pullback_of_binding`); without the extension check's soundness, the
  deployed verifier's characterization holds over the relation the check
  certifies (`certifiedGrowth`).
* *the pullback*: `verifiable_iff_pullback`, along any reach and over any
  commitment function, a claim verifies exactly when it is monotone and the
  pullback along the commitment function of a claim over bare commitments
  that is certifiable from the commitment alone. The verifier it builds is
  the pullback verifier (`verifiable_of_pullback`), the characterization's
  sufficiency over a commitment function.
* *cohesion*: `Cohesive`, records the commitment function identifies are
  joined by the closure of growth (`Growth.star`). It is what the verdict
  asks of the commitment function along growth: at the oracle, every
  determined monotone claim verifies exactly under it
  (`oracle_cohesive_iff`), and at a closed stratum the characterization
  holds under it with no extension check (`characterization_cohesive`).
  Recording the context keeps it (`Cohesive.withCtx`), and a failure of the
  pullback verifier exhibits a pair it breaks
  (`noncohesive_pair_of_failure`).
* *admissibility*: `Setting.Premises`, the grant and the verifier running
  (`premises_iff`): the commitment function is cohesive along the setting's
  reach (`Setting.Grant`), and at the stratum the stratum is closed,
  computes the commitment function and decides equality of its values, and
  of contexts once recorded (`Setting.Runs`). An instance is fully
  admissible when every setting is (`Setting.premises_of_full`): closed,
  computing a binding commitment function, deciding both equalities.
* *the deployed instance*: `deployed_instance`, the commitment with an
  extension check in the model. An exact check supplies the grant; at a
  transitive growth, as at a log, a cohesive commitment function carries
  one, so there the standard construction is exactly what the grant asks;
  the anchor construction run with it accepts exactly the claim; and run
  with the preimage-carrying check over any function, every failure carries
  a collision the reach can tell apart.
* *the certified relation*: `certifiedGrowth`, the relation an extension check
  actually certifies, which contains the true growth
  (`grow_le_certifiedGrowth`); a forged extension costs only monotonicity,
  read over it (`monotone_of_certifiedGrowth`).
* *the anchor construction*: `enduringScheme`, with verifier
  `enduringVerifier`: its certificate is an anchor record, a checker's
  witness for the claim there, and an extension proof from the anchor's
  commitment to the present one. It accepts exactly when some record the
  present one grew from satisfies the claim
  (`enduringVerifier_accepts_iff`), and is enduring-sound for a monotone
  claim (`enduringScheme_enduringSound`); at equality, over a binding
  commitment function, it is the snapshot construction. It is the deployed
  verifier: its extension check lets the claim be checked at an earlier
  record, which is incrementality, not succinctness.
* *the legs*: the necessity direction of the characterization, one leg per
  condition: an enduring claim is determined, certifiable where the stratum
  is closed and computes the commitment function, and monotone
  (`Verifiable.determined`,
  `Verifiable.certifiable`, `Verifiable.monotone`, collapsed from
  `Verifiable.collapse`). Neither grant enters them.
* *factor*: `Factor`, the three conditions as an index, `determination`,
  `certifiability` and `monotonicity`.
* *certifiable from the record*, *certifiable given the context*: the
  Lean's `Certifiable` is certifiable from the record, which at a closed
  stratum is determination together with certifiability given the context
  (𝖣∩𝖢, `certifiable_iff_det_given_at`), and `CertifiableGiven` is the
  paper's 𝖢. Where the Lean says bare "certifiable" it means `Certifiable`,
  as in the characterization's "certifiable from the record and monotone".
* *witness, voucher, watcher*: `Owes φ k` at each constructor of `Factor`,
  the party a claim owes when that condition fails.
* *trust owed*: `Owes`, the party owed for each failed condition. It is the
  complement of a claim's `Profile`, read at an instance as `profileOf`: a
  claim owes exactly where its profile is false. Each party owed is the
  failure of verification at one setting (`owes_iff_setting`), and trust
  owed is a minimal sufficient statistic of the verdicts
  (`verdicts_iff_profile`, `Effective.Profiles.profile_minimal_sufficient`,
  both stated on `Profile`, its complement).
* *live*, *the single-condition setting*: a condition is live at a
  setting when the setting's coordinate for it is not trivial
  (`Setting.liveAt`); the setting at which only `K` is live, written
  {K}, is `Setting.only K`.
* *trust owed at a setting*: `OwedAt`, the parties whose condition is live
  at a setting and fails; verification is its absence
  (`verdictAt_iff_nothing_owed`), and verifying at a setting is verifying at
  each of its live single-condition settings (`verdictAt_iff_each_only`).
* *repair*: the two ways a failure is undone, changing the failing
  condition's coordinate or changing the claim into that condition's class
  (`repair_determination`, `repair_certifiable`, `repair_monotone`); short
  of a repair, the trust is owed.
* *the bare record*: the record read with no design, to which every design
  reduces (`Core.Owed.DesignReduction`).
* *once*, written ◆: `Factoring.once`, "has held": true now exactly when
  the claim held at some record the current one grew from. It is the
  reflector onto the monotone claims, left adjoint to their inclusion
  (`once_least`). At a closed stratum whose closure of growth has a
  certifiable graph it keeps certifiability given the context
  (`once_certifiableGiven`), a hypothesis that cannot be dropped
  (`once_graph_necessary`); a claim is certifiable from the record and
  monotone exactly when it is ◆ of a claim certifiable from the record
  (`cert_mono_eq_once`). Over well-founded strict growth a monotone claim's
  generating claims, the `A` with `◆A = φ`, are exactly the interval
  `[min φ, φ]` (`anchors_interval`, at the log `log_anchors_interval`).
* *the calculated type*: a term's type read off its form, never declared
  (`Factoring.Host`, `Factoring.Term.ty`), sound with no premise on the term
  (`Term.sound`); ◆'s rule is the best sound rule wherever the monotone face
  is full (`once_rule_best`, at the computable stratum
  `Effective.Profiles.once_rule_best_computable`); a citation owes exactly
  what its parts owe (`all_full`).
* *profile*: `Profile`, the conditions met, a point of the cube over
  (determined, certifiable given the context, monotone). It is the
  complement of trust owed, and the name belongs to this Lean type alone;
  the trust owed is not called a profile.
* *the representation theorem*: `non_crossing`, which keeps its Lean name.
  Verification at a setting is represented by the trust owed, with nothing
  owed whose condition is live there (`verdictAt_iff_nothing_owed`), and the
  commitment function is no fourth parameter at any setting
  (`verdictAt_commitment_invariant`). Its eight lines are the
  observer's settings: the context hidden or recorded, the stratum or the
  oracle, the growth or equality. Its three directions (each a parallel
  class of four edges) are the pick-two impossibilities
  (`determination_face`, `stratum_face`, `growth_face`).
* *the law of the cube*: `LocalVector`, a vector of verdicts over the eight
  settings is local when its value at each setting is the meet of its
  values at that setting's live single-condition settings, the empty meet
  true; the local vectors are exactly the eight live patterns
  (`localVector_iff`).
* *faithfulness*: `verdicts_iff_profile`, at a fully admissible instance
  two claims receive the same verdict at all eight settings exactly when
  they have the same profile; a fact of the representation, the map from
  claims to verdict vectors, needing no instance that realizes every
  profile.
* *completeness*: `Effective.Profiles.completeness`, the image of that map:
  at every fully admissible instance a claim's verdict vector is local, and
  at the computable stratum over the log every local vector is some
  claim's.
* *verdict vector*: a claim's eight verdicts read as a Boolean function of
  the settings, `fun s => decide (verdictAt G κ eC eX s φ)`; at a fully
  admissible instance it is the live pattern of the claim's profile
  (`verdictVector_eq_live`), so it is local, and two claims have the same
  vector exactly when they owe the same trust (`verdicts_iff_profile`).
* *locality*: `Local`, a verdict relation holds at a set of limitations in
  force exactly when it holds at each one alone; such a relation is exactly
  the one representable by disjointness from a fixed assignment of trust
  owed, uniquely (`Local.represents`, `Local.represents_unique`,
  `Local.of_represents`). The model's own `verdictAt` is local once every
  setting's premises hold (`verdictAt_local`), read through the setting a
  predicate on `Factor` classically collapses to (`Setting.ofPred`). On one
  claim's eight verdicts, read as a vector, the local vectors are exactly the
  eight live patterns of the profiles (`LocalVector`, `localVector_iff`);
  at a fully admissible instance every claim's vector is local, and at the
  computable stratum over the log every local vector occurs, so the verdict
  vectors are exactly the local vectors (`Effective.Profiles.completeness`,
  completeness as the image) and the lines of the representation theorem
  are the complete theory of a claim's verdicts
  (`Effective.Profiles.verdicts_complete`). Each parameter moves a verdict
  (`Effective.Profiles.each_parameter_moves`).
* *Boolean rank three*: the failure relation is covered by the three
  condition rectangles (`three_cover`), by no two once every
  single-condition failure occurs (`no_two_cover`), and by no other
  three (`three_cover_unique`); the hypothesis is met at the computable
  stratum (`Effective.Profiles.owedBits_only`).
* *the hidden lines' verdict patterns*: the five patterns the four lines with
  the context hidden take, at the log (`Effective.Profiles.hidden_patterns`).
* *CAP*, *Rice*, *EON*: the pick-two impossibilities read as known
  trilemmas. CAP (consistency, availability, partition tolerance) at
  determination (`determination_face`, at the log `Log.determination_gate`);
  Rice, the static-analysis trilemma Rice's theorem forces, at certifiability
  (`stratum_face`, at the computable stratum
  `Effective.certifiability_trilemma_impossibility`); EON (eternal, offline,
  now) at growth (`growth_face`, at the log
  `Log.eon_trilemma_impossibility`).
* *EALM*: the paper's endurance corollary at the log, for a determined claim
  endurance is monotonicity (`Log.endurance_iff_monotone`).
* *scheme*: `Scheme`, a verifier with its certificate type, its membership in
  the stratum and its completeness. `Verifiable` is the existence of one
  sound along a relation; ⊢ and ⊢⁺ are soundness along equality and along
  growth (`SnapshotSound`, `EnduringSound`).
* *the commitment*: `Commitment`, a commitment function with an extension
  check exact for the growth, the deployed verifier's object
  (`deployed_instance`); it identifies records up to mutual growth, for a
  preorder, and in general up to neighbourhood equivalence (`ker_nbhd`,
  `NbhdEq`). The model's own premises ask only for a commitment function
  and the grant.
* *monimograph*: a record whose growth satisfies `ErasesNothing`.
* *the presence claim*: `present`.
* *co-safety*: at the log, the monotone claims are the complements of safety
  properties; in general, they are the up-sets of growth.
* *Recording*: the paper's grouping of two laws, Least owed and
  Conservation.
* *the monimic calculus*: the calculated typing over a host
  (`Factoring.Term`) at the log's fold host (`Log.Calculus.foldHost`):
  sound (`Term.sound`), best at ◆ (`once_rule_best`) and incomplete
  (`Log.Calculus.no_exact_profile_rule`, the calculus's own limit, at any
  stratum; `no_exact_rule` is the Composition law's general form, over
  certifiability from the record alone); every claim has an exactly typed
  presentation over a complete language (`Log.Calculus.exact_presentation`;
  at the computable stratum,
  `Effective.Language.exact_presentation_computable`), a blind one is
  typed as owing everything (`Log.Calculus.blind_kind`), a full type
  denotes an enduring claim (`Log.Calculus.full_endures`). The boundary theorem
  characterizes the window queries checkable by recombination
  (`Log.BoundaryIff.boundary_iff`), and these are exactly the summaries of
  the calculus's fold atoms (`Log.BoundaryIff.foldQuery_scheme` with
  `Log.BoundaryIff.necessity`).
* *atom*: `Log.Calculus.FAtom`, a fold of a window of the record through a
  monoid with a test of its summary, written in the language of the
  stratum (`program`) or raw (`raw`); its calculated type is read off its
  form (`FAtom.kind`).
* *test*: `Log.Calculus.Test`, reading the summary alone (`log`, which
  earns determination, `FAtom.det_sound`) or the summary and the context
  (`world`).
* *window*: `Log.Calculus.Window`, the first `n` entries (`fixed`, which
  earns monotonicity, `FAtom.mono_sound`) or the whole record (`whole`).
* *language of the stratum*: `Log.Calculus.Lang`, the domain's codes for
  folds and for tests of the summary and a certificate, with its two theorems,
  folds are maps and tests verifier predicates of the stratum; an atom
  written in it says some certificate passes its test, and earns
  certifiability given the context (`FAtom.given_sound`). At the
  computable stratum, `Effective.Language.lang`, a deep-embedded language
  whose two theorems are `Effective.Language.Fold.primrec` and
  `Fold.test_primrec`, and `Effective.Language.codeLang`, a complete one
  (`Effective.Language.codeLang_complete`).
* *the evidence record*: part 7, `Evidence`.
* *the seeds*: the parts a domain declares given (`Evidence.Node.seed?`).
* *everything the set stands on*: for a finite set of artifacts presented
  by its roots, the union of the roots' dependency closures
  (`Evidence.parts`); one artifact is the one-root case.
* *the open surface*: the parts a set of roots stands on not yet closed
  (`Evidence.openSurface`).
* *the basis*: the admitted evidence the verdicts beneath a set of roots
  rest on, a corroboration for each closed part and a vouch for each established
  one (`Evidence.basis`).
* *stands on its seeds*: a set of roots, one artifact being the one-root
  case, stands on its seeds at an evidence record when its open surface
  there holds nothing but seeds (`Evidence.StandsOnSeeds`). Read off the
  roots' own grades, it is every root's being `closed` or a seed
  (`Evidence.standsOnSeeds_iff_closed_or_seed`).
* *the provenance threshold*: a set of roots meets it at an evidence record
  when every non-seed part it stands on is established there
  (`Evidence.ProvenanceThreshold`); unlike standing on the seeds, it is not
  read off the roots (`Evidence.provenanceThreshold_not_hereditary`).
* *the distance*: the number of the open surface's established parts
  (`Evidence.distance`); past the provenance threshold, where it only falls
  (`Evidence.distance_anti_evidence_of_provenanceThreshold`), it is called a
  distance — below it, just that count.
* *bounded*: `Evidence.Bounded`, relative to the declared givens — every
  part a declared seed or a step offered as entailed — exclusive with
  defeasible (`Evidence.not_bounded_and_defeasible`).
* *defeasible*: `Evidence.Defeasible`, some part admitted as a presumption,
  kept on record only while unrefuted.
* *contradicted*: `Evidence.Contradicted`, an admitted refutation of a part
  whose closure is bounded — the record cannot choose between the refuter
  and the given. Identified by the sorting theorem
  (`Evidence.strikes_or_contradicts`) but not counted among the six faults
  below: a contradiction says some given, declared mode or refuter is
  wrong without saying which.
* *struck*: `Evidence.Struck`, an admitted refutation of a
  part whose closure is defeasible — by transposition, a refutation of an
  entailed step indicts the presumptions beneath it.
* *sealed*: `Evidence.Sealed`, some part of the closure is such a
  presumption — one whose label nothing refutes (`Evidence.sealedPart`).
  It is never refuted, at any record, so it cannot be made strikeable by
  any further evidence (`Evidence.sealedPart_never_refuted`). Past the
  provenance threshold, a part is strikeable by further evidence exactly
  when some label refutes it: the policy cannot seal
  (`Evidence.strikeable_iff_of_provenanceThreshold`). `Evidence.sealedB_iff`
  decides it relative to a domain's own channel decider, whose coherence
  the domain proves.
* *the fault-free core*: `Evidence.core`, the greatest sub-list of roots
  with everything beneath it passing a per-part check
  (`Evidence.core_faultFree`, `Evidence.core_greatest`); stated for the
  per-part conditions only — the collision faults sit outside it, since they
  are checked over the whole closure of the roots, not part by part.
* *circular*: `Evidence.circularPart`, a part resting on a different part
  bearing its own id.
* *shadowed*: `Evidence.shadowed`, a declared seed sharing its id with
  another part of the closure.
* *equivocal*: `Evidence.equivocal`, two derived parts sharing an id with
  different payloads. Content addressing excludes all three: within an
  `Identified` closure, none of the naming faults fire
  (`Evidence.identified_no_naming_fault`).
* *unentailed*: `Evidence.unentailedPart`, a step offered as entailed that
  the domain's own step check refuses.
* *inflated*: `Evidence.inflatedPart`, a presentation asserting a grade
  above the one the record computes there, identified at the
  presentation's own record — later evidence can only cure it
  (`Evidence.inflated_anti`).
* *accommodated*: `Evidence.accommodatedPart`, an admitted corroboration
  of a presumption that read a presumption beneath it.

## The laws

Fourteen laws, each registered by the declarations that state it
(`Checks.Laws`):

* Determination: `Verifiable.determined`, `Certifiable.determined`.
* Certifiability: `Verifiable.certifiable`.
* Endurance: `Verifiable.monotone`.
* Incompressibility: `binding_forced_of_uniform_soundness`,
  `no_uniform_soundness_over_bool`, `prefix_commitment_binds`,
  `cohesive_discrete_iff_binding`.
* Erasure: `presence_endures_iff_erases_nothing`.
* Write-once: `writeOnce_iff`, `writeOnce_sorts_admission`.
* Refutation: `asOfStar_verifiable`, `refuted_verifiable`. The pin's
  monotonicity along the closure of growth is `asOf_joint_monotone`.
* Equivocation: `oneView_agreement_no_scheme`, `divergence_enduring`,
  `splitClaim_snapshot`, `no_enduring_scheme_for_view_consistency`.
* Grounding: `Evidence.no_seed_discharged`, `Evidence.seed_mem_openSurface`,
  `Evidence.seeds_least`, `Evidence.attainable_iff`.
* Least owed: `record_all_least_owed`.
* Conservation: `conservation_determined_iff`, `conservation_monotone_iff`,
  `conservation_certifiable_iff`.
* Image: `forced_of_readsLift`, `enduringScheme_imageSound_iff`.
* Composition: `no_exact_rule`, `and_det_summary_injective`,
  `and_mono_summary_injective`, `or_det_summary_injective`, `exact_not_rule`,
  `Effective.Profiles.sound_rules_below`.
* Boundary: `Log.Boundary.representation`,
  `Log.BoundaryIff.boundary_iff`.

`#rests_on` reads each law's proofs and prints the laws they rest on, and
the block below pins its output. An edge means a proof cites the law,
directly or through lemmas no law registers; the traversal stops at a law's
declarations, so it reads one level deep. A law a proof takes as a
hypothesis is no edge: Refutation's fact half assumes growth that erases
nothing (`ErasesNothing`) and does not rest on Erasure.
-/

/--
info: Determination: —
Certifiability: —
Endurance: —
Incompressibility: —
Erasure: Endurance, the characterization's sufficiency
Write-once: Determination, Endurance
Refutation: the characterization's sufficiency
Equivocation: Determination, Endurance, Incompressibility, the characterization's sufficiency
Grounding: Determination
Least owed: —
Conservation: —
Image: —
Composition: Determination
Boundary: Incompressibility
-/
#guard_msgs in
#rests_on

/-! ## The flagships, part by part

`#flagship` (`Checks.AxiomScan`) prints a declaration's statement and its
axiom footprint, and the `#guard_msgs` above it pins both: a hypothesis that
moves, or an axiom outside Lean's three, fails the build. Every flagship is
pinned, and every declaration the law registry names. Beyond stating the
problem, the theorems assume only admissibility: the first grant, that the
commitment function is cohesive along the reach (binding along equality),
and that the verifier runs, its power closed under the operations the
proofs perform, computing the commitment function and deciding equality of
its values (and of contexts, where the context is recorded); the deployed
verifier's theorems decide its extension check in place of the last. The
results about disjunction assume as well that certifiability is closed under
it. Some secondary results are stated over a narrower growth
(transitive, or down-linear), and the existence results need a domain rich
enough to exhibit them (two contexts, an alphabet that names programs). Part
2's table classifies each hypothesis the pinned statements carry. -/

/-! ### Part 1: when is a claim enduring? -/

/--
info: @Factoring.Certifiable.determined : ∀ {R X : Type} {S : Factoring.Stratum} {φ : R → X → Prop} {eR : S.Enc R},
  Factoring.Certifiable S eR φ → Factoring.Determined φ
---
info: 'Factoring.Certifiable.determined' does not depend on any axioms
-/
#guard_msgs in
#flagship Factoring.Certifiable.determined

/--
info: @Factoring.Verifiable.collapse : ∀ {R X : Type} {S : Factoring.Stratum} {φ : R → X → Prop} {Comm : Type}
  {eC : S.Enc Comm} {C : R → Comm} {reach : R → R → Prop},
  Factoring.Reflexive reach →
    Factoring.Verifiable S eC C reach φ →
      ∃ s, (∀ (w : R) (ξ : X), φ w ξ ↔ ∃ c, s.V (C w) c) ∧ ∀ (w w' : R) (ξ : X), φ w ξ → reach w w' → φ w' ξ
---
info: 'Factoring.Verifiable.collapse' does not depend on any axioms
-/
#guard_msgs in
#flagship Factoring.Verifiable.collapse

/--
info: @Factoring.Verifiable.determined : ∀ {R X : Type} {S : Factoring.Stratum} {φ : R → X → Prop} {Comm : Type}
  {eC : S.Enc Comm} {C : R → Comm} {reach : R → R → Prop},
  Factoring.Reflexive reach → Factoring.Verifiable S eC C reach φ → Factoring.Determined φ
---
info: 'Factoring.Verifiable.determined' does not depend on any axioms
-/
#guard_msgs in
#flagship Factoring.Verifiable.determined

/--
info: @Factoring.Verifiable.monotone : ∀ {R X : Type} {S : Factoring.Stratum} {φ : R → X → Prop} {Comm : Type}
  {eC : S.Enc Comm} {C : R → Comm} {G : Factoring.Growth R},
  Factoring.Verifiable S eC C G.grow φ → Factoring.Monotone G φ
---
info: 'Factoring.Verifiable.monotone' does not depend on any axioms
-/
#guard_msgs in
#flagship Factoring.Verifiable.monotone

/--
info: @Factoring.Verifiable.certifiable : ∀ {R X : Type} {S : Factoring.Stratum} {φ : R → X → Prop},
  S.Closed →
    ∀ {Comm : Type} {eR : S.Enc R} {eC : S.Enc Comm} {C : R → Comm},
      S.Fn eR eC C →
        ∀ {reach : R → R → Prop},
          Factoring.Reflexive reach → Factoring.Verifiable S eC C reach φ → Factoring.Certifiable S eR φ
---
info: 'Factoring.Verifiable.certifiable' does not depend on any axioms
-/
#guard_msgs in
#flagship Factoring.Verifiable.certifiable

/--
info: @Factoring.writeOnce_iff : ∀ {R X : Type} {S : Factoring.Stratum} (G : Factoring.Growth R) (eR : S.Enc R)
  (φ : R → X → Prop), Factoring.Verifiable S eR id G.grow φ ↔ Factoring.Certifiable S eR φ ∧ Factoring.Monotone G φ
---
info: 'Factoring.writeOnce_iff' does not depend on any axioms
-/
#guard_msgs in
#flagship Factoring.writeOnce_iff

/--
info: @Factoring.sound_iff_le_all : ∀ {R X : Type} (E φ : R → X → Prop) (A : R → Prop),
  Factoring.AdmitSound E φ A ↔ ∀ (w : R), A w → ∀ (ξ : X), E w ξ → φ w ξ
---
info: 'Factoring.sound_iff_le_all' does not depend on any axioms
-/
#guard_msgs in
#flagship Factoring.sound_iff_le_all

/--
info: @Factoring.complete_iff_ex_le : ∀ {R X : Type} (E φ : R → X → Prop) (A : R → Prop),
  Factoring.AdmitComplete E φ A ↔ ∀ (w : R), (∃ ξ, E w ξ ∧ φ w ξ) → A w
---
info: 'Factoring.complete_iff_ex_le' does not depend on any axioms
-/
#guard_msgs in
#flagship Factoring.complete_iff_ex_le

/--
info: @Factoring.undominated_iff : ∀ {R X : Type} (E φ : R → X → Prop),
  (∀ (w : R), ∃ ξ, E w ξ) →
    ∀ (A : R → Prop),
      Factoring.Undominated E φ A ↔ (∀ (w : R), (∀ (ξ : X), E w ξ → φ w ξ) → A w) ∧ ∀ (w : R), A w → ∃ ξ, E w ξ ∧ φ w ξ
---
info: 'Factoring.undominated_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Factoring.undominated_iff

/--
info: @Factoring.sound_undominated_iff : ∀ {R X : Type} (E φ : R → X → Prop),
  (∀ (w : R), ∃ ξ, E w ξ) →
    ∀ (A : R → Prop), Factoring.AdmitSound E φ A ∧ Factoring.Undominated E φ A ↔ A = fun w ↦ ∀ (ξ : X), E w ξ → φ w ξ
---
info: 'Factoring.sound_undominated_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Factoring.sound_undominated_iff

/--
info: @Factoring.complete_undominated_iff : ∀ {R X : Type} (E φ : R → X → Prop),
  (∀ (w : R), ∃ ξ, E w ξ) →
    ∀ (A : R → Prop), Factoring.AdmitComplete E φ A ∧ Factoring.Undominated E φ A ↔ A = fun w ↦ ∃ ξ, E w ξ ∧ φ w ξ
---
info: 'Factoring.complete_undominated_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Factoring.complete_undominated_iff

/--
info: Factoring.unrefuted_not_kept : ¬Factoring.Verifiable Factoring.oracle () id
    { grow := fun a b ↦ a = b ∨ a = false ∧ b = true, refl := ⋯ }.grow
    (Factoring.unrefuted (fun w z ↦ w = true → z = true) fun z ↦ z = false)
---
info: 'Factoring.unrefuted_not_kept' depends on axioms: [propext]
-/
#guard_msgs in
#flagship Factoring.unrefuted_not_kept

/--
info: @Factoring.writeOnce_sorts_admission : ∀ {R Z : Type} (G : Factoring.Growth R) (E : R → Z → Prop) (ψ : Z → Prop),
  (∀ (w w' : R) (z : Z), G.grow w w' → E w' z → E w z) →
    Factoring.Verifiable Factoring.oracle () id G.grow (Factoring.entailed E ψ) ∧
      (Factoring.Verifiable Factoring.oracle () id G.grow (Factoring.unrefuted E ψ) ↔
        ∀ (w w' : R), G.grow w w' → (∃ z, E w z ∧ ψ z) → ∃ z, E w' z ∧ ψ z)
---
info: 'Factoring.writeOnce_sorts_admission' depends on axioms: [propext]
-/
#guard_msgs in
#flagship Factoring.writeOnce_sorts_admission

/--
info: @Factoring.enduringVerifier_sound : ∀ {R X : Type} {φ : R → X → Prop} {Comm W : Type} {G : Factoring.Growth R}
  (Γ : Factoring.Commitment G Comm) {Chk : R → W → Prop},
  (∀ (w : R) (ξ : X), φ w ξ ↔ ∃ t, Chk w t) →
    Factoring.Monotone G φ →
      ∀ (w : R) (c : R × W × Γ.VCProof),
        Factoring.enduringVerifier Γ Chk (Γ.C w) c → ∀ (w' : R) (ξ : X), G.grow w w' → φ w' ξ
---
info: 'Factoring.enduringVerifier_sound' does not depend on any axioms
-/
#guard_msgs in
#flagship Factoring.enduringVerifier_sound

/--
info: @Factoring.enduringVerifier_accepts_iff : ∀ {R X : Type} {φ : R → X → Prop} {Comm W : Type} {G : Factoring.Growth R}
  (Γ : Factoring.Commitment G Comm) {Chk : R → W → Prop},
  (∀ (w : R) (ξ : X), φ w ξ ↔ ∃ t, Chk w t) →
    ∀ (w : R) (ξ : X), (∃ c, Factoring.enduringVerifier Γ Chk (Γ.C w) c) ↔ ∃ w₀, G.grow w₀ w ∧ φ w₀ ξ
---
info: 'Factoring.enduringVerifier_accepts_iff' does not depend on any axioms
-/
#guard_msgs in
#flagship Factoring.enduringVerifier_accepts_iff

/--
info: @Factoring.enduringVerifier_accepts_iff_monotone : ∀ {R X : Type} {φ : R → X → Prop} {Comm W : Type}
  {G : Factoring.Growth R} (Γ : Factoring.Commitment G Comm) {Chk : R → W → Prop},
  (∀ (w : R) (ξ : X), φ w ξ ↔ ∃ t, Chk w t) →
    Factoring.Monotone G φ → ∀ (w : R) (ξ : X), (∃ c, Factoring.enduringVerifier Γ Chk (Γ.C w) c) ↔ φ w ξ
---
info: 'Factoring.enduringVerifier_accepts_iff_monotone' depends on axioms: [propext]
-/
#guard_msgs in
#flagship Factoring.enduringVerifier_accepts_iff_monotone

/--
info: @Factoring.enduringVerifier_sound_or_ungrown : ∀ {R X : Type} {φ : R → X → Prop} {Comm W : Type}
  {G : Factoring.Growth R} {P : Type} (C : R → Comm) (VC : Comm → Comm → P → Prop) {Chk : R → W → Prop},
  (∀ (w : R) (ξ : X), φ w ξ ↔ ∃ t, Chk w t) →
    Factoring.Monotone G φ →
      ∀ (anchor w : R) (t : W) (π : P),
        Chk anchor t →
          VC (C anchor) (C w) π → ∀ (w' : R) (ξ : X), G.grow w w' → φ w' ξ ∨ ¬G.grow anchor w ∧ VC (C anchor) (C w) π
---
info: 'Factoring.enduringVerifier_sound_or_ungrown' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Factoring.enduringVerifier_sound_or_ungrown

/--
info: @Factoring.characterization : ∀ {R X : Type} {S : Factoring.Stratum},
  S.Closed →
    ∀ {G : Factoring.Growth R} {Comm : Type} {eR : S.Enc R} {eC : S.Enc Comm} (Γ : Factoring.Commitment G Comm)
      (eπ : S.Enc Γ.VCProof),
      S.Fn eR eC Γ.C →
        (S.Dec (S.prod eC (S.prod eC eπ)) fun p ↦ Γ.VC p.1 p.2.1 p.2.2) →
          ∀ (φ : R → X → Prop),
            Factoring.Verifiable S eC Γ.C G.grow φ ↔ Factoring.Certifiable S eR φ ∧ Factoring.Monotone G φ
---
info: 'Factoring.characterization' does not depend on any axioms
-/
#guard_msgs in
#flagship Factoring.characterization

/--
info: @Factoring.snapshot : ∀ {R X : Type} {S : Factoring.Stratum},
  S.Closed →
    ∀ {Comm : Type} {eR : S.Enc R} {eC : S.Enc Comm} (C : R → Comm),
      Factoring.Cohesive (Factoring.discrete R) C →
        S.Fn eR eC C →
          (S.Dec (S.prod eC eC) fun p ↦ p.1 = p.2) →
            ∀ (φ : R → X → Prop), Factoring.Verifiable S eC C Eq φ ↔ Factoring.Certifiable S eR φ
---
info: 'Factoring.snapshot' does not depend on any axioms
-/
#guard_msgs in
#flagship Factoring.snapshot

/--
info: @Factoring.verifiable_of_pullback : ∀ {R X : Type} {S : Factoring.Stratum} {Comm : Type} {eC : S.Enc Comm}
  (G : Factoring.Growth R) (C : R → Comm) (φ : R → X → Prop),
  (∃ ψ, Factoring.Certifiable S eC ψ ∧ (∀ (w : R) (ξ : X), φ w ξ ↔ ψ (C w) ()) ∧ Factoring.Monotone G φ) →
    Factoring.Verifiable S eC C G.grow φ
---
info: 'Factoring.verifiable_of_pullback' does not depend on any axioms
-/
#guard_msgs in
#flagship Factoring.verifiable_of_pullback

/--
info: @Factoring.verifiable_iff_pullback : ∀ {R X : Type} {S : Factoring.Stratum} {Comm : Type} {eC : S.Enc Comm}
  (G : Factoring.Growth R) (C : R → Comm) (φ : R → X → Prop),
  Factoring.Verifiable S eC C G.grow φ ↔
    ∃ ψ, Factoring.Certifiable S eC ψ ∧ (∀ (w : R) (ξ : X), φ w ξ ↔ ψ (C w) ()) ∧ Factoring.Monotone G φ
---
info: 'Factoring.verifiable_iff_pullback' does not depend on any axioms
-/
#guard_msgs in
#flagship Factoring.verifiable_iff_pullback

/--
info: @Factoring.pullback_id_iff : ∀ {R X : Type} {S : Factoring.Stratum} {G : Factoring.Growth R} {eR : S.Enc R}
  (φ : R → X → Prop),
  (∃ ψ, Factoring.Certifiable S eR ψ ∧ (∀ (w : R) (ξ : X), φ w ξ ↔ ψ w ()) ∧ Factoring.Monotone G φ) ↔
    Factoring.Certifiable S eR φ ∧ Factoring.Monotone G φ
---
info: 'Factoring.pullback_id_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Factoring.pullback_id_iff

/--
info: @Factoring.pullback_of_binding : ∀ {R X Comm : Type} (C : R → Comm),
  Factoring.Binding C →
    ∀ (φ : R → X → Prop),
      Factoring.Determined φ → ∀ (w : R) (ξ : X), φ w ξ ↔ (fun h x ↦ ∃ w', C w' = h ∧ ∀ (ξ' : X), φ w' ξ') (C w) ()
---
info: 'Factoring.pullback_of_binding' does not depend on any axioms
-/
#guard_msgs in
#flagship Factoring.pullback_of_binding

/--
info: @Factoring.oracle_cohesive_iff : ∀ {R X Comm : Type} [Nonempty X] (G : Factoring.Growth R) (κ : R → Comm),
  (∀ (φ : R → X → Prop),
      Factoring.Determined φ → Factoring.Monotone G φ → Factoring.Verifiable Factoring.oracle PUnit.unit κ G.grow φ) ↔
    Factoring.Cohesive G κ
---
info: 'Factoring.oracle_cohesive_iff' does not depend on any axioms
-/
#guard_msgs in
#flagship Factoring.oracle_cohesive_iff

/--
info: @Factoring.cohesive_of_uniform_oracle : ∀ {R X Comm : Type} [Nonempty X] (G : Factoring.Growth R) (κ : R → Comm),
  (∀ (φ : R → X → Prop),
      Factoring.Determined φ → Factoring.Monotone G φ → Factoring.Verifiable Factoring.oracle PUnit.unit κ G.grow φ) →
    Factoring.Cohesive G κ
---
info: 'Factoring.cohesive_of_uniform_oracle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Factoring.cohesive_of_uniform_oracle

/--
info: @Factoring.snapshot_kernel_necessity : ∀ {R X Comm : Type} [Nonempty X] {Comm' : Type} (κ : R → Comm) (κ' : R → Comm'),
  (∀ (x₀ : R), Factoring.Verifiable Factoring.oracle PUnit.unit κ Eq fun w x ↦ κ' w = κ' x₀) →
    ∀ (w w' : R), κ w = κ w' → κ' w = κ' w'
---
info: 'Factoring.snapshot_kernel_necessity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Factoring.snapshot_kernel_necessity

/--
info: @Factoring.snapshot_eq_iff_kernel_eq : ∀ {R X Comm : Type} [Nonempty X] {Comm' : Type} (κ : R → Comm) (κ' : R → Comm'),
  (∀ (φ : R → X → Prop),
      Factoring.Verifiable Factoring.oracle PUnit.unit κ Eq φ ↔
        Factoring.Verifiable Factoring.oracle PUnit.unit κ' Eq φ) ↔
    ∀ (w w' : R), κ w = κ w' ↔ κ' w = κ' w'
---
info: 'Factoring.snapshot_eq_iff_kernel_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Factoring.snapshot_eq_iff_kernel_eq

/--
info: @Factoring.binding_of_uniform_snapshot : ∀ {R X Comm : Type} [Nonempty X] (κ : R → Comm),
  (∀ (φ : R → X → Prop), Factoring.Determined φ → Factoring.Verifiable Factoring.oracle PUnit.unit κ Eq φ) →
    Factoring.Binding κ
---
info: 'Factoring.binding_of_uniform_snapshot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Factoring.binding_of_uniform_snapshot

/--
info: @Factoring.cohesive_discrete_iff_binding : ∀ {R Comm : Type} (κ : R → Comm),
  Factoring.Cohesive (Factoring.discrete R) κ ↔ Factoring.Binding κ
---
info: 'Factoring.cohesive_discrete_iff_binding' does not depend on any axioms
-/
#guard_msgs in
#flagship Factoring.cohesive_discrete_iff_binding

/--
info: @Factoring.cohesive_of_binding : ∀ {R Comm : Type} (G : Factoring.Growth R) {κ : R → Comm},
  Factoring.Binding κ → Factoring.Cohesive G κ
---
info: 'Factoring.cohesive_of_binding' does not depend on any axioms
-/
#guard_msgs in
#flagship Factoring.cohesive_of_binding

/--
info: @Factoring.Cohesive.mono : ∀ {R Comm : Type} {G₁ G₂ : Factoring.Growth R} {κ : R → Comm},
  (∀ (w w' : R), G₁.star w w' → G₂.star w w') → Factoring.Cohesive G₁ κ → Factoring.Cohesive G₂ κ
---
info: 'Factoring.Cohesive.mono' does not depend on any axioms
-/
#guard_msgs in
#flagship Factoring.Cohesive.mono

/--
info: @Factoring.Commitment.cohesive : ∀ {R Comm : Type} {G : Factoring.Growth R} (Γ : Factoring.Commitment G Comm),
  Factoring.Cohesive G Γ.C
---
info: 'Factoring.Commitment.cohesive' does not depend on any axioms
-/
#guard_msgs in
#flagship Factoring.Commitment.cohesive

/--
info: @Factoring.noncohesive_pair_of_failure : ∀ {R X Comm : Type} {G : Factoring.Growth R} {W : Type} (κ : R → Comm)
  {Chk : R → W → Prop} {φ : R → X → Prop},
  (∀ (w : R) (ξ : X), φ w ξ ↔ ∃ t, Chk w t) →
    Factoring.Monotone G φ →
      ∀ (x₀ x x' : R) (t : W) (ξ : X), Chk x₀ t ∧ κ x₀ = κ x → G.grow x x' → ¬φ x' ξ → κ x₀ = κ x ∧ ¬G.star x₀ x
---
info: 'Factoring.noncohesive_pair_of_failure' does not depend on any axioms
-/
#guard_msgs in
#flagship Factoring.noncohesive_pair_of_failure

/--
info: @Factoring.oracle_certifiable_iff : ∀ {R X : Type} (φ : R → X → Prop),
  Factoring.Certifiable Factoring.oracle () φ ↔ Factoring.Determined φ
---
info: 'Factoring.oracle_certifiable_iff' does not depend on any axioms
-/
#guard_msgs in
#flagship Factoring.oracle_certifiable_iff

/--
info: Factoring.oracle_closed : Factoring.oracle.Closed
---
info: 'Factoring.oracle_closed' does not depend on any axioms
-/
#guard_msgs in
#flagship Factoring.oracle_closed

/--
info: @Factoring.unique_fibred : ∀ {Claim : Type} (Det Cert Mono : Claim → Prop) (V : Bool → Bool → Claim → Prop),
  (∀ (φ : Claim), V false false φ ↔ Det φ) →
    (∀ (φ : Claim), V true false φ ↔ Det φ ∧ Cert φ) →
      (∀ (φ : Claim), V false true φ ↔ Det φ ∧ Mono φ) →
        ∀ (A : Claim → Prop) (B : Bool → (φ : Claim) → A φ → Prop) (C : Bool → Claim → Prop),
          (∀ (s g : Bool) (φ : Claim), V s g φ ↔ ∃ (a : A φ), B s φ a ∧ C g φ) →
            (∀ (φ : Claim) (a : A φ), B false φ a) →
              (∀ (φ : Claim), C false φ) →
                (∀ (φ : Claim), A φ ↔ Det φ) ∧
                  (∀ (φ : Claim) (a : A φ), B true φ a ↔ Cert φ) ∧ ∀ (φ : Claim), Det φ → (C true φ ↔ Mono φ)
---
info: 'Factoring.unique_fibred' depends on axioms: [propext]
-/
#guard_msgs in
#flagship Factoring.unique_fibred

/--
info: @Factoring.factoring_forced : ∀ {R X : Type} {S : Factoring.Stratum},
  S.Closed →
    ∀ {G : Factoring.Growth R} {Comm : Type} {eR : S.Enc R} {eC : S.Enc Comm} (Γ : Factoring.Commitment G Comm),
      Factoring.Binding Γ.C →
        S.Fn eR eC Γ.C →
          (S.Dec (S.prod eC eC) fun p ↦ p.1 = p.2) →
            ∀ (A : (R → X → Prop) → Prop) (B : Bool → (φ : R → X → Prop) → A φ → Prop)
              (C : Bool → (R → X → Prop) → Prop),
              (∀ (s g : Bool) (φ : R → X → Prop), Factoring.verificationAt Γ eC s g φ ↔ ∃ (a : A φ), B s φ a ∧ C g φ) →
                (∀ (φ : R → X → Prop) (a : A φ), B false φ a) →
                  (∀ (φ : R → X → Prop), C false φ) →
                    (∀ (φ : R → X → Prop), A φ ↔ Factoring.Determined φ) ∧
                      (∀ (φ : R → X → Prop) (a : A φ), B true φ a ↔ Factoring.Certifiable S eR φ) ∧
                        ∀ (φ : R → X → Prop), Factoring.Determined φ → (C true φ ↔ Factoring.Monotone G φ)
---
info: 'Factoring.factoring_forced' depends on axioms: [propext]
-/
#guard_msgs in
#flagship Factoring.factoring_forced

/-! ### Part 2: why is the model what it is? -/

/--
info: @Factoring.commitment_iff_ker_nbhd : ∀ {R : Type} (G : Factoring.Growth R) {Comm : Type} (κ : R → Comm),
  (∃ Γ, Γ.C = κ) ↔ ∀ (w w' : R), κ w = κ w' → Factoring.NbhdEq G w w'
---
info: 'Factoring.commitment_iff_ker_nbhd' does not depend on any axioms
-/
#guard_msgs in
#flagship Factoring.commitment_iff_ker_nbhd

/--
info: @Factoring.binding_iff_nbhd_separates : ∀ {R : Type} (G : Factoring.Growth R),
  (∀ (Comm : Type) (Γ : Factoring.Commitment G Comm) (w w' : R), Γ.C w = Γ.C w' → w = w') ↔
    ∀ (w w' : R), Factoring.NbhdEq G w w' → w = w'
---
info: 'Factoring.binding_iff_nbhd_separates' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#flagship Factoring.binding_iff_nbhd_separates

/--
info: @Factoring.binding_iff_antisymm : ∀ {R : Type} (G : Factoring.Growth R),
  Factoring.Transitive G.grow →
    ((∀ (Comm : Type) (Γ : Factoring.Commitment G Comm) (w w' : R), Γ.C w = Γ.C w' → w = w') ↔
      ∀ (w w' : R), G.grow w w' → G.grow w' w → w = w')
---
info: 'Factoring.binding_iff_antisymm' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#flagship Factoring.binding_iff_antisymm

/--
info: @Factoring.binding_forced_of_uniform_soundness : ∀ {R Comm : Type} (Cw : R → Comm),
  (∀ (ψ : R → Prop), ∃ Proof V, (∀ (w : R), ψ w → ∃ c, V (Cw w) c) ∧ ∀ (w : R) (c : Proof), V (Cw w) c → ψ w) →
    ∀ (w w' : R), Cw w = Cw w' → w = w'
---
info: 'Factoring.binding_forced_of_uniform_soundness' does not depend on any axioms
-/
#guard_msgs in
#flagship Factoring.binding_forced_of_uniform_soundness

/--
info: @Factoring.certifiedGrowth : {R Comm P : Type} →
  (C : R → Comm) →
    (VC : Comm → Comm → P → Prop) →
      (G : Factoring.Growth R) → (∀ (w w' : R), G.grow w w' → ∃ π, VC (C w) (C w') π) → Factoring.Growth R
---
info: 'Factoring.certifiedGrowth' does not depend on any axioms
-/
#guard_msgs in
#flagship Factoring.certifiedGrowth

/--
info: @Factoring.certifiedCommitment : {R Comm P : Type} →
  (C : R → Comm) →
    (VC : Comm → Comm → P → Prop) →
      (G : Factoring.Growth R) →
        (hcomp : ∀ (w w' : R), G.grow w w' → ∃ π, VC (C w) (C w') π) →
          Factoring.Commitment (Factoring.certifiedGrowth C VC G hcomp) Comm
---
info: 'Factoring.certifiedCommitment' does not depend on any axioms
-/
#guard_msgs in
#flagship Factoring.certifiedCommitment

/--
info: @Factoring.grow_le_certifiedGrowth : ∀ {R Comm P : Type} (C : R → Comm) (VC : Comm → Comm → P → Prop)
  (G : Factoring.Growth R) (hcomp : ∀ (w w' : R), G.grow w w' → ∃ π, VC (C w) (C w') π) (w w' : R),
  G.grow w w' → (Factoring.certifiedGrowth C VC G hcomp).grow w w'
---
info: 'Factoring.grow_le_certifiedGrowth' does not depend on any axioms
-/
#guard_msgs in
#flagship Factoring.grow_le_certifiedGrowth

/--
info: @Factoring.monotone_of_certifiedGrowth : ∀ {R Comm P X : Type} (C : R → Comm) (VC : Comm → Comm → P → Prop)
  (G : Factoring.Growth R) (hcomp : ∀ (w w' : R), G.grow w w' → ∃ π, VC (C w) (C w') π) (φ : R → X → Prop),
  Factoring.Monotone (Factoring.certifiedGrowth C VC G hcomp) φ → Factoring.Monotone G φ
---
info: 'Factoring.monotone_of_certifiedGrowth' does not depend on any axioms
-/
#guard_msgs in
#flagship Factoring.monotone_of_certifiedGrowth

/--
info: @Factoring.enduring_sound_or_distinguishable_collision : ∀ {R Comm : Type} {G : Factoring.Growth R} {X W : Type}
  (κ : R → Comm) {Chk : R → W → Prop} {φ : R → X → Prop},
  (∀ (w : R) (ξ : X), φ w ξ ↔ ∃ t, Chk w t) →
    Factoring.Monotone G φ →
      ∀ (x₀ x x' : R) (t : W) (a b : R) (ξ : X),
        Chk x₀ t ∧ Factoring.preimageVC G κ (κ x₀) (κ x) (a, b) →
          G.grow x x' → ¬φ x' ξ → κ a = κ x₀ ∧ ¬Factoring.NbhdEq G a x₀ ∨ κ b = κ x ∧ ¬Factoring.NbhdEq G b x
---
info: 'Factoring.enduring_sound_or_distinguishable_collision' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Factoring.enduring_sound_or_distinguishable_collision

/--
info: @Factoring.deployed_instance : ∀ {R Comm : Type} {G : Factoring.Growth R} {X : Type} (κ : R → Comm),
  ((∃ Γ, Γ.C = κ) → Factoring.Cohesive G κ) ∧
    (Factoring.Transitive G.grow → Factoring.Cohesive G κ → ∃ Γ, Γ.C = κ) ∧
      (∀ (Γ : Factoring.Commitment G Comm),
          Γ.C = κ →
            ∀ {W : Type} {Chk : R → W → Prop} {φ : R → X → Prop},
              (∀ (w : R) (ξ : X), φ w ξ ↔ ∃ t, Chk w t) →
                Factoring.Monotone G φ → ∀ (w : R) (ξ : X), (∃ c, Factoring.enduringVerifier Γ Chk (Γ.C w) c) ↔ φ w ξ) ∧
        ∀ {W : Type} {Chk : R → W → Prop} {φ : R → X → Prop},
          (∀ (w : R) (ξ : X), φ w ξ ↔ ∃ t, Chk w t) →
            Factoring.Monotone G φ →
              ∀ (x₀ x x' : R) (t : W) (a b : R) (ξ : X),
                Chk x₀ t ∧ Factoring.preimageVC G κ (κ x₀) (κ x) (a, b) →
                  G.grow x x' → ¬φ x' ξ → κ a = κ x₀ ∧ ¬Factoring.NbhdEq G a x₀ ∨ κ b = κ x ∧ ¬Factoring.NbhdEq G b x
---
info: 'Factoring.deployed_instance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Factoring.deployed_instance

/--
info: @Factoring.presence_endures_iff_erases_nothing : ∀ {Entry Context : Type} [Nonempty Context]
  (G : Factoring.Growth (Factoring.Record Entry)) {Comm : Type} (κ : Factoring.Record Entry → Comm),
  Factoring.Cohesive G κ →
    (Factoring.ErasesNothing G ↔
      ∀ (e : Entry), Factoring.Verifiable Factoring.oracle () κ G.grow (Factoring.present Context e))
---
info: 'Factoring.presence_endures_iff_erases_nothing' depends on axioms: [Classical.choice]
-/
#guard_msgs in
#flagship Factoring.presence_endures_iff_erases_nothing

/--
info: @Factoring.enduring_le_iff_star_le : ∀ {R X : Type} [Nonempty X] (G G' : Factoring.Growth R),
  (∀ (φ : R → X → Prop), Factoring.Determined φ → Factoring.Monotone G' φ → Factoring.Monotone G φ) ↔
    ∀ (w w' : R), G.star w w' → G'.star w w'
---
info: 'Factoring.enduring_le_iff_star_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Factoring.enduring_le_iff_star_le

/--
info: @Factoring.enduring_eq_iff_star_eq : ∀ {R X : Type} [Nonempty X] (G G' : Factoring.Growth R),
  (∀ (φ : R → X → Prop), Factoring.Determined φ → (Factoring.Monotone G φ ↔ Factoring.Monotone G' φ)) ↔
    ∀ (w w' : R), G.star w w' ↔ G'.star w w'
---
info: 'Factoring.enduring_eq_iff_star_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Factoring.enduring_eq_iff_star_eq

/--
info: @Factoring.inclGrowth_star_iff : ∀ {Entry : Type} {w w' : Factoring.Record Entry},
  (Factoring.inclGrowth Entry).star w w' ↔ Factoring.Incl w w'
---
info: 'Factoring.inclGrowth_star_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Factoring.inclGrowth_star_iff

/--
info: @Factoring.incl_upset_iff_presence : ∀ {Entry Context : Type} (x y : Factoring.Record Entry) (ξ : Context),
  Factoring.Incl x y ↔ ∀ e ∈ x, Factoring.present Context e y ξ
---
info: 'Factoring.incl_upset_iff_presence' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Factoring.incl_upset_iff_presence

/--
info: @Factoring.prefix_commitment_binds : ∀ {Entry Comm : Type}
  (Γ : Factoring.Commitment (Factoring.prefixGrowth Entry) Comm) (w w' : Factoring.Record Entry),
  Γ.C w = Γ.C w' → w = w'
---
info: 'Factoring.prefix_commitment_binds' does not depend on any axioms
-/
#guard_msgs in
#flagship Factoring.prefix_commitment_binds

/--
info: @Factoring.prefix_cohesive_iff_binding : ∀ {Entry Comm : Type} (κ : Factoring.Record Entry → Comm),
  (Factoring.Cohesive (Factoring.prefixGrowth Entry) κ ↔ Factoring.Binding κ) ∧ (Factoring.Binding κ ↔ ∃ Γ, Γ.C = κ)
---
info: 'Factoring.prefix_cohesive_iff_binding' depends on axioms: [propext]
-/
#guard_msgs in
#flagship Factoring.prefix_cohesive_iff_binding

/--
info: @Log.idCommitment : {Entry : Type} → Factoring.Commitment (Factoring.prefixGrowth Entry) (Factoring.Record Entry)
---
info: 'Log.idCommitment' does not depend on any axioms
-/
#guard_msgs in
#flagship Log.idCommitment

/--
info: @Factoring.no_uniform_soundness_over_bool : ∀ {Entry : Type} (e : Entry) (Cw : Factoring.Record Entry → Bool),
  (∀ (ψ : Factoring.Record Entry → Prop),
      ∃ Proof V,
        (∀ (w : Factoring.Record Entry), ψ w → ∃ c, V (Cw w) c) ∧
          ∀ (w : Factoring.Record Entry) (c : Proof), V (Cw w) c → ψ w) →
    False
---
info: 'Factoring.no_uniform_soundness_over_bool' depends on axioms: [propext]
-/
#guard_msgs in
#flagship Factoring.no_uniform_soundness_over_bool

/-! ### Part 3: what happens to a claim under operations? -/

/--
info: @Factoring.record_more_keeps : ∀ {R X D D' : Type} {o : R → X → D} {o' : R → X → D'} (f : R × D' → D),
  (∀ (w : R) (ξ : X), o w ξ = f (w, o' w ξ)) →
    ∀ {φ : R → X → Prop}, Factoring.DeterminedUnder o φ → Factoring.DeterminedUnder o' φ
---
info: 'Factoring.record_more_keeps' does not depend on any axioms
-/
#guard_msgs in
#flagship Factoring.record_more_keeps

/--
info: @Factoring.record_more_keeps_certifiable : ∀ {R X D D' : Type} {S : Factoring.Stratum},
  S.Closed →
    ∀ {eR : S.Enc R} {eD : S.Enc D} {eD' : S.Enc D'} {o : R → X → D} {o' : R → X → D'} (f : R × D' → D),
      S.Fn (S.prod eR eD') eD f →
        (∀ (w : R) (ξ : X), o w ξ = f (w, o' w ξ)) →
          ∀ {φ : R → X → Prop}, Factoring.CertifiableUnder S eR eD o φ → Factoring.CertifiableUnder S eR eD' o' φ
---
info: 'Factoring.record_more_keeps_certifiable' does not depend on any axioms
-/
#guard_msgs in
#flagship Factoring.record_more_keeps_certifiable

/--
info: @Factoring.record_more_gains : ∀ {R X D D' : Type} {o : R → X → D} {o' : R → X → D'} {w : R} {ξ ξ' : X},
  o w ξ = o w ξ' → o' w ξ ≠ o' w ξ' → ∃ φ, Factoring.DeterminedUnder o' φ ∧ ¬Factoring.DeterminedUnder o φ
---
info: 'Factoring.record_more_gains' does not depend on any axioms
-/
#guard_msgs in
#flagship Factoring.record_more_gains

/--
info: @Factoring.certifiableUnder_iff_given : ∀ {R X D : Type} {S : Factoring.Stratum},
  S.Closed →
    ∀ {eR : S.Enc R} {eX : S.Enc X} {eD : S.Enc D} {o : R → X → D},
      (S.Fn (S.prod eR eX) eD fun p ↦ o p.1 p.2) →
        (S.Dec (S.prod eD eD) fun p ↦ p.1 = p.2) →
          ∀ {φ : R → X → Prop},
            Factoring.DeterminedUnder o φ →
              (Factoring.CertifiableUnder S eR eD o φ ↔ Factoring.CertifiableGiven S eR eX φ)
---
info: 'Factoring.certifiableUnder_iff_given' does not depend on any axioms
-/
#guard_msgs in
#flagship Factoring.certifiableUnder_iff_given

/--
info: @Factoring.certifiable_iff_det_given_at : ∀ {R X : Type} {S : Factoring.Stratum},
  S.Closed →
    ∀ {eR : S.Enc R} (eX : S.Enc X) {φ : R → X → Prop},
      Factoring.Certifiable S eR φ ↔ Factoring.Determined φ ∧ Factoring.CertifiableGiven S eR eX φ
---
info: 'Factoring.certifiable_iff_det_given_at' does not depend on any axioms
-/
#guard_msgs in
#flagship Factoring.certifiable_iff_det_given_at

/--
info: @Factoring.characterization_given : ∀ {R X : Type} {S : Factoring.Stratum},
  S.Closed →
    ∀ {G : Factoring.Growth R} {Comm : Type} {eR : S.Enc R} {eC : S.Enc Comm} (eX : S.Enc X)
      (Γ : Factoring.Commitment G Comm) (eπ : S.Enc Γ.VCProof),
      S.Fn eR eC Γ.C →
        (S.Dec (S.prod eC (S.prod eC eπ)) fun p ↦ Γ.VC p.1 p.2.1 p.2.2) →
          ∀ (φ : R → X → Prop),
            Factoring.Verifiable S eC Γ.C G.grow φ ↔
              Factoring.Determined φ ∧ Factoring.CertifiableGiven S eR eX φ ∧ Factoring.Monotone G φ
---
info: 'Factoring.characterization_given' depends on axioms: [propext]
-/
#guard_msgs in
#flagship Factoring.characterization_given

/--
info: @Factoring.characterization_cohesive : ∀ {R X : Type} {S : Factoring.Stratum},
  S.Closed →
    ∀ {G : Factoring.Growth R} {Comm : Type} {eR : S.Enc R} {eC : S.Enc Comm} (eX : S.Enc X) (κ : R → Comm),
      S.Fn eR eC κ →
        (S.Dec (S.prod eC eC) fun p ↦ p.1 = p.2) →
          Factoring.Cohesive G κ →
            ∀ (φ : R → X → Prop),
              Factoring.Verifiable S eC κ G.grow φ ↔
                Factoring.Determined φ ∧ Factoring.CertifiableGiven S eR eX φ ∧ Factoring.Monotone G φ
---
info: 'Factoring.characterization_cohesive' depends on axioms: [propext]
-/
#guard_msgs in
#flagship Factoring.characterization_cohesive

/--
info: @Factoring.verifiable_iff_certifiable_monotone : ∀ {R X : Type} {S : Factoring.Stratum},
  S.Closed →
    ∀ {G : Factoring.Growth R} {Comm : Type} {eR : S.Enc R} {eC : S.Enc Comm} (κ : R → Comm),
      S.Fn eR eC κ →
        (S.Dec (S.prod eC eC) fun p ↦ p.1 = p.2) →
          Factoring.Cohesive G κ →
            ∀ (φ : R → X → Prop),
              Factoring.Verifiable S eC κ G.grow φ ↔ Factoring.Certifiable S eR φ ∧ Factoring.Monotone G φ
---
info: 'Factoring.verifiable_iff_certifiable_monotone' does not depend on any axioms
-/
#guard_msgs in
#flagship Factoring.verifiable_iff_certifiable_monotone

/--
info: @Factoring.verifiable_positive_closure : ∀ {R X : Type} {S : Factoring.Stratum},
  S.Closed →
    ∀ {G : Factoring.Growth R} {Comm : Type} {eR : S.Enc R} {eC : S.Enc Comm} (Γ : Factoring.Commitment G Comm)
      (eπ : S.Enc Γ.VCProof),
      S.Fn eR eC Γ.C →
        (S.Dec (S.prod eC (S.prod eC eπ)) fun p ↦ Γ.VC p.1 p.2.1 p.2.2) →
          (∀ (φ ψ : R → X → Prop),
              Factoring.Verifiable S eC Γ.C G.grow φ →
                Factoring.Verifiable S eC Γ.C G.grow ψ →
                  Factoring.Verifiable S eC Γ.C G.grow (Factoring.Claim.and φ ψ)) ∧
            (Factoring.CertifiableOr S eR →
                ∀ (φ ψ : R → X → Prop),
                  Factoring.Verifiable S eC Γ.C G.grow φ →
                    Factoring.Verifiable S eC Γ.C G.grow ψ →
                      Factoring.Verifiable S eC Γ.C G.grow (Factoring.Claim.or φ ψ)) ∧
              (∀ (ρ : R → R → Prop),
                  (S.Dec (S.prod eR eR) fun p ↦ ρ p.1 p.2) →
                    (∀ (w w' w'' : R), ρ w w' → G.grow w' w'' → ρ w w'') →
                      ∀ (φ : R → X → Prop),
                        Factoring.Certifiable S eR φ → Factoring.Verifiable S eC Γ.C G.grow (Factoring.image ρ φ)) ∧
                ∀ {R' : Type} {G' : Factoring.Growth R'} {Comm' : Type} {eR' : S.Enc R'} {eC' : S.Enc Comm'}
                  (Γ' : Factoring.Commitment G' Comm') (eπ' : S.Enc Γ'.VCProof),
                  S.Fn eR' eC' Γ'.C →
                    (S.Dec (S.prod eC' (S.prod eC' eπ')) fun p ↦ Γ'.VC p.1 p.2.1 p.2.2) →
                      ∀ (f : R' → R),
                        S.Fn eR' eR f →
                          (∀ (w w' : R'), G'.grow w w' → G.grow (f w) (f w')) →
                            ∀ (φ : R → X → Prop),
                              Factoring.Verifiable S eC Γ.C G.grow φ →
                                Factoring.Verifiable S eC' Γ'.C G'.grow (Factoring.reindex f φ)
---
info: 'Factoring.verifiable_positive_closure' depends on axioms: [propext]
-/
#guard_msgs in
#flagship Factoring.verifiable_positive_closure

/--
info: @Factoring.Profile.Holds.and : ∀ {R X : Type} {S : Factoring.Stratum} {eR : S.Enc R} {eX : S.Enc X}
  {G : Factoring.Growth R},
  S.Closed →
    ∀ {a b : Factoring.Profile} {φ ψ : R → X → Prop},
      Factoring.Profile.Holds eR eX G a φ →
        Factoring.Profile.Holds eR eX G b ψ → Factoring.Profile.Holds eR eX G (a.meet b) (Factoring.Claim.and φ ψ)
---
info: 'Factoring.Profile.Holds.and' depends on axioms: [propext]
-/
#guard_msgs in
#flagship Factoring.Profile.Holds.and

/--
info: @Factoring.Profile.Holds.or : ∀ {R X : Type} {S : Factoring.Stratum} {eR : S.Enc R} {eX : S.Enc X}
  {G : Factoring.Growth R},
  Factoring.CertifiableOr S (S.prod eR eX) →
    ∀ {a b : Factoring.Profile} {φ ψ : R → X → Prop},
      Factoring.Profile.Holds eR eX G a φ →
        Factoring.Profile.Holds eR eX G b ψ → Factoring.Profile.Holds eR eX G (a.meet b) (Factoring.Claim.or φ ψ)
---
info: 'Factoring.Profile.Holds.or' depends on axioms: [propext]
-/
#guard_msgs in
#flagship Factoring.Profile.Holds.or

/--
info: @Factoring.Profile.Holds.not : ∀ {R X : Type} {S : Factoring.Stratum} {eR : S.Enc R} {eX : S.Enc X}
  {G : Factoring.Growth R} {a : Factoring.Profile} {φ : R → X → Prop},
  Factoring.Profile.Holds eR eX G a φ → Factoring.Profile.Holds eR eX G a.neg (Factoring.Claim.not φ)
---
info: 'Factoring.Profile.Holds.not' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Factoring.Profile.Holds.not

/--
info: @Factoring.exact_not_rule : ∀ {R X : Type} (S : Factoring.Stratum) (eR : S.Enc R) (G : Factoring.Growth R),
  ∃ f,
    ∀ (φ : R → X → Prop),
      (Factoring.conditions S eR G (Factoring.Claim.not φ),
          (Factoring.conditions S eR G (Factoring.Claim.not (Factoring.Claim.not φ))).2) =
        f (Factoring.conditions S eR G φ, (Factoring.conditions S eR G (Factoring.Claim.not φ)).2)
---
info: 'Factoring.exact_not_rule' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Factoring.exact_not_rule

/--
info: @Factoring.and_det_summary_injective : ∀ {R X B : Type},
  (∃ ξ ξ', ξ ≠ ξ') →
    ∀ (β : (R → X → Prop) → B) (g : B → B → Prop),
      (∀ (φ ψ : R → X → Prop), Factoring.Determined (Factoring.Claim.and φ ψ) ↔ g (β φ) (β ψ)) → Function.Injective β
---
info: 'Factoring.and_det_summary_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Factoring.and_det_summary_injective

/--
info: @Factoring.and_mono_summary_injective : ∀ {R X B : Type} (G : Factoring.Growth R),
  (∀ (w : R), ∃ w', G.grow w w' ∧ w' ≠ w) →
    ∀ (β : (R → X → Prop) → B) (g : B → B → Prop),
      (∀ (φ ψ : R → X → Prop), Factoring.Monotone G (Factoring.Claim.and φ ψ) ↔ g (β φ) (β ψ)) → Function.Injective β
---
info: 'Factoring.and_mono_summary_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Factoring.and_mono_summary_injective

/--
info: @Factoring.or_det_summary_injective : ∀ {R X B : Type},
  (∃ ξ ξ', ξ ≠ ξ') →
    ∀ (β : (R → X → Prop) → B) (g : B → B → Prop),
      (∀ (φ ψ : R → X → Prop), Factoring.Determined (Factoring.Claim.or φ ψ) ↔ g (β φ) (β ψ)) → Function.Injective β
---
info: 'Factoring.or_det_summary_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Factoring.or_det_summary_injective

/--
info: @Factoring.no_exact_rule : ∀ {Entry Context : Type} (S : Factoring.Stratum) (eR : S.Enc (Factoring.Record Entry)),
  (∃ ξ ξ', ξ ≠ ξ') →
    ∀ (e : Entry),
      (¬∃ f,
            ∀ (φ ψ : Factoring.Claim Entry Context),
              Factoring.conditions S eR (Factoring.prefixGrowth Entry) (Factoring.Claim.and φ ψ) =
                f (Factoring.conditions S eR (Factoring.prefixGrowth Entry) φ)
                  (Factoring.conditions S eR (Factoring.prefixGrowth Entry) ψ)) ∧
        (¬∃ f,
              ∀ (φ ψ : Factoring.Claim Entry Context),
                Factoring.conditions S eR (Factoring.prefixGrowth Entry) (Factoring.Claim.or φ ψ) =
                  f (Factoring.conditions S eR (Factoring.prefixGrowth Entry) φ)
                    (Factoring.conditions S eR (Factoring.prefixGrowth Entry) ψ)) ∧
          ¬∃ f,
              ∀ (φ : Factoring.Claim Entry Context),
                Factoring.conditions S eR (Factoring.prefixGrowth Entry) (Factoring.Claim.not φ) =
                  f (Factoring.conditions S eR (Factoring.prefixGrowth Entry) φ)
---
info: 'Factoring.no_exact_rule' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Factoring.no_exact_rule

/-! ### Part 4: when verification fails, whom must you trust?

The eight settings of `non_crossing` and the four lines of a design are
pinned here, each with only its own premises; that is the claim D3 of
`Checks.Directions` states. -/

/--
info: @Factoring.record_all_least_owed : ∀ {R X D : Type} {S : Factoring.Stratum} (G : Factoring.Growth R) {A : Type}
  {eR : S.Enc R} {eX : S.Enc X} (rec : R → X → A) (d : R × A → D) (φ : R → X → Prop) (f : Factoring.Factor),
  Factoring.OwesUnder S eR eX G rec φ f → Factoring.OwesUnder S eR eX G (fun w ξ ↦ d (w, rec w ξ)) φ f
---
info: 'Factoring.record_all_least_owed' does not depend on any axioms
-/
#guard_msgs in
#flagship Factoring.record_all_least_owed

/--
info: @Factoring.owesUnder_const_iff : ∀ {R X : Type} {S : Factoring.Stratum} {G : Factoring.Growth R} {eR : S.Enc R}
  {eX : S.Enc X} {φ : R → X → Prop} {k : Factoring.Factor},
  Factoring.OwesUnder S eR eX G (fun x x_1 ↦ ()) φ k ↔ Factoring.Owes S eR eX G φ k
---
info: 'Factoring.owesUnder_const_iff' does not depend on any axioms
-/
#guard_msgs in
#flagship Factoring.owesUnder_const_iff

/--
info: @Factoring.Cohesive.withCtx : ∀ {R X : Type} {G : Factoring.Growth R} {Comm : Type} {κ : R → Comm},
  Factoring.Cohesive G κ → Factoring.Cohesive (Factoring.withCtx G) fun p ↦ (κ p.1, p.2)
---
info: 'Factoring.Cohesive.withCtx' does not depend on any axioms
-/
#guard_msgs in
#flagship Factoring.Cohesive.withCtx

/--
info: @Factoring.cohesive_withCtx_iff : ∀ {R X : Type} [Nonempty X] {G : Factoring.Growth R} {Comm : Type} (κ : R → Comm),
  (Factoring.Cohesive (Factoring.withCtx G) fun p ↦ (κ p.1, p.2)) ↔ Factoring.Cohesive G κ
---
info: 'Factoring.cohesive_withCtx_iff' depends on axioms: [propext]
-/
#guard_msgs in
#flagship Factoring.cohesive_withCtx_iff

/--
info: @Factoring.Stratum.Closed.dec_eq_prod : ∀ {S : Factoring.Stratum},
  S.Closed →
    ∀ {A B : Type} {eA : S.Enc A} {eB : S.Enc B},
      (S.Dec (S.prod eA eA) fun p ↦ p.1 = p.2) →
        (S.Dec (S.prod eB eB) fun p ↦ p.1 = p.2) → S.Dec (S.prod (S.prod eA eB) (S.prod eA eB)) fun p ↦ p.1 = p.2
---
info: 'Factoring.Stratum.Closed.dec_eq_prod' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#flagship Factoring.Stratum.Closed.dec_eq_prod

/--
info: @Factoring.non_crossing_hidden_S_eq : ∀ {R X : Type} {S : Factoring.Stratum} {Comm : Type} {eR : S.Enc R}
  {eC : S.Enc Comm},
  S.Closed →
    ∀ (C : R → Comm),
      S.Fn eR eC C →
        Factoring.Cohesive (Factoring.discrete R) C →
          (S.Dec (S.prod eC eC) fun p ↦ p.1 = p.2) →
            ∀ (φ : R → X → Prop), Factoring.Verifiable S eC C Eq φ ↔ Factoring.Certifiable S eR φ
---
info: 'Factoring.non_crossing_hidden_S_eq' does not depend on any axioms
-/
#guard_msgs in
#flagship Factoring.non_crossing_hidden_S_eq

/--
info: @Factoring.non_crossing_hidden_oracle_G : ∀ {R X : Type} {G : Factoring.Growth R} {Comm : Type} (κ : R → Comm),
  Factoring.Cohesive G κ →
    ∀ (φ : R → X → Prop),
      Factoring.Verifiable Factoring.oracle PUnit.unit κ G.grow φ ↔ Factoring.Determined φ ∧ Factoring.Monotone G φ
---
info: 'Factoring.non_crossing_hidden_oracle_G' does not depend on any axioms
-/
#guard_msgs in
#flagship Factoring.non_crossing_hidden_oracle_G

/--
info: @Factoring.non_crossing_hidden_oracle_eq : ∀ {R X Comm : Type} (C : R → Comm),
  Factoring.Cohesive (Factoring.discrete R) C →
    ∀ (φ : R → X → Prop), Factoring.Verifiable Factoring.oracle PUnit.unit C Eq φ ↔ Factoring.Determined φ
---
info: 'Factoring.non_crossing_hidden_oracle_eq' does not depend on any axioms
-/
#guard_msgs in
#flagship Factoring.non_crossing_hidden_oracle_eq

/--
info: @Factoring.non_crossing_recorded_S_G : ∀ {R X : Type} {S : Factoring.Stratum} {G : Factoring.Growth R} {Comm : Type}
  {eR : S.Enc R} {eX : S.Enc X} {eC : S.Enc Comm},
  S.Closed →
    ∀ (κ : R → Comm),
      S.Fn eR eC κ →
        (S.Dec (S.prod eC eC) fun p ↦ p.1 = p.2) →
          (S.Dec (S.prod eX eX) fun p ↦ p.1 = p.2) →
            Factoring.Cohesive G κ →
              ∀ (φ : R → X → Prop),
                Factoring.Verifiable S (S.prod eC eX) (fun p ↦ (κ p.1, p.2)) (Factoring.withCtx G).grow
                    (Factoring.recorded φ) ↔
                  Factoring.CertifiableGiven S eR eX φ ∧ Factoring.Monotone G φ
---
info: 'Factoring.non_crossing_recorded_S_G' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#flagship Factoring.non_crossing_recorded_S_G

/--
info: @Factoring.non_crossing_recorded_S_eq : ∀ {R X : Type} {S : Factoring.Stratum} {Comm : Type} {eR : S.Enc R}
  {eX : S.Enc X} {eC : S.Enc Comm},
  S.Closed →
    ∀ (C : R → Comm),
      S.Fn eR eC C →
        Factoring.Cohesive (Factoring.discrete R) C →
          (S.Dec (S.prod eC eC) fun p ↦ p.1 = p.2) →
            (S.Dec (S.prod eX eX) fun p ↦ p.1 = p.2) →
              ∀ (φ : R → X → Prop),
                Factoring.Verifiable S (S.prod eC eX) (fun p ↦ (C p.1, p.2)) Eq (Factoring.recorded φ) ↔
                  Factoring.CertifiableGiven S eR eX φ
---
info: 'Factoring.non_crossing_recorded_S_eq' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#flagship Factoring.non_crossing_recorded_S_eq

/--
info: @Factoring.non_crossing_recorded_oracle_G : ∀ {R X : Type} {G : Factoring.Growth R} {Comm : Type} (κ : R → Comm),
  Factoring.Cohesive G κ →
    ∀ (φ : R → X → Prop),
      Factoring.Verifiable Factoring.oracle PUnit.unit (fun p ↦ (κ p.1, p.2)) (Factoring.withCtx G).grow
          (Factoring.recorded φ) ↔
        Factoring.Monotone G φ
---
info: 'Factoring.non_crossing_recorded_oracle_G' does not depend on any axioms
-/
#guard_msgs in
#flagship Factoring.non_crossing_recorded_oracle_G

/--
info: @Factoring.non_crossing_recorded_oracle_eq : ∀ {R X Comm : Type} (C : R → Comm),
  Factoring.Cohesive (Factoring.discrete R) C →
    ∀ (φ : R → X → Prop),
      Factoring.Verifiable Factoring.oracle PUnit.unit (fun p ↦ (C p.1, p.2)) Eq (Factoring.recorded φ) ↔ True
---
info: 'Factoring.non_crossing_recorded_oracle_eq' does not depend on any axioms
-/
#guard_msgs in
#flagship Factoring.non_crossing_recorded_oracle_eq

/--
info: @Factoring.non_crossing : ∀ {R X : Type} {S : Factoring.Stratum} {G : Factoring.Growth R} {Comm : Type} {eR : S.Enc R}
  {eX : S.Enc X} {eC : S.Enc Comm} (κ : R → Comm) (φ : R → X → Prop),
  (S.Closed →
      S.Fn eR eC κ →
        (S.Dec (S.prod eC eC) fun p ↦ p.1 = p.2) →
          Factoring.Cohesive G κ →
            (Factoring.Verifiable S eC κ G.grow φ ↔ Factoring.Certifiable S eR φ ∧ Factoring.Monotone G φ)) ∧
    (S.Closed →
        S.Fn eR eC κ →
          Factoring.Cohesive (Factoring.discrete R) κ →
            (S.Dec (S.prod eC eC) fun p ↦ p.1 = p.2) →
              (Factoring.Verifiable S eC κ Eq φ ↔ Factoring.Certifiable S eR φ)) ∧
      (Factoring.Cohesive G κ →
          (Factoring.Verifiable Factoring.oracle () κ G.grow φ ↔ Factoring.Determined φ ∧ Factoring.Monotone G φ)) ∧
        (Factoring.Cohesive (Factoring.discrete R) κ →
            (Factoring.Verifiable Factoring.oracle () κ Eq φ ↔ Factoring.Determined φ)) ∧
          (S.Closed →
              S.Fn eR eC κ →
                (S.Dec (S.prod eC eC) fun p ↦ p.1 = p.2) →
                  (S.Dec (S.prod eX eX) fun p ↦ p.1 = p.2) →
                    Factoring.Cohesive G κ →
                      (Factoring.Verifiable S (S.prod eC eX) (fun p ↦ (κ p.1, p.2)) (Factoring.withCtx G).grow
                          (Factoring.recorded φ) ↔
                        Factoring.CertifiableGiven S eR eX φ ∧ Factoring.Monotone G φ)) ∧
            (S.Closed →
                S.Fn eR eC κ →
                  Factoring.Cohesive (Factoring.discrete R) κ →
                    (S.Dec (S.prod eC eC) fun p ↦ p.1 = p.2) →
                      (S.Dec (S.prod eX eX) fun p ↦ p.1 = p.2) →
                        (Factoring.Verifiable S (S.prod eC eX) (fun p ↦ (κ p.1, p.2)) Eq (Factoring.recorded φ) ↔
                          Factoring.CertifiableGiven S eR eX φ)) ∧
              (Factoring.Cohesive G κ →
                  (Factoring.Verifiable Factoring.oracle () (fun p ↦ (κ p.1, p.2)) (Factoring.withCtx G).grow
                      (Factoring.recorded φ) ↔
                    Factoring.Monotone G φ)) ∧
                (Factoring.Cohesive (Factoring.discrete R) κ →
                  (Factoring.Verifiable Factoring.oracle () (fun p ↦ (κ p.1, p.2)) Eq (Factoring.recorded φ) ↔ True))
---
info: 'Factoring.non_crossing' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#flagship Factoring.non_crossing

/--
info: @Factoring.verdictC_iff : ∀ {R X : Type} {S : Factoring.Stratum} {Comm : Type} (G : Factoring.Growth R) (κ : R → Comm)
  (eC : S.Enc Comm) (eX : S.Enc X) (s : Factoring.Setting) (φ : R → X → Prop),
  Factoring.verdictC G κ eC eX s φ ↔ Factoring.verdictAt G κ eC eX s φ
---
info: 'Factoring.verdictC_iff' does not depend on any axioms
-/
#guard_msgs in
#flagship Factoring.verdictC_iff

/--
info: @Factoring.verdictAt_iff_live : ∀ {R X : Type} {S : Factoring.Stratum} {Comm : Type} (G : Factoring.Growth R)
  (κ : R → Comm) (eR : S.Enc R) (eC : S.Enc Comm) (eX : S.Enc X) (s : Factoring.Setting),
  Factoring.Setting.Premises G κ eR eC eX s →
    ∀ (φ : R → X → Prop),
      Factoring.verdictAt G κ eC eX s φ ↔
        (s.hidden = true → Factoring.Determined φ) ∧
          (s.stratum = true → Factoring.CertifiableGiven S eR eX φ) ∧ (s.growth = true → Factoring.Monotone G φ)
---
info: 'Factoring.verdictAt_iff_live' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#flagship Factoring.verdictAt_iff_live

/--
info: @Factoring.verdictAt_commitment_invariant : ∀ {R X : Type} {S : Factoring.Stratum} {G : Factoring.Growth R}
  {Comm₁ Comm₂ : Type} (κ₁ : R → Comm₁) (κ₂ : R → Comm₂) (eR : S.Enc R) (e₁ : S.Enc Comm₁) (e₂ : S.Enc Comm₂)
  (eX : S.Enc X) (s : Factoring.Setting),
  Factoring.Setting.Premises G κ₁ eR e₁ eX s →
    Factoring.Setting.Premises G κ₂ eR e₂ eX s →
      ∀ (φ : R → X → Prop), Factoring.verdictAt G κ₁ e₁ eX s φ ↔ Factoring.verdictAt G κ₂ e₂ eX s φ
---
info: 'Factoring.verdictAt_commitment_invariant' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#flagship Factoring.verdictAt_commitment_invariant

/--
info: @Factoring.premises_iff : ∀ {R X : Type} {S : Factoring.Stratum} {Comm : Type} (G : Factoring.Growth R) (κ : R → Comm)
  (eR : S.Enc R) (eC : S.Enc Comm) (eX : S.Enc X) (s : Factoring.Setting),
  Factoring.Setting.Premises G κ eR eC eX s ↔ Factoring.Setting.Grant G κ s ∧ Factoring.Setting.Runs κ eR eC eX s
---
info: 'Factoring.premises_iff' does not depend on any axioms
-/
#guard_msgs in
#flagship Factoring.premises_iff

/--
info: Factoring.grant_needed : Factoring.Determined Factoring.isTrue ∧
  ¬Factoring.Setting.Grant Factoring.allGrowth (fun x ↦ ()) { hidden := true, stratum := false, growth := false } ∧
    ¬Factoring.verdictAt Factoring.allGrowth (fun x ↦ ()) PUnit.unit PUnit.unit
        { hidden := true, stratum := false, growth := false } Factoring.isTrue
---
info: 'Factoring.grant_needed' does not depend on any axioms
-/
#guard_msgs in
#flagship Factoring.grant_needed

/--
info: @Factoring.verdictAt_iff_nothing_owed : ∀ {R X : Type} {S : Factoring.Stratum} {Comm : Type} (G : Factoring.Growth R)
  (κ : R → Comm) (eR : S.Enc R) (eC : S.Enc Comm) (eX : S.Enc X) (s : Factoring.Setting),
  Factoring.Setting.Premises G κ eR eC eX s →
    ∀ (φ : R → X → Prop), Factoring.verdictAt G κ eC eX s φ ↔ ∀ (k : Factoring.Factor), ¬Factoring.OwedAt eR eX G s φ k
---
info: 'Factoring.verdictAt_iff_nothing_owed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Factoring.verdictAt_iff_nothing_owed

/--
info: @Factoring.owes_iff_only_fails : ∀ {R X : Type} {S : Factoring.Stratum} {Comm : Type} (G : Factoring.Growth R)
  (κ : R → Comm) (eR : S.Enc R) (eC : S.Enc Comm) (eX : S.Enc X) (k : Factoring.Factor),
  Factoring.Setting.Premises G κ eR eC eX (Factoring.Setting.only k) →
    ∀ (φ : R → X → Prop), Factoring.Owes S eR eX G φ k ↔ ¬Factoring.verdictAt G κ eC eX (Factoring.Setting.only k) φ
---
info: 'Factoring.owes_iff_only_fails' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Factoring.owes_iff_only_fails

/--
info: @Factoring.verdictAt_iff_each_only : ∀ {R X : Type} {S : Factoring.Stratum} {Comm : Type} (G : Factoring.Growth R)
  (κ : R → Comm) (eR : S.Enc R) (eC : S.Enc Comm) (eX : S.Enc X) (s : Factoring.Setting),
  Factoring.Setting.Premises G κ eR eC eX s →
    (∀ (k : Factoring.Factor), s.liveAt k = true → Factoring.Setting.Premises G κ eR eC eX (Factoring.Setting.only k)) →
      ∀ (φ : R → X → Prop),
        Factoring.verdictAt G κ eC eX s φ ↔
          ∀ (k : Factoring.Factor), s.liveAt k = true → Factoring.verdictAt G κ eC eX (Factoring.Setting.only k) φ
---
info: 'Factoring.verdictAt_iff_each_only' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Factoring.verdictAt_iff_each_only

/--
info: @Factoring.Local.represents : ∀ {Φ K : Type} (V : (K → Prop) → Φ → Prop),
  Factoring.Local V → ∀ (S : K → Prop) (φ : Φ), V S φ ↔ ∀ (k : K), S k → ¬Factoring.Local.owed V φ k
---
info: 'Factoring.Local.represents' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Factoring.Local.represents

/--
info: @Factoring.Local.represents_unique : ∀ {Φ K : Type} (V : (K → Prop) → Φ → Prop) (τ : Φ → K → Prop),
  (∀ (S : K → Prop) (φ : Φ), V S φ ↔ ∀ (k : K), S k → ¬τ φ k) → ∀ (φ : Φ) (k : K), τ φ k ↔ Factoring.Local.owed V φ k
---
info: 'Factoring.Local.represents_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Factoring.Local.represents_unique

/--
info: @Factoring.Local.of_represents : ∀ {Φ K : Type} (V : (K → Prop) → Φ → Prop) (τ : Φ → K → Prop),
  (∀ (S : K → Prop) (φ : Φ), V S φ ↔ ∀ (k : K), S k → ¬τ φ k) → Factoring.Local V
---
info: 'Factoring.Local.of_represents' depends on axioms: [propext]
-/
#guard_msgs in
#flagship Factoring.Local.of_represents

/--
info: @Factoring.verdictAt_local : ∀ {R X : Type} {S : Factoring.Stratum} {Comm : Type} (G : Factoring.Growth R)
  (κ : R → Comm) (eR : S.Enc R) (eC : S.Enc Comm) (eX : S.Enc X),
  S.Closed →
    S.Fn eR eC κ →
      Factoring.Cohesive (Factoring.discrete R) κ →
        (S.Dec (S.prod eC eC) fun p ↦ p.1 = p.2) →
          (S.Dec (S.prod eX eX) fun p ↦ p.1 = p.2) →
            Factoring.Local fun S' φ ↦ Factoring.verdictAt G κ eC eX (Factoring.Setting.ofPred S') φ
---
info: 'Factoring.verdictAt_local' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Factoring.verdictAt_local

/--
info: @Factoring.LocalOn.represents : ∀ {Φ K : Type} {A : (K → Prop) → Prop} {V : (K → Prop) → Φ → Prop},
  Factoring.LocalOn A V → ∀ {S' : K → Prop}, A S' → ∀ (φ : Φ), V S' φ ↔ ∀ (k : K), S' k → ¬¬V (fun x ↦ x = k) φ
---
info: 'Factoring.LocalOn.represents' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Factoring.LocalOn.represents

/--
info: @Factoring.LocalOn.represents_unique : ∀ {Φ K : Type} {A : (K → Prop) → Prop} {V : (K → Prop) → Φ → Prop}
  (τ : Φ → K → Prop),
  (∀ (k : K), A fun x ↦ x = k) →
    (∀ (S' : K → Prop), A S' → ∀ (φ : Φ), V S' φ ↔ ∀ (k : K), S' k → ¬τ φ k) →
      ∀ (φ : Φ) (k : K), τ φ k ↔ ¬V (fun x ↦ x = k) φ
---
info: 'Factoring.LocalOn.represents_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Factoring.LocalOn.represents_unique

/--
info: @Factoring.verdictAt_localOn : ∀ {R X : Type} {S : Factoring.Stratum} {Comm : Type} (G : Factoring.Growth R)
  (κ : R → Comm) (eR : S.Enc R) (eC : S.Enc Comm) (eX : S.Enc X),
  Factoring.LocalOn
    (fun S' ↦
      Factoring.Setting.Premises G κ eR eC eX (Factoring.Setting.ofPred S') ∧
        ∀ (k : Factoring.Factor), S' k → Factoring.Setting.Premises G κ eR eC eX (Factoring.Setting.only k))
    fun S' φ ↦ Factoring.verdictAt G κ eC eX (Factoring.Setting.ofPred S') φ
---
info: 'Factoring.verdictAt_localOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Factoring.verdictAt_localOn

/--
info: Factoring.localVector_iff : ∀ (v : Factoring.Setting → Bool),
  (Factoring.LocalVector v ↔
      v { hidden := false, stratum := false, growth := false } = true ∧
        ∀ (s s' : Factoring.Setting), v (s.union s') = (v s && v s')) ∧
    (Factoring.LocalVector v ↔ ∃ p, v = fun s ↦ s.live p) ∧
      ∀ (p : Factoring.Profile),
        (v = fun s ↦ s.live p) →
          p =
            { det := v (Factoring.Setting.only Factoring.Factor.determination),
              given := v (Factoring.Setting.only Factoring.Factor.certifiability),
              mono := v (Factoring.Setting.only Factoring.Factor.monotonicity) }
---
info: 'Factoring.localVector_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#flagship Factoring.localVector_iff

/--
info: @Factoring.three_cover : ∀ {Φ : Type} (τ : Φ → Factoring.Factor → Bool),
  Factoring.Cover τ Factoring.Factor (fun k φ ↦ τ φ k = true) fun k s ↦ s.liveAt k = true
---
info: 'Factoring.three_cover' does not depend on any axioms
-/
#guard_msgs in
#flagship Factoring.three_cover

/--
info: @Factoring.no_two_cover : ∀ {Φ : Type} (τ : Φ → Factoring.Factor → Bool),
  (∀ (k : Factoring.Factor), ∃ φ, τ φ = (Factoring.Setting.only k).liveAt) →
    ∀ (A : Bool → Φ → Prop) (B : Bool → Factoring.Setting → Prop), ¬Factoring.Cover τ Bool A B
---
info: 'Factoring.no_two_cover' depends on axioms: [propext]
-/
#guard_msgs in
#flagship Factoring.no_two_cover

/--
info: @Factoring.three_cover_unique : ∀ {Φ : Type} (τ : Φ → Factoring.Factor → Bool),
  (∀ (k : Factoring.Factor), ∃ φ, τ φ = (Factoring.Setting.only k).liveAt) →
    ∀ (A : Factoring.Factor → Φ → Prop) (B : Factoring.Factor → Factoring.Setting → Prop),
      Factoring.Cover τ Factoring.Factor A B →
        ∀ (k : Factoring.Factor),
          ∃ i, (∀ (φ : Φ), A i φ ↔ τ φ k = true) ∧ ∀ (s : Factoring.Setting), B i s ↔ s.liveAt k = true
---
info: 'Factoring.three_cover_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Factoring.three_cover_unique

/--
info: @Factoring.owes_iff_setting : ∀ {R X : Type} {S : Factoring.Stratum} {G : Factoring.Growth R} {Comm : Type}
  {eR : S.Enc R} {eX : S.Enc X} {eC : S.Enc Comm} (κ : R → Comm) (φ : R → X → Prop),
  (Factoring.Cohesive (Factoring.discrete R) κ →
      (Factoring.Owes S eR eX G φ Factoring.Factor.determination ↔ ¬Factoring.Verifiable Factoring.oracle () κ Eq φ)) ∧
    (S.Closed →
        S.Fn eR eC κ →
          Factoring.Cohesive (Factoring.discrete R) κ →
            (S.Dec (S.prod eC eC) fun p ↦ p.1 = p.2) →
              (S.Dec (S.prod eX eX) fun p ↦ p.1 = p.2) →
                (Factoring.Owes S eR eX G φ Factoring.Factor.certifiability ↔
                  ¬Factoring.Verifiable S (S.prod eC eX) (fun p ↦ (κ p.1, p.2)) Eq (Factoring.recorded φ))) ∧
      (Factoring.Cohesive G κ →
        (Factoring.Owes S eR eX G φ Factoring.Factor.monotonicity ↔
          ¬Factoring.Verifiable Factoring.oracle () (fun p ↦ (κ p.1, p.2)) (Factoring.withCtx G).grow
              (Factoring.recorded φ)))
---
info: 'Factoring.owes_iff_setting' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#flagship Factoring.owes_iff_setting

/--
info: @Factoring.verdictVector_eq_live : ∀ {R X : Type} {S : Factoring.Stratum} {Comm : Type} (G : Factoring.Growth R)
  (κ : R → Comm) (eR : S.Enc R) (eC : S.Enc Comm) (eX : S.Enc X),
  S.Closed →
    S.Fn eR eC κ →
      Factoring.Cohesive (Factoring.discrete R) κ →
        (S.Dec (S.prod eC eC) fun p ↦ p.1 = p.2) →
          (S.Dec (S.prod eX eX) fun p ↦ p.1 = p.2) →
            ∀ (φ : R → X → Prop) (s : Factoring.Setting),
              decide (Factoring.verdictAt G κ eC eX s φ) = s.live (Factoring.profileOf S eR eX G φ)
---
info: 'Factoring.verdictVector_eq_live' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Factoring.verdictVector_eq_live

/--
info: @Factoring.verdicts_iff_profile : ∀ {R X : Type} {S : Factoring.Stratum} {Comm : Type} (G : Factoring.Growth R)
  (κ : R → Comm) (eR : S.Enc R) (eC : S.Enc Comm) (eX : S.Enc X),
  S.Closed →
    S.Fn eR eC κ →
      Factoring.Cohesive (Factoring.discrete R) κ →
        (S.Dec (S.prod eC eC) fun p ↦ p.1 = p.2) →
          (S.Dec (S.prod eX eX) fun p ↦ p.1 = p.2) →
            ∀ (φ ψ : R → X → Prop),
              (∀ (s : Factoring.Setting), Factoring.verdictAt G κ eC eX s φ ↔ Factoring.verdictAt G κ eC eX s ψ) ↔
                Factoring.profileOf S eR eX G φ = Factoring.profileOf S eR eX G ψ
---
info: 'Factoring.verdicts_iff_profile' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Factoring.verdicts_iff_profile

/--
info: @Factoring.verdict_laws_iff_image : ∀ {R X : Type} {S : Factoring.Stratum} {Comm : Type} (G : Factoring.Growth R)
  (κ : R → Comm) (eR : S.Enc R) (eC : S.Enc Comm) (eX : S.Enc X),
  S.Closed →
    S.Fn eR eC κ →
      Factoring.Cohesive (Factoring.discrete R) κ →
        (S.Dec (S.prod eC eC) fun p ↦ p.1 = p.2) →
          (S.Dec (S.prod eX eX) fun p ↦ p.1 = p.2) →
            ∀ (f : (Factoring.Setting → Bool) → Bool),
              (∀ (φ : R → X → Prop), (f fun s ↦ decide (Factoring.verdictAt G κ eC eX s φ)) = true) ↔
                ∀ (p : Factoring.Profile), (∃ φ, Factoring.profileOf S eR eX G φ = p) → (f fun s ↦ s.live p) = true
---
info: 'Factoring.verdict_laws_iff_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Factoring.verdict_laws_iff_image

/--
info: @Factoring.verdictAt_forced : ∀ {R X : Type} {S : Factoring.Stratum} {Comm : Type} (G : Factoring.Growth R)
  (κ : R → Comm) (eR : S.Enc R) (eC : S.Enc Comm) (eX : S.Enc X),
  S.Closed →
    S.Fn eR eC κ →
      Factoring.Cohesive (Factoring.discrete R) κ →
        (S.Dec (S.prod eC eC) fun p ↦ p.1 = p.2) →
          (S.Dec (S.prod eX eX) fun p ↦ p.1 = p.2) →
            ∀ (τ' : (R → X → Prop) → Factoring.Factor → Prop),
              (∀ (s : Factoring.Setting) (φ : R → X → Prop),
                  Factoring.verdictAt G κ eC eX s φ ↔ ∀ (k : Factoring.Factor), s.liveAt k = true → ¬τ' φ k) →
                ∀ (φ : R → X → Prop) (k : Factoring.Factor), τ' φ k ↔ Factoring.Owes S eR eX G φ k
---
info: 'Factoring.verdictAt_forced' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Factoring.verdictAt_forced

/--
info: @Factoring.determination_face : ∀ {R X : Type} {φ : R → X → Prop},
  ¬Factoring.Determined φ →
    ∀ {T : Factoring.Stratum} {Comm' : Type} {e : T.Enc Comm'} (C : R → Comm') {reach : R → R → Prop},
      Factoring.Reflexive reach → ¬Factoring.Verifiable T e C reach φ
---
info: 'Factoring.determination_face' does not depend on any axioms
-/
#guard_msgs in
#flagship Factoring.determination_face

/--
info: @Factoring.growth_face : ∀ {R X : Type} {G : Factoring.Growth R} {φ : R → X → Prop},
  ¬Factoring.Monotone G φ →
    (∀ {T : Factoring.Stratum} {Comm : Type} (e : T.Enc Comm) (C : R → Comm), ¬Factoring.Verifiable T e C G.grow φ) ∧
      ∀ {T : Factoring.Stratum} {Comm : Type} (e : T.Enc Comm) (C : R × X → Comm),
        ¬Factoring.Verifiable T e C (Factoring.withCtx G).grow (Factoring.recorded φ)
---
info: 'Factoring.growth_face' does not depend on any axioms
-/
#guard_msgs in
#flagship Factoring.growth_face

/--
info: @Factoring.stratum_face : ∀ {R X : Type} {S : Factoring.Stratum},
  S.Closed →
    ∀ {eR : S.Enc R} {φ : R → X → Prop},
      (¬Factoring.Certifiable S eR φ →
          ∀ {Comm : Type} (e : S.Enc Comm) (C : R → Comm) {reach : R → R → Prop},
            S.Fn eR e C → (∀ (w : R), reach w w) → ¬Factoring.Verifiable S e C reach φ) ∧
        ∀ (eX : S.Enc X),
          ¬Factoring.CertifiableGiven S eR eX φ →
            ∀ {Comm : Type} (e : S.Enc Comm) (C : R × X → Comm) {reach : R × X → R × X → Prop},
              S.Fn (S.prod eR eX) e C →
                (∀ (p : R × X), reach p p) → ¬Factoring.Verifiable S e C reach (Factoring.recorded φ)
---
info: 'Factoring.stratum_face' does not depend on any axioms
-/
#guard_msgs in
#flagship Factoring.stratum_face

/--
info: @Factoring.design_S_G : ∀ {R X D : Type} {S : Factoring.Stratum},
  S.Closed →
    ∀ {G : Factoring.Growth R} {o : R → X → D} {Comm : Type} {eR : S.Enc R} {eD : S.Enc D} {eC : S.Enc Comm}
      (κ : R × D → Comm),
      S.Fn (S.prod eR eD) eC κ →
        (S.Dec (S.prod eC eC) fun p ↦ p.1 = p.2) →
          Factoring.Cohesive (Factoring.designGrowth G o) κ →
            ∀ (φ : R → X → Prop),
              Factoring.VerifiableUnder S eC κ (Factoring.designGrowth G o).grow o φ ↔
                Factoring.CertifiableUnder S eR eD o φ ∧ Factoring.Monotone G φ
---
info: 'Factoring.design_S_G' does not depend on any axioms
-/
#guard_msgs in
#flagship Factoring.design_S_G

/--
info: @Factoring.design_S_Eq : ∀ {R X D : Type} {S : Factoring.Stratum},
  S.Closed →
    ∀ {o : R → X → D} {Comm : Type} {eR : S.Enc R} {eD : S.Enc D} {eC : S.Enc Comm} (C : R × D → Comm),
      (∀ (p q : R × D), C p = C q → p = q) →
        S.Fn (S.prod eR eD) eC C →
          (S.Dec (S.prod eC eC) fun p ↦ p.1 = p.2) →
            ∀ (φ : R → X → Prop), Factoring.VerifiableUnder S eC C Eq o φ ↔ Factoring.CertifiableUnder S eR eD o φ
---
info: 'Factoring.design_S_Eq' does not depend on any axioms
-/
#guard_msgs in
#flagship Factoring.design_S_Eq

/--
info: @Factoring.design_oracle_G : ∀ {R X D : Type} {G : Factoring.Growth R} {o : R → X → D} {Comm : Type} (κ : R × D → Comm),
  Factoring.Cohesive (Factoring.designGrowth G o) κ →
    ∀ (φ : R → X → Prop),
      Factoring.VerifiableUnder Factoring.oracle () κ (Factoring.designGrowth G o).grow o φ ↔
        Factoring.DeterminedUnder o φ ∧ Factoring.Monotone G φ
---
info: 'Factoring.design_oracle_G' depends on axioms: [propext]
-/
#guard_msgs in
#flagship Factoring.design_oracle_G

/--
info: @Factoring.design_oracle_Eq : ∀ {R X D : Type} {o : R → X → D} {Comm : Type} (C : R × D → Comm),
  (∀ (p q : R × D), C p = C q → p = q) →
    ∀ (φ : R → X → Prop), Factoring.VerifiableUnder Factoring.oracle () C Eq o φ ↔ Factoring.DeterminedUnder o φ
---
info: 'Factoring.design_oracle_Eq' depends on axioms: [propext]
-/
#guard_msgs in
#flagship Factoring.design_oracle_Eq

/--
info: @Factoring.owes_witness_iff : ∀ {R X D : Type} {S : Factoring.Stratum} {G : Factoring.Growth R} {o : R → X → D}
  {eR : S.Enc R} {eX : S.Enc X} {Comm : Type} (C : R × D → Comm),
  (∀ (p q : R × D), C p = C q → p = q) →
    ∀ (φ : R → X → Prop),
      Factoring.OwesUnder S eR eX G o φ Factoring.Factor.determination ↔
        ¬Factoring.VerifiableUnder Factoring.oracle () C Eq o φ
---
info: 'Factoring.owes_witness_iff' depends on axioms: [propext]
-/
#guard_msgs in
#flagship Factoring.owes_witness_iff

/--
info: @Factoring.repair_determination : ∀ {R X : Type} {φ : R → X → Prop},
  ¬Factoring.Determined φ →
    ∀ {T : Factoring.Stratum} {Comm : Type} (e : T.Enc Comm) (C : R → Comm) {reach : R → R → Prop},
      Factoring.Reflexive reach →
        ∀ (φ' : R → X → Prop), Factoring.Verifiable T e C reach φ' → Factoring.Determined φ' ∧ φ' ≠ φ
---
info: 'Factoring.repair_determination' does not depend on any axioms
-/
#guard_msgs in
#flagship Factoring.repair_determination

/--
info: @Factoring.repair_monotone : ∀ {R X : Type} {G : Factoring.Growth R} {φ : R → X → Prop},
  ¬Factoring.Monotone G φ →
    ∀ {T : Factoring.Stratum} {Comm : Type} (e : T.Enc Comm) (C : R → Comm) {Comm' : Type} (e' : T.Enc Comm')
      (C' : R × X → Comm') (φ' : R → X → Prop),
      (Factoring.Verifiable T e C G.grow φ' → Factoring.Monotone G φ' ∧ φ' ≠ φ) ∧
        (Factoring.Verifiable T e' C' (Factoring.withCtx G).grow (Factoring.recorded φ') →
          Factoring.Monotone G φ' ∧ φ' ≠ φ)
---
info: 'Factoring.repair_monotone' does not depend on any axioms
-/
#guard_msgs in
#flagship Factoring.repair_monotone

/--
info: @Factoring.repair_certifiable : ∀ {R X : Type} {S : Factoring.Stratum},
  S.Closed →
    ∀ {eR : S.Enc R} {eX : S.Enc X} {φ : R → X → Prop},
      ¬Factoring.CertifiableGiven S eR eX φ →
        ∀ (φ' : R → X → Prop),
          (∀ {Comm : Type} (e : S.Enc Comm) (C : R → Comm) {reach : R → R → Prop},
              S.Fn eR e C →
                (∀ (w : R), reach w w) →
                  Factoring.Verifiable S e C reach φ' → Factoring.CertifiableGiven S eR eX φ' ∧ φ' ≠ φ) ∧
            ∀ {Comm : Type} (e : S.Enc Comm) (C : R × X → Comm) {reach : R × X → R × X → Prop},
              S.Fn (S.prod eR eX) e C →
                (∀ (p : R × X), reach p p) →
                  Factoring.Verifiable S e C reach (Factoring.recorded φ') →
                    Factoring.CertifiableGiven S eR eX φ' ∧ φ' ≠ φ
---
info: 'Factoring.repair_certifiable' does not depend on any axioms
-/
#guard_msgs in
#flagship Factoring.repair_certifiable

/--
info: @Factoring.asOf_joint_monotone : ∀ {R X : Type} (G : Factoring.Growth R) (φ : R → X → Prop),
  Factoring.UniformPin (Factoring.Monotone (Factoring.withCtx G)) fun w_t ↦ Factoring.asOfStar G w_t φ
---
info: 'Factoring.asOf_joint_monotone' does not depend on any axioms
-/
#guard_msgs in
#flagship Factoring.asOf_joint_monotone

/--
info: @Factoring.asOfStar_verifiable : ∀ {R X : Type} {G : Factoring.Growth R} {Comm : Type} (κ : R → Comm),
  Factoring.Cohesive G κ →
    ∀ (w_t : R) {φ : R → X → Prop},
      Factoring.Determined φ → Factoring.Verifiable Factoring.oracle () κ G.grow (Factoring.asOfStar G w_t φ)
---
info: 'Factoring.asOfStar_verifiable' does not depend on any axioms
-/
#guard_msgs in
#flagship Factoring.asOfStar_verifiable

/--
info: @Factoring.once_least : ∀ {R X : Type} (G : Factoring.Growth R) {φ ψ : R → X → Prop},
  Factoring.Monotone G ψ → (∀ (w : R) (ξ : X), φ w ξ → ψ w ξ) → ∀ (w : R) (ξ : X), Factoring.once G φ w ξ → ψ w ξ
---
info: 'Factoring.once_least' does not depend on any axioms
-/
#guard_msgs in
#flagship Factoring.once_least

/--
info: @Factoring.once_certifiableGiven : ∀ {R X : Type} {S : Factoring.Stratum} (eR : S.Enc R) (eX : S.Enc X),
  S.Closed →
    ∀ {G : Factoring.Growth R},
      (Factoring.Certifiable S (S.prod eR eR) fun p x ↦ G.star p.1 p.2) →
        ∀ {φ : R → X → Prop},
          Factoring.CertifiableGiven S eR eX φ → Factoring.CertifiableGiven S eR eX (Factoring.once G φ)
---
info: 'Factoring.once_certifiableGiven' does not depend on any axioms
-/
#guard_msgs in
#flagship Factoring.once_certifiableGiven

/--
info: @Factoring.once_graph_necessary : ∀ {R : Type} {S : Factoring.Stratum} (eR : S.Enc R),
  S.Closed →
    ∀ (G : Factoring.Growth R),
      (Factoring.CertifiableGiven S eR eR fun w ξ ↦ w = ξ) →
        ((Factoring.CertifiableGiven S eR eR fun w ξ ↦ w = ξ) →
            Factoring.CertifiableGiven S eR eR (Factoring.once G fun w ξ ↦ w = ξ)) →
          Factoring.Certifiable S (S.prod eR eR) fun p x ↦ G.star p.1 p.2
---
info: 'Factoring.once_graph_necessary' does not depend on any axioms
-/
#guard_msgs in
#flagship Factoring.once_graph_necessary

/--
info: @Factoring.conditions_stable_formers : ∀ {R X : Type} {S : Factoring.Stratum} (eR : S.Enc R) (eX : S.Enc X)
  (G : Factoring.Growth R),
  (S.Closed →
      ∀ (a b : Factoring.Profile) (φ ψ : R → X → Prop),
        Factoring.Profile.Holds eR eX G a φ →
          Factoring.Profile.Holds eR eX G b ψ → Factoring.Profile.Holds eR eX G (a.meet b) (Factoring.Claim.and φ ψ)) ∧
    (Factoring.CertifiableOr S (S.prod eR eX) →
        ∀ (a b : Factoring.Profile) (φ ψ : R → X → Prop),
          Factoring.Profile.Holds eR eX G a φ →
            Factoring.Profile.Holds eR eX G b ψ → Factoring.Profile.Holds eR eX G (a.meet b) (Factoring.Claim.or φ ψ)) ∧
      (∀ (a : Factoring.Profile) (φ : R → X → Prop),
          Factoring.Profile.Holds eR eX G a φ → Factoring.Profile.Holds eR eX G a.neg (Factoring.Claim.not φ)) ∧
        (∀ (φ : R → X → Prop), Factoring.Monotone G (Factoring.once G φ)) ∧
          (∀ (φ : R → X → Prop), Factoring.Determined φ → Factoring.Determined (Factoring.once G φ)) ∧
            (S.Closed →
              (Factoring.Certifiable S (S.prod eR eR) fun p x ↦ G.star p.1 p.2) →
                ∀ (φ : R → X → Prop),
                  Factoring.CertifiableGiven S eR eX φ → Factoring.CertifiableGiven S eR eX (Factoring.once G φ))
---
info: 'Factoring.conditions_stable_formers' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Factoring.conditions_stable_formers

/--
info: Factoring.prefix_strict_wf : ∀ (Entry : Type), WellFounded (Factoring.StrictStar (Factoring.prefixGrowth Entry))
---
info: 'Factoring.prefix_strict_wf' depends on axioms: [propext]
-/
#guard_msgs in
#flagship Factoring.prefix_strict_wf

/--
info: @Factoring.or_needed : ∀ {R X : Type} {G : Factoring.Growth R} {S : Factoring.Stratum} {eR : S.Enc R} {eX : S.Enc X},
  (∀ (t : Factoring.Term (Factoring.certHost G S eR eX)), Factoring.Profile.Holds eR eX G t.ty t.den) →
    ∀ {φ ψ : R → X → Prop},
      Factoring.CertifiableGiven S eR eX φ →
        Factoring.CertifiableGiven S eR eX ψ → Factoring.CertifiableGiven S eR eX (Factoring.Claim.or φ ψ)
---
info: 'Factoring.or_needed' does not depend on any axioms
-/
#guard_msgs in
#flagship Factoring.or_needed

/--
info: @Factoring.anchors_interval : ∀ {R X : Type} {G : Factoring.Growth R},
  WellFounded (Factoring.StrictStar G) →
    ∀ {φ : R → X → Prop},
      Factoring.Monotone G φ →
        ∀ (A : R → X → Prop),
          (∀ (w : R) (ξ : X), Factoring.once G A w ξ ↔ φ w ξ) ↔
            (∀ (w : R) (ξ : X), Factoring.minimal G φ w ξ → A w ξ) ∧ ∀ (w : R) (ξ : X), A w ξ → φ w ξ
---
info: 'Factoring.anchors_interval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Factoring.anchors_interval

/--
info: @Factoring.log_anchors_interval : ∀ {Entry Context : Type} {φ : Factoring.Claim Entry Context},
  Factoring.Monotone (Factoring.prefixGrowth Entry) φ →
    ∀ (A : Factoring.Claim Entry Context),
      (∀ (w : Factoring.Record Entry) (ξ : Context), Factoring.once (Factoring.prefixGrowth Entry) A w ξ ↔ φ w ξ) ↔
        (∀ (w : Factoring.Record Entry) (ξ : Context), Factoring.minimal (Factoring.prefixGrowth Entry) φ w ξ → A w ξ) ∧
          ∀ (w : Factoring.Record Entry) (ξ : Context), A w ξ → φ w ξ
---
info: 'Factoring.log_anchors_interval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Factoring.log_anchors_interval

/--
info: @Factoring.cert_mono_eq_once : ∀ {R X : Type} {S : Factoring.Stratum},
  S.Closed →
    ∀ {G : Factoring.Growth R} {eR : S.Enc R},
      (Factoring.Certifiable S (S.prod eR eR) fun p x ↦ G.star p.1 p.2) →
        ∀ (φ : R → X → Prop),
          Factoring.Certifiable S eR φ ∧ Factoring.Monotone G φ ↔
            ∃ A, Factoring.Certifiable S eR A ∧ φ = Factoring.once G A
---
info: 'Factoring.cert_mono_eq_once' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#flagship Factoring.cert_mono_eq_once

/--
info: @Factoring.Term.sound : ∀ {R X : Type} {G : Factoring.Growth R} {S : Factoring.Stratum} {eR : S.Enc R} {eX : S.Enc X}
  {H : Factoring.Host R X G S eR eX},
  S.Closed →
    Factoring.CertifiableOr S (S.prod eR eX) →
      (Factoring.Certifiable S (S.prod eR eR) fun p x ↦ G.star p.1 p.2) →
        ∀ (t : Factoring.Term H), Factoring.Profile.Holds eR eX G t.ty t.den
---
info: 'Factoring.Term.sound' depends on axioms: [propext]
-/
#guard_msgs in
#flagship Factoring.Term.sound

/--
info: @Factoring.all_full : ∀ {R X : Type} {G : Factoring.Growth R} {S : Factoring.Stratum} {eR : S.Enc R} {eX : S.Enc X}
  {H : Factoring.Host R X G S eR eX} (t : Factoring.Term H) (us : List (Factoring.Term H)),
  (Factoring.Term.all us t).ty = Factoring.Profile.full ↔
    t.ty = Factoring.Profile.full ∧ ∀ u ∈ us, u.ty = Factoring.Profile.full
---
info: 'Factoring.all_full' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#flagship Factoring.all_full

/--
info: @Factoring.refuted_verifiable : ∀ {Entry Context : Type} {G : Factoring.Growth (Factoring.Record Entry)},
  Factoring.ErasesNothing G →
    ∀ {Comm : Type} (κ : Factoring.Record Entry → Comm),
      Factoring.Cohesive G κ →
        ∀ (v : Entry) (refutes : Entry → Prop),
          Factoring.Verifiable Factoring.oracle () κ G.grow fun w x ↦ v ∈ w ∧ ∃ e ∈ w, refutes e
---
info: 'Factoring.refuted_verifiable' does not depend on any axioms
-/
#guard_msgs in
#flagship Factoring.refuted_verifiable

/-! ### Part 5: what happens when a claim is carried to another record? -/

/--
info: @Factoring.conservation_determined_iff : ∀ {R R' X : Type} (r : R' → R) (s : R → R'),
  (∀ (w : R), r (s w) = w) → ∀ {φ : R → X → Prop}, Factoring.Determined (Factoring.reindex r φ) ↔ Factoring.Determined φ
---
info: 'Factoring.conservation_determined_iff' depends on axioms: [Quot.sound]
-/
#guard_msgs in
#flagship Factoring.conservation_determined_iff

/--
info: @Factoring.conservation_monotone_iff : ∀ {R R' X : Type} {G : Factoring.Growth R} {G' : Factoring.Growth R'}
  (r : R' → R) (s : R → R'),
  (∀ (w : R), r (s w) = w) →
    (∀ (w w' : R'), G'.grow w w' → G.grow (r w) (r w')) →
      (∀ (w w' : R), G.grow w w' → G'.grow (s w) (s w')) →
        ∀ {φ : R → X → Prop}, Factoring.Monotone G' (Factoring.reindex r φ) ↔ Factoring.Monotone G φ
---
info: 'Factoring.conservation_monotone_iff' depends on axioms: [Quot.sound]
-/
#guard_msgs in
#flagship Factoring.conservation_monotone_iff

/--
info: @Factoring.conservation_certifiable_iff : ∀ {R R' X : Type} {S : Factoring.Stratum},
  S.Closed →
    ∀ {eR : S.Enc R} {eR' : S.Enc R'} (r : R' → R) (s : R → R'),
      (∀ (w : R), r (s w) = w) →
        S.Fn eR' eR r →
          S.Fn eR eR' s →
            ∀ {φ : R → X → Prop}, Factoring.Certifiable S eR' (Factoring.reindex r φ) ↔ Factoring.Certifiable S eR φ
---
info: 'Factoring.conservation_certifiable_iff' depends on axioms: [Quot.sound]
-/
#guard_msgs in
#flagship Factoring.conservation_certifiable_iff

/--
info: @Factoring.forced_of_readsLift : ∀ {EA EB CommA : Type} (embed : CommA → EB),
  (∀ (h h' : CommA), embed h = embed h' → h = h') →
    ∀ (CA : Factoring.Record EA → CommA) {ψ : Factoring.Record EA → Prop} {P : Type} (V : CommA → P → Prop),
      Factoring.ReadsLift embed CA ψ V →
        (∀ (wA : Factoring.Record EA), ψ wA → ∃ c, V (CA wA) c) ∧ Factoring.ImageSound CA ψ V
---
info: 'Factoring.forced_of_readsLift' depends on axioms: [propext]
-/
#guard_msgs in
#flagship Factoring.forced_of_readsLift

/--
info: @Factoring.LiftChain.verifierOf_spec : ∀ {E Comm : Type} {C : Factoring.Record E → Comm} {ψ : Factoring.Record E → Prop}
  (ch : Factoring.LiftChain E Comm C ψ), ch.verifierOf.ImageSound
---
info: 'Factoring.LiftChain.verifierOf_spec' does not depend on any axioms
-/
#guard_msgs in
#flagship Factoring.LiftChain.verifierOf_spec

/--
info: @Factoring.LiftChain.andScheme_enduringSound : ∀ {Context EA CommA EB CommB : Type} {CA : Factoring.Record EA → CommA}
  {ψ : Factoring.Record EA → Prop} {G : Factoring.Growth (Factoring.Record EB)},
  Factoring.ErasesNothing G →
    ∀ (prev : Factoring.LiftChain EA CommA CA ψ) (embed : CommA → EB) {φ : Factoring.Claim EB Context},
      Factoring.Monotone G φ →
        ∀ (W : Type) (Chk : Factoring.Record EB → W → Prop)
          (hChkφ : ∀ (w : Factoring.Record EB) (ξ : Context), φ w ξ ↔ ∃ t, Chk w t) (Γ : Factoring.Commitment G CommB),
          Factoring.EnduringSound G (prev.andScheme embed W Chk hChkφ Γ)
---
info: 'Factoring.LiftChain.andScheme_enduringSound' depends on axioms: [propext]
-/
#guard_msgs in
#flagship Factoring.LiftChain.andScheme_enduringSound

/--
info: @Factoring.enduringScheme_imageSound_iff : ∀ {Context : Type} [inst : Nonempty Context] {R Comm : Type}
  {G : Factoring.Growth R} (Γ : Factoring.Commitment G Comm),
  Factoring.VCImageSound Γ ↔
    ∀ (φ : R → Context → Prop) (hd : Factoring.Determined φ),
      Factoring.Monotone G φ →
        ∀ (W : Type) (Chk : R → W → Prop) (hChk : ∀ (w : R) (ξ : Context), φ w ξ ↔ ∃ t, Chk w t),
          Factoring.ImageSound Γ.C (Factoring.determinedProj φ hd) (Factoring.enduringScheme Γ φ W Chk hChk).V
---
info: 'Factoring.enduringScheme_imageSound_iff' depends on axioms: [Classical.choice]
-/
#guard_msgs in
#flagship Factoring.enduringScheme_imageSound_iff

/--
info: @Factoring.oneView_agreement_undetermined : ∀ {R : Type} (G : Factoring.Growth R) {a b : R},
  ¬Factoring.Consistent G a b → ¬Factoring.Determined fun w ξ ↦ Factoring.Consistent G w ξ
---
info: 'Factoring.oneView_agreement_undetermined' does not depend on any axioms
-/
#guard_msgs in
#flagship Factoring.oneView_agreement_undetermined

/--
info: @Factoring.divergence_monotone : ∀ {R R' X : Type} {G : Factoring.Growth R} {G' : Factoring.Growth R'},
  Factoring.Transitive G.grow →
    Factoring.DownLinear G →
      ∀ (p₁ p₂ : R' → R),
        (∀ (w w' : R'), G'.grow w w' → G.grow (p₁ w) (p₁ w')) →
          (∀ (w w' : R'), G'.grow w w' → G.grow (p₂ w) (p₂ w')) → Factoring.Monotone G' (Factoring.divergeClaim G p₁ p₂)
---
info: 'Factoring.divergence_monotone' does not depend on any axioms
-/
#guard_msgs in
#flagship Factoring.divergence_monotone

/--
info: Factoring.divergence_monotone_needs_downLinear : ∃ G G' p₁ p₂,
  Factoring.Transitive G.grow ∧
    (∀ (w w' : (Bool → Prop) × (Bool → Prop)), G'.grow w w' → G.grow (p₁ w) (p₁ w')) ∧
      (∀ (w w' : (Bool → Prop) × (Bool → Prop)), G'.grow w w' → G.grow (p₂ w) (p₂ w')) ∧
        ¬Factoring.Monotone G' (Factoring.divergeClaim G p₁ p₂)
---
info: 'Factoring.divergence_monotone_needs_downLinear' does not depend on any axioms
-/
#guard_msgs in
#flagship Factoring.divergence_monotone_needs_downLinear

/--
info: @Factoring.neutral_cannot_cure : ∀ {Context : Type} (EntryR New : Type) {φ : Factoring.Claim EntryR Context},
  (¬Factoring.Determined φ → ¬Factoring.Determined (Factoring.erasurePullback EntryR New φ)) ∧
    (¬Factoring.Monotone (Factoring.prefixGrowth EntryR) φ →
      ¬Factoring.Monotone (Factoring.prefixGrowth (Factoring.EntryR' EntryR New))
          (Factoring.erasurePullback EntryR New φ))
---
info: 'Factoring.neutral_cannot_cure' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#flagship Factoring.neutral_cannot_cure

/--
info: @Factoring.no_enduring_scheme_for_view_consistency : ∀ {Entry Context : Type} [Nonempty Context] {T : Factoring.Stratum}
  {Comm : Type} (e : T.Enc Comm) (κ : Factoring.Record Entry → Comm) (tag : Entry → Bool) (e1 e2 : Entry),
  tag e1 = true →
    tag e2 = false →
      e1 ≠ e2 → ¬Factoring.Verifiable T e κ (Factoring.prefixGrowth Entry).grow (Factoring.splitClaim tag)
---
info: 'Factoring.no_enduring_scheme_for_view_consistency' depends on axioms: [propext]
-/
#guard_msgs in
#flagship Factoring.no_enduring_scheme_for_view_consistency

/--
info: @Factoring.oneView_agreement_no_scheme : ∀ {Entry : Type} {e1 e2 : Entry},
  e1 ≠ e2 →
    ∀ {T : Factoring.Stratum} {Comm : Type} {e : T.Enc Comm} (κ : Factoring.Record Entry → Comm),
      ¬Factoring.Verifiable T e κ Eq fun w ξ ↦ Factoring.Consistent (Factoring.prefixGrowth Entry) w ξ
---
info: 'Factoring.oneView_agreement_no_scheme' depends on axioms: [propext]
-/
#guard_msgs in
#flagship Factoring.oneView_agreement_no_scheme

/--
info: @Factoring.divergence_enduring : ∀ {Entry Context Comm : Type} (κ : Factoring.Record Entry → Comm),
  Factoring.Cohesive (Factoring.prefixGrowth Entry) κ →
    ∀ (tag : Entry → Bool),
      Factoring.Verifiable Factoring.oracle () κ (Factoring.prefixGrowth Entry).grow (Factoring.splitDiverge tag)
---
info: 'Factoring.divergence_enduring' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#flagship Factoring.divergence_enduring

/--
info: @Factoring.splitClaim_snapshot : ∀ {Entry Context Comm : Type} (κ : Factoring.Record Entry → Comm),
  Factoring.Cohesive (Factoring.prefixGrowth Entry) κ →
    ∀ (tag : Entry → Bool), Factoring.Verifiable Factoring.oracle () κ Eq (Factoring.splitClaim tag)
---
info: 'Factoring.splitClaim_snapshot' does not depend on any axioms
-/
#guard_msgs in
#flagship Factoring.splitClaim_snapshot

/-! ### Part 6: the log, and the claims with small certificates -/

/--
info: @Log.characterization_oracle : ∀ {Entry Context Comm : Type}
  (Γ : Factoring.Commitment (Factoring.prefixGrowth Entry) Comm) (φ : Factoring.Claim Entry Context),
  Factoring.Verifiable Factoring.oracle () Γ.C (Factoring.prefixGrowth Entry).grow φ ↔
    Factoring.Determined φ ∧ Factoring.Monotone (Factoring.prefixGrowth Entry) φ
---
info: 'Log.characterization_oracle' does not depend on any axioms
-/
#guard_msgs in
#flagship Log.characterization_oracle

/--
info: @Log.snapshot_oracle : ∀ {Entry Context Comm : Type} (Γ : Factoring.Commitment (Factoring.prefixGrowth Entry) Comm)
  (φ : Factoring.Claim Entry Context), Factoring.Verifiable Factoring.oracle () Γ.C Eq φ ↔ Factoring.Determined φ
---
info: 'Log.snapshot_oracle' does not depend on any axioms
-/
#guard_msgs in
#flagship Log.snapshot_oracle

/--
info: @Log.endurance_construction : ∀ {Entry Context Comm : Type}
  (Γ : Factoring.Commitment (Factoring.prefixGrowth Entry) Comm) (φ : Factoring.Claim Entry Context),
  Factoring.Determined φ →
    Factoring.Monotone (Factoring.prefixGrowth Entry) φ →
      Factoring.Verifiable Factoring.oracle () Γ.C (Factoring.prefixGrowth Entry).grow φ
---
info: 'Log.endurance_construction' does not depend on any axioms
-/
#guard_msgs in
#flagship Log.endurance_construction

/--
info: @Log.endurance_iff_monotone : ∀ {Entry Context Comm : Type}
  (Γ : Factoring.Commitment (Factoring.prefixGrowth Entry) Comm) (φ : Factoring.Claim Entry Context),
  Factoring.Determined φ →
    (Factoring.Verifiable Factoring.oracle () Γ.C (Factoring.prefixGrowth Entry).grow φ ↔
      Factoring.Monotone (Factoring.prefixGrowth Entry) φ)
---
info: 'Log.endurance_iff_monotone' does not depend on any axioms
-/
#guard_msgs in
#flagship Log.endurance_iff_monotone

/--
info: @Log.Indexed.isLocalHom_iff_fold : ∀ {Entry M : Type} (Γm : Log.FoldMonoid M) (h : Log.Indexed.Summary M Entry),
  Log.Indexed.IsLocalHom Γm h ↔
    ∃ μ,
      ∀ (w : Factoring.Record Entry) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ List.length w),
        Log.Indexed.indexedFold Γm μ w a b = h a b w hab hb
---
info: 'Log.Indexed.isLocalHom_iff_fold' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#flagship Log.Indexed.isLocalHom_iff_fold

/--
info: Log.Indexed.leak_not_fold : ¬∃ μ,
    ∀ (w : Factoring.Record Bool) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ List.length w),
      Log.Indexed.indexedFold Log.Indexed.xorMonoid μ w a b = Log.Indexed.leak a b w hab hb
---
info: 'Log.Indexed.leak_not_fold' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#flagship Log.Indexed.leak_not_fold

/--
info: @Log.Boundary.representation : ∀ {Entry Comm Val M : Type} (Γm : Log.FoldMonoid M)
  (Γ : Factoring.Commitment (Factoring.prefixGrowth Entry) Comm) (Op : Comm → Log.Window.Block → M → Prop)
  (finalize : ℕ → ℕ → M → Val) (q : Log.Indexed.Summary Val Entry),
  Log.Boundary.QueryLocal q →
    Log.Boundary.Sound Γm Γ Op finalize q →
      Log.Boundary.Complete Γm Γ Op finalize q →
        Log.Boundary.NonOverRevealing Γm Γ Op finalize →
          ∃ hh,
            Log.Indexed.IsLocalHom Γm hh ∧
              ∀ (w : Factoring.Record Entry) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ List.length w),
                q a b w hab hb = finalize a b (hh a b w hab hb)
---
info: 'Log.Boundary.representation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Log.Boundary.representation

/--
info: @Log.Boundary.id_unitNonOverRevealing : ∀ {Entry Comm M : Type} (Γm : Log.FoldMonoid M)
  (Γ : Factoring.Commitment (Factoring.prefixGrowth Entry) Comm) (Op : Comm → Log.Window.Block → M → Prop),
  Log.Boundary.UnitNonOverRevealing Γm Γ Op fun x x_1 m ↦ m
---
info: 'Log.Boundary.id_unitNonOverRevealing' does not depend on any axioms
-/
#guard_msgs in
#flagship Log.Boundary.id_unitNonOverRevealing

/--
info: @Log.Boundary.representation_flat : ∀ {Entry Comm Val M : Type} (Γm : Log.FoldMonoid M)
  (Γ : Factoring.Commitment (Factoring.prefixGrowth Entry) Comm) (Op : Comm → Log.Window.Block → M → Prop)
  (finalize : ℕ → ℕ → M → Val) (q : Log.Indexed.Summary Val Entry),
  (∀ (a b a' b' : ℕ) (w w' : Factoring.Record Entry) (hab : a ≤ b) (hb : b ≤ List.length w) (hab' : a' ≤ b')
      (hb' : b' ≤ List.length w'),
      Log.Indexed.slice w a b = Log.Indexed.slice w' a' b' → q a b w hab hb = q a' b' w' hab' hb') →
    Log.Boundary.Sound Γm Γ Op finalize q →
      Log.Boundary.Complete Γm Γ Op finalize q →
        Log.Boundary.NonOverRevealing Γm Γ Op finalize →
          Log.Boundary.UnitNonOverRevealing Γm Γ Op finalize →
            ∃ μ',
              ∀ (w : Factoring.Record Entry) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ List.length w),
                q a b w hab hb = finalize a b (Log.rangeFold Γm μ' w a b)
---
info: 'Log.Boundary.representation_flat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Log.Boundary.representation_flat

/--
info: @Log.CompactRange.compactMonoid : {D : Type} → (D → D → D) → Log.FoldMonoid (Log.CompactRange.Peaks D)
---
info: 'Log.CompactRange.compactMonoid' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#flagship Log.CompactRange.compactMonoid

/--
info: Log.CompactRange.peak_count_not_flat : ¬∃ M Γm μ f,
    ∀ (w : Factoring.Record Bool) (a b : ℕ),
      a ≤ b →
        b ≤ List.length w →
          f (Log.foldAll Γm μ (Log.Indexed.slice w a b)) =
            (↑(Log.Indexed.indexedFold (Log.CompactRange.compactMonoid xor) (Log.CompactRange.compactMeasure id) w a
                  b)).length
---
info: 'Log.CompactRange.peak_count_not_flat' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#flagship Log.CompactRange.peak_count_not_flat

/--
info: @Log.CompactRange.ValidCompact.prefix_length_le : ∀ {D : Type} {l : List (Log.Window.Block × D)} {b : ℕ},
  Log.CompactRange.ValidCompact l 0 b → l.length ≤ b.log2 + 1
---
info: 'Log.CompactRange.ValidCompact.prefix_length_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Log.CompactRange.ValidCompact.prefix_length_le

/--
info: @Log.Window.windowScheme_certCost : ∀ {Entry M : Type} (Γm : Log.FoldMonoid M) {V Comm : Type}
  (Γ : Factoring.Commitment (Factoring.prefixGrowth Entry) Comm) (Op : Log.Window.BlockOpener Comm M)
  (D : Log.Window.Decomposition) (Context : Type) (μ : Entry × ℕ → M) (finalize : ℕ → ℕ → M → V) (a b : ℕ) (v : V)
  (P : Log.Window.Block → Prop) (hc : Log.Window.OpeningCompleteOn Γm Γ Op μ P)
  (hP : ∀ (a b : ℕ), ∀ blk ∈ D.cover a b, P blk),
  Log.Window.OpeningSound Γm Γ Op μ →
    ∀ (size : M → ℕ) (s : ℕ → ℕ),
      (∀ {i j : ℕ}, i ≤ j → s i ≤ s j) →
        Log.Window.FoldBounded Γm size μ s →
          ∀ (w : Factoring.Record Entry) (c : Log.Boundary.Cert M),
            (Log.Window.windowScheme Γm Γ Op D Context μ finalize a b v P hc hP).V (Γ.C w) c →
              Log.Window.certCost size c ≤ D.bound a b * s (b - a)
---
info: 'Log.Window.windowScheme_certCost' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#flagship Log.Window.windowScheme_certCost

/--
info: Log.Window.list_not_foldBounded : ∀ (E : Type) [Inhabited E] (s : ℕ → ℕ) (k : ℕ),
  s k < k → ¬Log.Window.FoldBounded (Log.listMonoid E) (fun l ↦ l.length) (fun p ↦ [p.1]) s
---
info: 'Log.Window.list_not_foldBounded' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#flagship Log.Window.list_not_foldBounded

/--
info: @Log.Window.count_certCost : ∀ {Entry V Comm : Type} (Γ : Factoring.Commitment (Factoring.prefixGrowth Entry) Comm)
  (Opc : Log.Window.BlockOpener Comm ℕ) (p : Entry → Bool) (Dc : Log.Window.Decomposition) (Context : Type)
  (finalize : ℕ → ℕ → ℕ → V) (a b : ℕ) (v : V) (Pc : Log.Window.Block → Prop)
  (hc : Log.Window.OpeningCompleteOn Log.countMonoid Γ Opc (Log.Window.countMeasure p) Pc)
  (hP : ∀ (a b : ℕ), ∀ blk ∈ Dc.cover a b, Pc blk),
  Log.Window.OpeningSound Log.countMonoid Γ Opc (Log.Window.countMeasure p) →
    ∀ (w : Factoring.Record Entry) (c : Log.Boundary.Cert ℕ),
      (Log.Window.windowScheme Log.countMonoid Γ Opc Dc Context (Log.Window.countMeasure p) finalize a b v Pc hc hP).V
          (Γ.C w) c →
        Log.Window.certCost (fun n ↦ n.log2 + 1) c ≤ Dc.bound a b * ((b - a).log2 + 1)
---
info: 'Log.Window.count_certCost' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#flagship Log.Window.count_certCost

/--
info: @Log.Window.refutationAbsence_iff_count : ∀ {Entry Context : Type} (refutes : Entry → Bool) (b : ℕ)
  (w : Factoring.Record Entry) (ξ : Context),
  Log.QueryProof.refutationAbsenceClaim refutes b w ξ ↔
    Log.Window.windowClaim Log.countMonoid Context (Log.Window.countMeasure refutes) (fun x x_1 n ↦ decide (n = 0)) 0 b
      true w ξ
---
info: 'Log.Window.refutationAbsence_iff_count' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#flagship Log.Window.refutationAbsence_iff_count

/--
info: @Log.Window.absence_count_certCost : ∀ {Entry Context Comm : Type}
  (Γ : Factoring.Commitment (Factoring.prefixGrowth Entry) Comm) (Opc : Log.Window.BlockOpener Comm ℕ)
  (refutes : Entry → Bool) (b : ℕ)
  (hc : Log.Window.OpeningCompleteOn Log.countMonoid Γ Opc (Log.Window.countMeasure refutes) Log.Window.Aligned),
  Log.Window.OpeningSound Log.countMonoid Γ Opc (Log.Window.countMeasure refutes) →
    ∀ (w : Factoring.Record Entry) (c : Log.Boundary.Cert ℕ),
      (Log.Window.windowScheme Log.countMonoid Γ Opc Log.Window.binaryCover Context (Log.Window.countMeasure refutes)
              (fun x x_1 n ↦ decide (n = 0)) 0 b true Log.Window.Aligned hc Log.Window.binaryCover_aligned).V
          (Γ.C w) c →
        Log.Window.certCost (fun n ↦ n.log2 + 1) c ≤ (2 * b.log2 + 2) * (b.log2 + 1)
---
info: 'Log.Window.absence_count_certCost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Log.Window.absence_count_certCost

/--
info: @Log.Window.accepted_verifies : ∀ {Entry M : Type} (Γm : Log.FoldMonoid M) {V Comm : Type}
  (Γ : Factoring.Commitment (Factoring.prefixGrowth Entry) Comm) (Op : Log.Window.BlockOpener Comm M)
  (D : Log.Window.Decomposition) (Context : Type) (μ : Entry × ℕ → M) (finalize : ℕ → ℕ → M → V) (a b : ℕ) (v : V)
  (P : Log.Window.Block → Prop) (hc : Log.Window.OpeningCompleteOn Γm Γ Op μ P)
  (hP : ∀ (a b : ℕ), ∀ blk ∈ D.cover a b, P blk) (h : Comm) (c : Log.Boundary.Cert M),
  (Log.Window.windowScheme Γm Γ Op D Context μ finalize a b v P hc hP).V h c →
    Log.Boundary.Verify Γm Op.openBlock finalize h a b (List.filter (fun p ↦ decide (0 < p.1.2)) c) v
---
info: 'Log.Window.accepted_verifies' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#flagship Log.Window.accepted_verifies

/--
info: @Log.Window.honestOpener_sound : ∀ {Entry M : Type} (Γm : Log.FoldMonoid M) {Comm : Type}
  (Γ : Factoring.Commitment (Factoring.prefixGrowth Entry) Comm) (μ : Entry × ℕ → M),
  Log.Window.OpeningSound Γm Γ (Log.Window.honestOpener Γm Γ μ) μ
---
info: 'Log.Window.honestOpener_sound' does not depend on any axioms
-/
#guard_msgs in
#flagship Log.Window.honestOpener_sound

/--
info: @Log.Window.honestOpener_complete : ∀ {Entry M : Type} (Γm : Log.FoldMonoid M) {Comm : Type}
  (Γ : Factoring.Commitment (Factoring.prefixGrowth Entry) Comm) (μ : Entry × ℕ → M) (P : Log.Window.Block → Prop),
  Log.Window.OpeningCompleteOn Γm Γ (Log.Window.honestOpener Γm Γ μ) μ P
---
info: 'Log.Window.honestOpener_complete' does not depend on any axioms
-/
#guard_msgs in
#flagship Log.Window.honestOpener_complete

/--
info: Log.Window.Instance.cover_thirteen : Log.Window.binaryCover.cover 0 Log.Window.Instance.b = [(0, 8), (8, 4), (12, 1)]
---
info: 'Log.Window.Instance.cover_thirteen' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Log.Window.Instance.cover_thirteen

/--
info: Log.Window.Instance.summaries_eq : List.map Prod.snd Log.Window.Instance.cert = [0, 1, 0]
---
info: 'Log.Window.Instance.summaries_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Log.Window.Instance.summaries_eq

/--
info: Log.Window.Instance.combined_eq_direct : Log.Boundary.recombine Log.countMonoid Log.Window.Instance.cert =
  Log.Indexed.indexedFold Log.countMonoid (Log.Window.countMeasure Log.Window.Instance.renews)
    Log.Window.Instance.keyRecord 0 Log.Window.Instance.b
---
info: 'Log.Window.Instance.combined_eq_direct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Log.Window.Instance.combined_eq_direct

/--
info: Log.Window.Instance.not_expired : ¬Log.QueryProof.refutationAbsenceClaim Log.Window.Instance.renews
    Log.Window.Instance.b Log.Window.Instance.keyRecord ()
---
info: 'Log.Window.Instance.not_expired' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#flagship Log.Window.Instance.not_expired

/--
info: Log.Window.Instance.summary_bits : ∀ p ∈ Log.Window.Instance.cert, p.2.log2 + 1 ≤ p.1.2.log2 + 1
---
info: 'Log.Window.Instance.summary_bits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Log.Window.Instance.summary_bits

/--
info: Log.Window.Instance.cost_within_bound : Log.Window.certCost (fun n ↦ n.log2 + 1) Log.Window.Instance.cert = 3 ∧
  Log.Window.certCost (fun n ↦ n.log2 + 1) Log.Window.Instance.cert ≤
    (2 * Log.Window.Instance.b.log2 + 2) * (Log.Window.Instance.b.log2 + 1)
---
info: 'Log.Window.Instance.cost_within_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Log.Window.Instance.cost_within_bound

/--
info: Evidence.Trace.parts_eq : List.map (fun r ↦ (r.k, r.closed, r.seeds, r.vouched, r.anonymous)) Evidence.Trace.trace =
  [(0, [], [1, 2, 3], [], [8, 7, 4, 5, 6]), (1, [], [1, 2, 3], [4], [8, 7, 5, 6]),
    (2, [4], [1, 2, 3], [], [8, 7, 5, 6]), (3, [4], [1, 2, 3], [5], [8, 7, 6]), (4, [4], [1, 2, 3], [7, 5], [8, 6]),
    (5, [4, 5], [1, 2, 3], [7], [8, 6]), (6, [4, 5], [1, 2, 3], [7], [8, 6]), (7, [4, 5, 6], [1, 2, 3], [7], [8]),
    (8, [4, 5, 6], [1, 2, 3], [8, 7], []), (9, [7, 4, 5, 6], [1, 2, 3], [8], []),
    (10, [8, 7, 4, 5, 6], [1, 2, 3], [], [])]
---
info: 'Evidence.Trace.parts_eq' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#flagship Evidence.Trace.parts_eq

/--
info: Evidence.Trace.closeStep_eq : List.map (fun i ↦ Evidence.Trace.closeStep (i + 1)) (List.range 8) =
  [none, none, none, some 2, some 5, some 7, some 9, some 10]
---
info: 'Evidence.Trace.closeStep_eq' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#flagship Evidence.Trace.closeStep_eq

/--
info: @Log.Consistency.compact_nonOverRevealing : ∀ {Entry Comm Dg : Type}
  (Γ : Factoring.Commitment (Factoring.prefixGrowth Entry) Comm) (comb : Dg → Dg → Dg)
  (Op' : Log.Window.BlockOpener Comm (Log.CompactRange.Peaks Dg)),
  Log.Boundary.NonOverRevealing (Log.CompactRange.compactMonoid comb) Γ Op'.openBlock Log.Consistency.compactFinalize
---
info: 'Log.Consistency.compact_nonOverRevealing' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#flagship Log.Consistency.compact_nonOverRevealing

/--
info: @Log.Consistency.compactWindow_representation : ∀ {Entry Comm Dg : Type}
  (Γ : Factoring.Commitment (Factoring.prefixGrowth Entry) Comm) (comb : Dg → Dg → Dg) (leafOf : Entry → Dg)
  (Op' : Log.Window.BlockOpener Comm (Log.CompactRange.Peaks Dg)) (D : Log.Window.Decomposition)
  (P : Log.Window.Block → Prop),
  Log.Window.OpeningCompleteOn (Log.CompactRange.compactMonoid comb) Γ Op' (Log.CompactRange.compactMeasure leafOf) P →
    (∀ (a b : ℕ), ∀ blk ∈ D.cover a b, P blk) →
      Log.Window.OpeningSound (Log.CompactRange.compactMonoid comb) Γ Op' (Log.CompactRange.compactMeasure leafOf) →
        ∃ hh,
          Log.Indexed.IsLocalHom (Log.CompactRange.compactMonoid comb) hh ∧
            ∀ (w : Factoring.Record Entry) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ List.length w),
              Log.Window.windowQuery (Log.CompactRange.compactMonoid comb) (Log.CompactRange.compactMeasure leafOf)
                  Log.Consistency.compactFinalize a b w hab hb =
                Log.Consistency.compactFinalize a b (hh a b w hab hb)
---
info: 'Log.Consistency.compactWindow_representation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Log.Consistency.compactWindow_representation

/--
info: @Log.BoundaryIff.boundary_iff : ∀ {Entry Val : Type} [Inhabited Entry] {Comm : Type}
  (Γ : Factoring.Commitment (Factoring.prefixGrowth Entry) Comm) (q : Log.Indexed.Summary Val Entry),
  Log.Boundary.QueryLocal q →
    (Log.BoundaryIff.AnswersCompose q ↔
      ∃ N CM Op finalize,
        Log.Boundary.Sound CM Γ Op finalize q ∧
          Log.Boundary.Complete CM Γ Op finalize q ∧ Log.Boundary.NonOverRevealing CM Γ Op finalize)
---
info: 'Log.BoundaryIff.boundary_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Log.BoundaryIff.boundary_iff

/--
info: @Log.BoundaryIff.foldQuery_answersCompose : ∀ {Entry N : Type} (M : Log.FoldMonoid N) (μ : Entry × ℕ → N),
  Log.BoundaryIff.AnswersCompose (Log.BoundaryIff.foldQuery M μ)
---
info: 'Log.BoundaryIff.foldQuery_answersCompose' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#flagship Log.BoundaryIff.foldQuery_answersCompose

/--
info: @Log.BoundaryIff.foldQuery_scheme : ∀ {Entry N : Type} [Inhabited Entry] {Comm : Type}
  (Γ : Factoring.Commitment (Factoring.prefixGrowth Entry) Comm) (M : Log.FoldMonoid N) (μ : Entry × ℕ → N),
  ∃ N' CM Op finalize,
    Log.Boundary.Sound CM Γ Op finalize (Log.BoundaryIff.foldQuery M μ) ∧
      Log.Boundary.Complete CM Γ Op finalize (Log.BoundaryIff.foldQuery M μ) ∧
        Log.Boundary.NonOverRevealing CM Γ Op finalize
---
info: 'Log.BoundaryIff.foldQuery_scheme' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Log.BoundaryIff.foldQuery_scheme

/--
info: @Log.BoundaryIff.answersCompose_iff_syntactic : ∀ {Entry Val : Type} [inst : Inhabited Entry]
  (q : Log.Indexed.Summary Val Entry),
  Log.Boundary.QueryLocal q →
    (Log.BoundaryIff.AnswersCompose q ↔
      ∀ (a : ℕ) (s s' : List Entry),
        s.length = s'.length → (Log.BoundaryIff.ans q a s = Log.BoundaryIff.ans q a s' ↔ Log.BoundaryIff.Synt q a s s'))
---
info: 'Log.BoundaryIff.answersCompose_iff_syntactic' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#flagship Log.BoundaryIff.answersCompose_iff_syntactic

/--
info: @Log.BoundaryIff.carrier_is_answers : ∀ {Entry Val Comm M : Type} (Γm : Log.FoldMonoid M)
  (Γ : Factoring.Commitment (Factoring.prefixGrowth Entry) Comm) (Op : Comm → Log.Window.Block → M → Prop)
  (finalize : ℕ → ℕ → M → Val) (q : Log.Indexed.Summary Val Entry),
  Log.Boundary.Sound Γm Γ Op finalize q →
    Log.Boundary.Complete Γm Γ Op finalize q →
      Log.Boundary.NonOverRevealing Γm Γ Op finalize →
        ∀ (a b : ℕ),
          (∀ (m : M),
              Log.BoundaryIff.AcceptedIn Γm Γ Op a b m →
                ∃ w, ∃ (hab : a ≤ b) (hb : b ≤ List.length w), finalize a b m = q a b w hab hb) ∧
            (∀ (m m' : M),
                Log.BoundaryIff.AcceptedIn Γm Γ Op a b m →
                  Log.BoundaryIff.AcceptedIn Γm Γ Op a b m' → finalize a b m = finalize a b m' → m = m') ∧
              ∀ (w : Factoring.Record Entry) (hab : a ≤ b) (hb : b ≤ List.length w),
                ∃ m, Log.BoundaryIff.AcceptedIn Γm Γ Op a b m ∧ finalize a b m = q a b w hab hb
---
info: 'Log.BoundaryIff.carrier_is_answers' does not depend on any axioms
-/
#guard_msgs in
#flagship Log.BoundaryIff.carrier_is_answers

/--
info: @Log.BoundaryIff.free_scheme : ∀ {Entry Val : Type} [inst : Inhabited Entry] {Comm : Type}
  (Γ : Factoring.Commitment (Factoring.prefixGrowth Entry) Comm) (q : Log.Indexed.Summary Val Entry),
  Log.Boundary.QueryLocal q →
    have Γm := Log.listMonoid Entry;
    have μ := fun p ↦ [p.1];
    have Op := (Log.Window.honestOpener Γm Γ μ).openBlock;
    Log.Boundary.Sound Γm Γ Op (Log.BoundaryIff.finA q) q ∧ Log.Boundary.Complete Γm Γ Op (Log.BoundaryIff.finA q) q
---
info: 'Log.BoundaryIff.free_scheme' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Log.BoundaryIff.free_scheme

/--
info: @Log.Consistency.compactPrefixClaim : {Entry Dg : Type} →
  (Context : Type) → (Dg → Dg → Dg) → (Entry → Dg) → ℕ → List (Log.Window.Block × Dg) → Factoring.Claim Entry Context
---
info: 'Log.Consistency.compactPrefixClaim' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#flagship Log.Consistency.compactPrefixClaim

/--
info: @Log.Consistency.compactPrefixScheme_certLen : ∀ {Entry Comm Dg : Type}
  (Γ : Factoring.Commitment (Factoring.prefixGrowth Entry) Comm)
  (Op : Log.Window.BlockOpener Comm (Log.CompactRange.Peaks Dg)) (Context : Type) (comb : Dg → Dg → Dg)
  (leafOf : Entry → Dg) (n : ℕ) (v : List (Log.Window.Block × Dg))
  (hc :
    Log.Window.OpeningCompleteOn (Log.CompactRange.compactMonoid comb) Γ Op (Log.CompactRange.compactMeasure leafOf)
      Log.Window.Aligned)
  (h : Comm) (c : Log.Boundary.Cert (Log.CompactRange.Peaks Dg)),
  (Log.Consistency.compactPrefixScheme Γ Op Context comb leafOf n v hc).V h c → List.length c ≤ n.log2 + 1
---
info: 'Log.Consistency.compactPrefixScheme_certLen' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Log.Consistency.compactPrefixScheme_certLen

/--
info: @Log.Consistency.compact_foldBounded : ∀ {Entry Dg : Type} (comb : Dg → Dg → Dg) (leafOf : Entry → Dg),
  Log.Window.FoldBounded (Log.CompactRange.compactMonoid comb) (fun x ↦ (↑x).length)
    (Log.CompactRange.compactMeasure leafOf) fun k ↦ 2 * k.log2 + 1
---
info: 'Log.Consistency.compact_foldBounded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Log.Consistency.compact_foldBounded

/--
info: @Log.Consistency.compactPrefixScheme_certCost : ∀ {Entry Comm Dg : Type}
  (Γ : Factoring.Commitment (Factoring.prefixGrowth Entry) Comm)
  (Op : Log.Window.BlockOpener Comm (Log.CompactRange.Peaks Dg)) (Context : Type) (comb : Dg → Dg → Dg)
  (leafOf : Entry → Dg) (n : ℕ) (v : List (Log.Window.Block × Dg))
  (hc :
    Log.Window.OpeningCompleteOn (Log.CompactRange.compactMonoid comb) Γ Op (Log.CompactRange.compactMeasure leafOf)
      Log.Window.Aligned),
  Log.Window.OpeningSound (Log.CompactRange.compactMonoid comb) Γ Op (Log.CompactRange.compactMeasure leafOf) →
    ∀ (w : Factoring.Record Entry) (c : Log.Boundary.Cert (Log.CompactRange.Peaks Dg)),
      (Log.Consistency.compactPrefixScheme Γ Op Context comb leafOf n v hc).V (Γ.C w) c →
        Log.Window.certCost (fun x ↦ (↑x).length) c ≤ n.log2 + 1
---
info: 'Log.Consistency.compactPrefixScheme_certCost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Log.Consistency.compactPrefixScheme_certCost

/--
info: @Log.Consistency.extends_of_accepted : ∀ {Entry Comm Dg : Type}
  (Γ : Factoring.Commitment (Factoring.prefixGrowth Entry) Comm)
  (Op : Log.Window.BlockOpener Comm (Log.CompactRange.Peaks Dg)) (Context : Type) [Nonempty Context]
  (comb : Dg → Dg → Dg) (leafOf : Entry → Dg)
  (hc :
    Log.Window.OpeningCompleteOn (Log.CompactRange.compactMonoid comb) Γ Op (Log.CompactRange.compactMeasure leafOf)
      Log.Window.Aligned),
  Log.Window.OpeningSound (Log.CompactRange.compactMonoid comb) Γ Op (Log.CompactRange.compactMeasure leafOf) →
    Log.Consistency.PeakBinding comb leafOf →
      ∀ (w₀ w : Factoring.Record Entry) (c : Log.Boundary.Cert (Log.CompactRange.Peaks Dg)),
        (Log.Consistency.compactPrefixScheme Γ Op Context comb leafOf (List.length w₀)
                (↑(Log.Indexed.indexedFold (Log.CompactRange.compactMonoid comb)
                    (Log.CompactRange.compactMeasure leafOf) w₀ 0 (List.length w₀)))
                hc).V
            (Γ.C w) c →
          Factoring.Ext w₀ w
---
info: 'Log.Consistency.extends_of_accepted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Log.Consistency.extends_of_accepted

/--
info: @Log.Consistency.compactRoot : {Dg : Type} → (Dg → Dg → Dg) → Dg → ℕ → ℕ → Log.CompactRange.Peaks Dg → Dg
---
info: 'Log.Consistency.compactRoot' does not depend on any axioms
-/
#guard_msgs in
#flagship Log.Consistency.compactRoot

/--
info: @Log.Consistency.entriesComb_rootBinding : ∀ {Entry : Type},
  Log.Consistency.RootBinding (fun d1 d2 ↦ d1 ++ d2) [] fun e ↦ [e]
---
info: 'Log.Consistency.entriesComb_rootBinding' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#flagship Log.Consistency.entriesComb_rootBinding

/--
info: @Log.Consistency.entriesComb_peakBinding : ∀ {Entry : Type},
  Log.Consistency.PeakBinding (fun d1 d2 ↦ d1 ++ d2) fun e ↦ [e]
---
info: 'Log.Consistency.entriesComb_peakBinding' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#flagship Log.Consistency.entriesComb_peakBinding

/--
info: @Log.Calculus.FAtom.given_sound : ∀ {Entry X : Type} {S : Factoring.Stratum} {eR : S.Enc (Factoring.Record Entry)}
  {eX : S.Enc X} {L : Log.Calculus.Lang Entry X eR eX},
  S.Closed → ∀ (α : Log.Calculus.FAtom L), α.kind.given = true → Factoring.CertifiableGiven S eR eX α.den
---
info: 'Log.Calculus.FAtom.given_sound' depends on axioms: [propext]
-/
#guard_msgs in
#flagship Log.Calculus.FAtom.given_sound

/--
info: @Log.Calculus.FAtom.mono_sound : ∀ {Entry X : Type} {S : Factoring.Stratum} {eR : S.Enc (Factoring.Record Entry)}
  {eX : S.Enc X} {L : Log.Calculus.Lang Entry X eR eX} (α : Log.Calculus.FAtom L),
  α.kind.mono = true → Factoring.Monotone (Factoring.prefixGrowth Entry) α.den
---
info: 'Log.Calculus.FAtom.mono_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#flagship Log.Calculus.FAtom.mono_sound

/--
info: @Log.Calculus.blind_kind : ∀ {Entry X : Type} {S : Factoring.Stratum} {eR : S.Enc (Factoring.Record Entry)}
  {eX : S.Enc X} {L : Log.Calculus.Lang Entry X eR eX} (φ : Factoring.Claim Entry X),
  (Log.Calculus.blind φ).kind = { det := false, given := false, mono := false }
---
info: 'Log.Calculus.blind_kind' does not depend on any axioms
-/
#guard_msgs in
#flagship Log.Calculus.blind_kind

/--
info: @Log.Calculus.blind_den : ∀ {Entry X : Type} {S : Factoring.Stratum} {eR : S.Enc (Factoring.Record Entry)}
  {eX : S.Enc X} {L : Log.Calculus.Lang Entry X eR eX} (φ : Factoring.Claim Entry X), (Log.Calculus.blind φ).den = φ
---
info: 'Log.Calculus.blind_den' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#flagship Log.Calculus.blind_den

/--
info: @Log.Calculus.exact_presentation : ∀ {Entry X : Type} {S : Factoring.Stratum} {eR : S.Enc (Factoring.Record Entry)}
  {eX : S.Enc X} {L : Log.Calculus.Lang Entry X eR eX} [Nonempty X] (hS : S.Closed),
  L.Complete →
    ∀ (φ : Factoring.Claim Entry X),
      ∃ t, t.den = φ ∧ Factoring.Profile.Exact eR eX (Factoring.prefixGrowth Entry) t.ty φ
---
info: 'Log.Calculus.exact_presentation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Log.Calculus.exact_presentation

/--
info: @Log.Calculus.full_endures : ∀ {Entry X : Type} {S : Factoring.Stratum} {eR : S.Enc (Factoring.Record Entry)}
  {eX : S.Enc X} {L : Log.Calculus.Lang Entry X eR eX} (hS : S.Closed),
  S.DecOr →
    (Factoring.Certifiable S (S.prod eR eR) fun p x ↦ (Factoring.prefixGrowth Entry).star p.1 p.2) →
      ∀ (t : Factoring.Term (Log.Calculus.foldHost L hS)),
        t.ty = Factoring.Profile.full →
          Factoring.Certifiable S eR t.den ∧ Factoring.Monotone (Factoring.prefixGrowth Entry) t.den
---
info: 'Log.Calculus.full_endures' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Log.Calculus.full_endures

/--
info: @Log.Calculus.no_exact_profile_rule : ∀ {Entry X : Type} {S : Factoring.Stratum} {eR : S.Enc (Factoring.Record Entry)}
  {eX : S.Enc X} {ξ₁ ξ₂ : X},
  ξ₁ ≠ ξ₂ →
    ∀ (e : Entry),
      S.Closed →
        Factoring.CertifiableOr S (S.prod eR eX) →
          (S.Dec eX fun x ↦ x = ξ₁) →
            (S.Dec eX fun x ↦ x ≠ ξ₁) →
              (S.Dec eR fun w ↦ w ≠ []) →
                (¬∃ f,
                      ∀ (a b : Factoring.Profile) (φ ψ : Factoring.Claim Entry X),
                        Factoring.Profile.Exact eR eX (Factoring.prefixGrowth Entry) a φ →
                          Factoring.Profile.Exact eR eX (Factoring.prefixGrowth Entry) b ψ →
                            Factoring.Profile.Exact eR eX (Factoring.prefixGrowth Entry) (f a b)
                              (Factoring.Claim.and φ ψ)) ∧
                  (¬∃ f,
                        ∀ (a b : Factoring.Profile) (φ ψ : Factoring.Claim Entry X),
                          Factoring.Profile.Exact eR eX (Factoring.prefixGrowth Entry) a φ →
                            Factoring.Profile.Exact eR eX (Factoring.prefixGrowth Entry) b ψ →
                              Factoring.Profile.Exact eR eX (Factoring.prefixGrowth Entry) (f a b)
                                (Factoring.Claim.or φ ψ)) ∧
                    ¬∃ f,
                        ∀ (a : Factoring.Profile) (φ : Factoring.Claim Entry X),
                          Factoring.Profile.Exact eR eX (Factoring.prefixGrowth Entry) a φ →
                            Factoring.Profile.Exact eR eX (Factoring.prefixGrowth Entry) (f a) (Factoring.Claim.not φ)
---
info: 'Log.Calculus.no_exact_profile_rule' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Log.Calculus.no_exact_profile_rule

/--
info: @Log.Width.width_iff : ∀ {Entry : Type} (k : ℕ) (φ : Factoring.Record Entry → Prop),
  Log.Width.HasOpenings k φ ↔ Log.Width.WidthDNF k φ
---
info: 'Log.Width.width_iff' depends on axioms: [propext]
-/
#guard_msgs in
#flagship Log.Width.width_iff

/--
info: @Log.Width.honestPointOpener_sound : ∀ {Entry Comm : Type}
  (Γ : Factoring.Commitment (Factoring.prefixGrowth Entry) Comm), Log.Width.PointSound Γ (Log.Width.honestPointOpener Γ)
---
info: 'Log.Width.honestPointOpener_sound' depends on axioms: [propext]
-/
#guard_msgs in
#flagship Log.Width.honestPointOpener_sound

/--
info: @Log.Width.honestPointOpener_complete : ∀ {Entry Comm : Type}
  (Γ : Factoring.Commitment (Factoring.prefixGrowth Entry) Comm),
  Log.Width.PointComplete Γ (Log.Width.honestPointOpener Γ)
---
info: 'Log.Width.honestPointOpener_complete' depends on axioms: [propext]
-/
#guard_msgs in
#flagship Log.Width.honestPointOpener_complete

/--
info: @Log.Width.pointScheme_enduringSound : ∀ {Entry Context Comm : Type}
  (Γ : Factoring.Commitment (Factoring.prefixGrowth Entry) Comm) (Op : Log.Width.PointOpener Comm Entry)
  (hc : Log.Width.PointComplete Γ Op),
  Log.Width.PointSound Γ Op →
    ∀ (F : Log.Width.Atoms Entry → Prop) (φ : Factoring.Claim Entry Context)
      (hφ : ∀ (w : Factoring.Record Entry) (ξ : Context), φ w ξ ↔ ∃ A, F A ∧ Log.Width.Sat A w),
      Factoring.EnduringSound (Factoring.prefixGrowth Entry) (Log.Width.pointScheme Γ Op hc F φ hφ)
---
info: 'Log.Width.pointScheme_enduringSound' depends on axioms: [propext]
-/
#guard_msgs in
#flagship Log.Width.pointScheme_enduringSound

/--
info: @Log.Width.pointScheme_cost : ∀ {Entry Context Comm : Type}
  (Γ : Factoring.Commitment (Factoring.prefixGrowth Entry) Comm) (Op : Log.Width.PointOpener Comm Entry)
  (hc : Log.Width.PointComplete Γ Op) {k B : ℕ} (size : Entry → ℕ),
  (∀ (e : Entry), size e ≤ B) →
    ∀ (F : Log.Width.Atoms Entry → Prop),
      (∀ (A : Log.Width.Atoms Entry), F A → List.length A ≤ k) →
        ∀ (φ : Factoring.Claim Entry Context)
          (hφ : ∀ (w : Factoring.Record Entry) (ξ : Context), φ w ξ ↔ ∃ A, F A ∧ Log.Width.Sat A w) (h : Comm)
          (A : Log.Width.Atoms Entry),
          (Log.Width.pointScheme Γ Op hc F φ hφ).V h A → (List.map (fun p ↦ size p.2) A).sum ≤ k * B
---
info: 'Log.Width.pointScheme_cost' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#flagship Log.Width.pointScheme_cost

/--
info: @Log.Width.twoPointEq_width : ∀ {Entry : Type} (b : ℕ), Log.Width.WidthDNF 2 (Log.Width.twoPointEq b)
---
info: 'Log.Width.twoPointEq_width' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#flagship Log.Width.twoPointEq_width

/--
info: @Log.OffImage.windowScheme_not_imageSound : ∀ {Entry Comm M : Type} (Γm : Log.FoldMonoid M)
  (Γ : Factoring.Commitment (Factoring.prefixGrowth Entry) Comm) [Inhabited Entry] {V : Type}
  (D : Log.Window.Decomposition) (Context : Type) (μ : Entry × ℕ → M) (finalize : ℕ → ℕ → M → V) {a b : ℕ},
  a ≤ b →
    ∀ (P : Log.Window.Block → Prop) (hP : ∀ (a b : ℕ), ∀ blk ∈ D.cover a b, P blk) (h : Comm),
      (∀ (w : Factoring.Record Entry), Γ.C w ≠ h) →
        ∃ Op,
          ∃ (_ : Log.Window.OpeningSound Γm Γ Op μ) (hc : Log.Window.OpeningCompleteOn Γm Γ Op μ P),
            ∃ v,
              have S := Log.Window.windowScheme Γm Γ Op D Context μ finalize a b v P hc hP;
              (∃ c, S.V h c) ∧
                (∀ (ψ : Factoring.Record Entry → Prop), ¬Factoring.ImageSound Γ.C ψ S.V) ∧
                  ∀ {EB : Type} (embed : Comm → EB),
                    (∀ (x y : Comm), embed x = embed y → x = y) →
                      ∀ (ψ : Factoring.Record Entry → Prop), ¬Factoring.ReadsLift embed Γ.C ψ S.V
---
info: 'Log.OffImage.windowScheme_not_imageSound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#flagship Log.OffImage.windowScheme_not_imageSound

/-! ### Part 7: the evidence record, and what an artifact stands on -/

/--
info: @Evidence.vouched_iff : ∀ {Payload Label Signer : Type} [inst : DecidableEq Label] (wellFormed : Payload → Bool)
  (labelOf : Payload → Label) (closureOk : Payload → Bool) (P : Evidence.Policy Signer)
  (σ : Evidence.EvidenceRecord Signer Label) (m : Evidence.Node Payload),
  Evidence.classify wellFormed labelOf closureOk P σ m = Evidence.Bucket.vouched ↔
    Evidence.estOf wellFormed labelOf P σ m = true ∧
      Evidence.classify wellFormed labelOf closureOk P σ m ≠ Evidence.Bucket.closed
---
info: 'Evidence.vouched_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Evidence.vouched_iff

/--
info: @Evidence.readable_iff : ∀ {α γ : Type} (g : α → γ) (P : α → Bool),
  (∃ h, ∀ (a : α), P a = h (g a)) ↔ ∀ (a b : α), g a = g b → P a = P b
---
info: 'Evidence.readable_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Evidence.readable_iff

/--
info: Evidence.baseLandmarks_eq_iff : ∀ (a b : Evidence.Bucket),
  Evidence.baseLandmarks a = Evidence.baseLandmarks b ↔
    a = b ∨
      (a = Evidence.Bucket.vouched ∨ a = Evidence.Bucket.anonymous) ∧
        (b = Evidence.Bucket.vouched ∨ b = Evidence.Bucket.anonymous)
---
info: 'Evidence.baseLandmarks_eq_iff' depends on axioms: [propext]
-/
#guard_msgs in
#flagship Evidence.baseLandmarks_eq_iff

/--
info: @Evidence.base_coarsest : ∀ {β : Type} (f : Evidence.Bucket → β) (g : β → Bool × Bool),
  (∀ (b : Evidence.Bucket), Evidence.baseLandmarks b = g (f b)) →
    ∀ (a b : Evidence.Bucket),
      f a = f b →
        a = b ∨
          (a = Evidence.Bucket.vouched ∨ a = Evidence.Bucket.anonymous) ∧
            (b = Evidence.Bucket.vouched ∨ b = Evidence.Bucket.anonymous)
---
info: 'Evidence.base_coarsest' depends on axioms: [propext]
-/
#guard_msgs in
#flagship Evidence.base_coarsest

/--
info: Evidence.landmarks_injective : Function.Injective Evidence.landmarks
---
info: 'Evidence.landmarks_injective' depends on axioms: [propext]
-/
#guard_msgs in
#flagship Evidence.landmarks_injective

/--
info: @Evidence.grades_coarsest : ∀ {β : Type} (f : Evidence.Bucket → β) (g : β → Bool × Bool × Bool),
  (∀ (b : Evidence.Bucket), Evidence.landmarks b = g (f b)) → Function.Injective f
---
info: 'Evidence.grades_coarsest' depends on axioms: [propext]
-/
#guard_msgs in
#flagship Evidence.grades_coarsest

/--
info: Evidence.corroboration_not_graded : Evidence.classify (fun x ↦ true) (fun x ↦ ()) (fun x ↦ false)
      { admittedCorroborator := fun x ↦ true, admittedVoucher := fun x ↦ true } [Evidence.Item.vouch () 1 ()]
      (Evidence.Node.derived 1 () []) =
    Evidence.Bucket.vouched ∧
  Evidence.classify (fun x ↦ true) (fun x ↦ ()) (fun x ↦ false)
        { admittedCorroborator := fun x ↦ true, admittedVoucher := fun x ↦ true }
        [Evidence.Item.vouch () 1 (), Evidence.Item.corroboration () 1] (Evidence.Node.derived 1 () []) =
      Evidence.Bucket.vouched ∧
    Evidence.corroborated { admittedCorroborator := fun x ↦ true, admittedVoucher := fun x ↦ true }
          [Evidence.Item.vouch () 1 ()] (Evidence.Node.derived 1 () []) =
        false ∧
      Evidence.corroborated { admittedCorroborator := fun x ↦ true, admittedVoucher := fun x ↦ true }
          [Evidence.Item.vouch () 1 (), Evidence.Item.corroboration () 1] (Evidence.Node.derived 1 () []) =
        true
---
info: 'Evidence.corroboration_not_graded' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#flagship Evidence.corroboration_not_graded

/--
info: @Evidence.closedClaim_monotone : ∀ {Payload Label Signer : Type} [inst : DecidableEq Label]
  (wellFormed : Payload → Bool) (labelOf : Payload → Label) (closureOk : Payload → Bool) (P : Evidence.Policy Signer),
  Factoring.Monotone (Factoring.inclGrowth (Evidence.Item Signer Label))
    (Evidence.closedClaim wellFormed labelOf closureOk P)
---
info: 'Evidence.closedClaim_monotone' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#flagship Evidence.closedClaim_monotone

/--
info: @Evidence.closed_fixed_verifiable : ∀ {Payload Label Signer : Type} [inst : DecidableEq Label] {Context Comm : Type}
  (Γ : Factoring.Commitment (Factoring.inclGrowth (Evidence.Item Signer Label)) Comm) (wellFormed : Payload → Bool)
  (labelOf : Payload → Label) (closureOk : Payload → Bool) (P : Evidence.Policy Signer) (m : Evidence.Node Payload),
  Factoring.Verifiable Factoring.oracle () Γ.C (Factoring.inclGrowth (Evidence.Item Signer Label)).grow fun σ x ↦
    Evidence.closedClaim wellFormed labelOf closureOk P σ m
---
info: 'Evidence.closed_fixed_verifiable' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#flagship Evidence.closed_fixed_verifiable

/--
info: @Evidence.standsOnSeeds_enduring : ∀ {Payload Label Signer : Type} [inst : DecidableEq Label] {X : Type}
  (wellFormed : Payload → Bool) (labelOf : Payload → Label) (closureOk : Payload → Bool) (P : Evidence.Policy Signer)
  (as : List (Evidence.Node Payload)),
  Factoring.Verifiable Factoring.oracle () id (Factoring.inclGrowth (Evidence.Item Signer Label)).grow fun σ x ↦
    Evidence.StandsOnSeeds wellFormed labelOf closureOk P σ as
---
info: 'Evidence.standsOnSeeds_enduring' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Evidence.standsOnSeeds_enduring

/--
info: @Evidence.vouch_refutation_verifiable : ∀ {Label Signer Context Comm : Type}
  (Γ : Factoring.Commitment (Factoring.inclGrowth (Evidence.Item Signer Label)) Comm) (v : Evidence.Item Signer Label)
  (refutes : Evidence.Item Signer Label → Prop),
  Factoring.Verifiable Factoring.oracle () Γ.C (Factoring.inclGrowth (Evidence.Item Signer Label)).grow fun σ x ↦
    v ∈ σ ∧ ∃ e ∈ σ, refutes e
---
info: 'Evidence.vouch_refutation_verifiable' depends on axioms: [sorryAx]
-/
#guard_msgs in
#flagship Evidence.vouch_refutation_verifiable

/--
info: @Evidence.reliedOnClaim_not_monotone : ∀ {Payload Label Signer : Type} (labelOf : Payload → Label)
  (P : Evidence.Policy Signer) (i : ℕ) (payload : Payload) (xs : List (Evidence.Node Payload)) (p s : Signer),
  s ≠ p →
    P.admittedVoucher s = true →
      ¬Factoring.Monotone (Factoring.inclGrowth (Evidence.Item Signer Label))
          (Evidence.reliedOnClaim labelOf P (Evidence.Node.derived i payload xs) p)
---
info: 'Evidence.reliedOnClaim_not_monotone' depends on axioms: [propext]
-/
#guard_msgs in
#flagship Evidence.reliedOnClaim_not_monotone

/--
info: @Evidence.distance_eq_card_established : ∀ {Payload Label Signer : Type} [inst : DecidableEq Label]
  [inst_1 : DecidableEq Payload] (wellFormed : Payload → Bool) (labelOf : Payload → Label) (closureOk : Payload → Bool)
  (P : Evidence.Policy Signer) (σ : Evidence.EvidenceRecord Signer Label) (as : List (Evidence.Node Payload)),
  Evidence.distance wellFormed labelOf closureOk P σ as =
    Evidence.card
      (List.filter (fun m ↦ Evidence.estOf wellFormed labelOf P σ m)
        (Evidence.openSurface wellFormed labelOf closureOk P σ as))
---
info: 'Evidence.distance_eq_card_established' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Evidence.distance_eq_card_established

/--
info: @Evidence.seed_mem_openSurface : ∀ {Payload Label Signer : Type} [inst : DecidableEq Label]
  (wellFormed : Payload → Bool) (labelOf : Payload → Label) (closureOk : Payload → Bool) (P : Evidence.Policy Signer)
  (σ : Evidence.EvidenceRecord Signer Label) (as : List (Evidence.Node Payload)),
  ∀ m ∈ Evidence.parts as, m.seed? = true → m ∈ Evidence.openSurface wellFormed labelOf closureOk P σ as
---
info: 'Evidence.seed_mem_openSurface' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#flagship Evidence.seed_mem_openSurface

/--
info: @Evidence.standsOnSeeds_subset_provenanceThreshold : ∀ {Payload Label Signer : Type} [inst : DecidableEq Label]
  (wellFormed : Payload → Bool) (labelOf : Payload → Label) (closureOk : Payload → Bool) (P : Evidence.Policy Signer)
  (σ : Evidence.EvidenceRecord Signer Label) (as : List (Evidence.Node Payload)),
  Evidence.StandsOnSeeds wellFormed labelOf closureOk P σ as → Evidence.ProvenanceThreshold wellFormed labelOf P σ as
---
info: 'Evidence.standsOnSeeds_subset_provenanceThreshold' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#flagship Evidence.standsOnSeeds_subset_provenanceThreshold

/--
info: @Evidence.standsOnSeeds_iff_closed_or_seed : ∀ {Payload Label Signer : Type} [inst : DecidableEq Label]
  (wellFormed : Payload → Bool) (labelOf : Payload → Label) (closureOk : Payload → Bool) (P : Evidence.Policy Signer)
  (σ : Evidence.EvidenceRecord Signer Label) (as : List (Evidence.Node Payload)),
  Evidence.StandsOnSeeds wellFormed labelOf closureOk P σ as ↔
    ∀ a ∈ as, Evidence.classify wellFormed labelOf closureOk P σ a = Evidence.Bucket.closed ∨ a.seed? = true
---
info: 'Evidence.standsOnSeeds_iff_closed_or_seed' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#flagship Evidence.standsOnSeeds_iff_closed_or_seed

/--
info: Evidence.provenanceThreshold_not_hereditary : ∃ P σ i xs,
  Evidence.established (fun x ↦ true) (fun x ↦ ()) P σ i () = true ∧
    ¬Evidence.ProvenanceThreshold (fun x ↦ true) (fun x ↦ ()) P σ [Evidence.Node.derived i () xs]
---
info: 'Evidence.provenanceThreshold_not_hereditary' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#flagship Evidence.provenanceThreshold_not_hereditary

/--
info: @Evidence.provenanceThreshold_iff_reliedOn_determined : ∀ {Payload Label Signer : Type} [inst : DecidableEq Label],
  (∃ s s', s ≠ s') →
    ∀ (wellFormed : Payload → Bool) (labelOf : Payload → Label) (P : Evidence.Policy Signer)
      (σ₀ : Evidence.EvidenceRecord Signer Label) (as : List (Evidence.Node Payload)),
      Evidence.ProvenanceThreshold wellFormed labelOf P σ₀ as ↔
        (∀ m ∈ Evidence.parts as,
            ∀ (i : ℕ) (payload : Payload) (xs : List (Evidence.Node Payload)),
              m = Evidence.Node.derived i payload xs → wellFormed payload = true) ∧
          ∀ m ∈ Evidence.parts as,
            m.seed? = false →
              ∀ (p : Signer), Factoring.Determined (Evidence.from₀ σ₀ (Evidence.reliedOnClaim labelOf P m p))
---
info: 'Evidence.provenanceThreshold_iff_reliedOn_determined' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Evidence.provenanceThreshold_iff_reliedOn_determined

/--
info: @Evidence.reliedOnClaim_monotone_of_provenanceThreshold : ∀ {Payload Label Signer : Type} [inst : DecidableEq Label]
  (wellFormed : Payload → Bool) (labelOf : Payload → Label) (P : Evidence.Policy Signer)
  (σ₀ : Evidence.EvidenceRecord Signer Label) (as : List (Evidence.Node Payload)),
  Evidence.ProvenanceThreshold wellFormed labelOf P σ₀ as →
    ∀ m ∈ Evidence.parts as,
      m.seed? = false →
        ∀ (p : Signer), Factoring.Monotone (Evidence.cone σ₀) (Evidence.from₀ σ₀ (Evidence.reliedOnClaim labelOf P m p))
---
info: 'Evidence.reliedOnClaim_monotone_of_provenanceThreshold' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#flagship Evidence.reliedOnClaim_monotone_of_provenanceThreshold

/--
info: Evidence.distance_diamond_shared : Evidence.distance (fun x ↦ true) (fun x ↦ ()) (fun x ↦ true)
    { admittedCorroborator := fun x ↦ true, admittedVoucher := fun x ↦ true } [Evidence.Item.vouch () 3 ()]
    [Evidence.Node.derived 0 ()
        [Evidence.Node.derived 1 () [Evidence.Node.derived 3 () [Evidence.Node.ground 4 true]],
          Evidence.Node.derived 2 () [Evidence.Node.derived 3 () [Evidence.Node.ground 4 true]]]] =
  1
---
info: 'Evidence.distance_diamond_shared' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#flagship Evidence.distance_diamond_shared

/--
info: @Evidence.distance_anti_evidence_of_provenanceThreshold : ∀ {Payload Label Signer : Type} [inst : DecidableEq Label]
  [inst_1 : DecidableEq Payload] (wellFormed : Payload → Bool) (labelOf : Payload → Label) (closureOk : Payload → Bool)
  (P : Evidence.Policy Signer) {σ σ' : Evidence.EvidenceRecord Signer Label},
  Factoring.Incl σ σ' →
    ∀ (as : List (Evidence.Node Payload)),
      Evidence.ProvenanceThreshold wellFormed labelOf P σ as →
        Evidence.distance wellFormed labelOf closureOk P σ' as ≤ Evidence.distance wellFormed labelOf closureOk P σ as
---
info: 'Evidence.distance_anti_evidence_of_provenanceThreshold' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Evidence.distance_anti_evidence_of_provenanceThreshold

/--
info: @Evidence.openSurface_partition : ∀ {Payload Label Signer : Type} [inst : DecidableEq Label]
  [inst_1 : DecidableEq Payload] (wellFormed : Payload → Bool) (labelOf : Payload → Label) (closureOk : Payload → Bool)
  (P : Evidence.Policy Signer) (σ : Evidence.EvidenceRecord Signer Label) (as : List (Evidence.Node Payload)),
  (∀ m ∈ Evidence.openSurface wellFormed labelOf closureOk P σ as,
      m ∈ Evidence.surfaceSeeds wellFormed labelOf closureOk P σ as ∨
        m ∈ Evidence.surfaceVouched wellFormed labelOf closureOk P σ as ∨
          m ∈ Evidence.surfaceAnonymous wellFormed labelOf closureOk P σ as) ∧
    ((∀ m ∈ Evidence.surfaceSeeds wellFormed labelOf closureOk P σ as,
          m ∉ Evidence.surfaceVouched wellFormed labelOf closureOk P σ as) ∧
        (∀ m ∈ Evidence.surfaceSeeds wellFormed labelOf closureOk P σ as,
            m ∉ Evidence.surfaceAnonymous wellFormed labelOf closureOk P σ as) ∧
          ∀ m ∈ Evidence.surfaceVouched wellFormed labelOf closureOk P σ as,
            m ∉ Evidence.surfaceAnonymous wellFormed labelOf closureOk P σ as) ∧
      Evidence.card (Evidence.openSurface wellFormed labelOf closureOk P σ as) =
        Evidence.card (Evidence.surfaceSeeds wellFormed labelOf closureOk P σ as) +
            Evidence.card (Evidence.surfaceVouched wellFormed labelOf closureOk P σ as) +
          Evidence.card (Evidence.surfaceAnonymous wellFormed labelOf closureOk P σ as)
---
info: 'Evidence.openSurface_partition' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#flagship Evidence.openSurface_partition

/--
info: @Evidence.classify_rank_monotone : ∀ {Payload Label Signer : Type} [inst : DecidableEq Label]
  (wellFormed : Payload → Bool) (labelOf : Payload → Label) (closureOk : Payload → Bool) (P : Evidence.Policy Signer)
  {σ σ' : Evidence.EvidenceRecord Signer Label},
  Factoring.Incl σ σ' →
    ∀ (m : Evidence.Node Payload),
      Evidence.classify wellFormed labelOf closureOk P σ m ≤ Evidence.classify wellFormed labelOf closureOk P σ' m
---
info: 'Evidence.classify_rank_monotone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Evidence.classify_rank_monotone

/--
info: @Evidence.standsOnSeeds_necessary : ∀ {Payload Label Signer : Type} [inst : DecidableEq Label]
  (wellFormed : Payload → Bool) (labelOf : Payload → Label) (closureOk : Payload → Bool) (P : Evidence.Policy Signer)
  (σ : Evidence.EvidenceRecord Signer Label) (as : List (Evidence.Node Payload)),
  Evidence.StandsOnSeeds wellFormed labelOf closureOk P σ as →
    (∀ m ∈ Evidence.parts as, ∀ (i : ℕ), m ≠ Evidence.Node.ground i false) ∧
      (∀ m ∈ Evidence.parts as,
          ∀ (i : ℕ) (p : Payload) (xs : List (Evidence.Node Payload)),
            m = Evidence.Node.derived i p xs → wellFormed p = true ∧ closureOk p = true) ∧
        ((∃ m ∈ Evidence.parts as, ∃ i p xs, m = Evidence.Node.derived i p xs) →
          (∃ s, P.admittedVoucher s = true) ∧ ∃ s, P.admittedCorroborator s = true)
---
info: 'Evidence.standsOnSeeds_necessary' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#flagship Evidence.standsOnSeeds_necessary

/--
info: @Evidence.attainable_iff : ∀ {Payload Label Signer : Type} [inst : DecidableEq Label] (wellFormed : Payload → Bool)
  (labelOf : Payload → Label) (closureOk : Payload → Bool) (P : Evidence.Policy Signer)
  (as : List (Evidence.Node Payload)),
  (∃ σ, Evidence.StandsOnSeeds wellFormed labelOf closureOk P σ as) ↔
    (∀ m ∈ Evidence.parts as, ∀ (i : ℕ), m ≠ Evidence.Node.ground i false) ∧
      (∀ m ∈ Evidence.parts as,
          ∀ (i : ℕ) (p : Payload) (xs : List (Evidence.Node Payload)),
            m = Evidence.Node.derived i p xs → wellFormed p = true ∧ closureOk p = true) ∧
        ((∃ m ∈ Evidence.parts as, ∃ i p xs, m = Evidence.Node.derived i p xs) →
          (∃ s, P.admittedVoucher s = true) ∧ ∃ s, P.admittedCorroborator s = true)
---
info: 'Evidence.attainable_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Evidence.attainable_iff

/--
info: @Evidence.provenanceThreshold_attainable_iff : ∀ {Payload Label Signer : Type} [inst : DecidableEq Label]
  (wellFormed : Payload → Bool) (labelOf : Payload → Label) (P : Evidence.Policy Signer)
  (as : List (Evidence.Node Payload)),
  (∃ σ, Evidence.ProvenanceThreshold wellFormed labelOf P σ as) ↔
    (∀ m ∈ Evidence.parts as, ∀ (i : ℕ), m ≠ Evidence.Node.ground i false) ∧
      (∀ m ∈ Evidence.parts as,
          ∀ (i : ℕ) (p : Payload) (xs : List (Evidence.Node Payload)),
            m = Evidence.Node.derived i p xs → wellFormed p = true) ∧
        ((∃ m ∈ Evidence.parts as, ∃ i p xs, m = Evidence.Node.derived i p xs) → ∃ s, P.admittedVoucher s = true)
---
info: 'Evidence.provenanceThreshold_attainable_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Evidence.provenanceThreshold_attainable_iff

/--
info: Evidence.attainable_conditions_independent : ∀ (b₁ b₂ b₃ b₄ b₅ : Bool),
  ∃ a wellFormed closureOk P,
    ((∀ m ∈ Evidence.parts [a], ∀ (i : ℕ), m ≠ Evidence.Node.ground i false) ↔ b₁ = true) ∧
      ((∀ m ∈ Evidence.parts [a],
            ∀ (i : ℕ) (p : Unit) (xs : List (Evidence.Node Unit)),
              m = Evidence.Node.derived i p xs → wellFormed p = true) ↔
          b₂ = true) ∧
        ((∀ m ∈ Evidence.parts [a],
              ∀ (i : ℕ) (p : Unit) (xs : List (Evidence.Node Unit)),
                m = Evidence.Node.derived i p xs → closureOk p = true) ↔
            b₃ = true) ∧
          (((∃ m ∈ Evidence.parts [a], ∃ i p xs, m = Evidence.Node.derived i p xs) → ∃ s, P.admittedVoucher s = true) ↔
              b₄ = true) ∧
            (((∃ m ∈ Evidence.parts [a], ∃ i p xs, m = Evidence.Node.derived i p xs) →
                ∃ s, P.admittedCorroborator s = true) ↔
              b₅ = true)
---
info: 'Evidence.attainable_conditions_independent' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#flagship Evidence.attainable_conditions_independent

/--
info: @Evidence.seeds_least : ∀ {Payload Label Signer : Type} [inst : DecidableEq Label] (wellFormed : Payload → Bool)
  (labelOf : Payload → Label) (closureOk : Payload → Bool) (P : Evidence.Policy Signer)
  (as : List (Evidence.Node Payload)),
  (∃ σ, Evidence.StandsOnSeeds wellFormed labelOf closureOk P σ as) →
    (∀ (σ : Evidence.EvidenceRecord Signer Label),
        ∀ m ∈ Evidence.parts as, m.seed? = true → m ∈ Evidence.openSurface wellFormed labelOf closureOk P σ as) ∧
      ∃ σ,
        ∀ (m : Evidence.Node Payload),
          m ∈ Evidence.openSurface wellFormed labelOf closureOk P σ as ↔ m ∈ Evidence.parts as ∧ m.seed? = true
---
info: 'Evidence.seeds_least' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#flagship Evidence.seeds_least

/--
info: @Evidence.owedCount_anti : ∀ {Payload Label Signer : Type} [inst : DecidableEq Label] (wellFormed : Payload → Bool)
  (labelOf : Payload → Label) (closureOk : Payload → Bool) (P : Evidence.Policy Signer) [inst_1 : DecidableEq Payload]
  {σ σ' : Evidence.EvidenceRecord Signer Label},
  Factoring.Incl σ σ' →
    ∀ (as : List (Evidence.Node Payload)),
      Evidence.owedCount wellFormed labelOf closureOk P σ' as ≤ Evidence.owedCount wellFormed labelOf closureOk P σ as
---
info: 'Evidence.owedCount_anti' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Evidence.owedCount_anti

/--
info: @Evidence.owedCount_eq_zero_iff : ∀ {Payload Label Signer : Type} [inst : DecidableEq Label]
  (wellFormed : Payload → Bool) (labelOf : Payload → Label) (closureOk : Payload → Bool) (P : Evidence.Policy Signer)
  [inst_1 : DecidableEq Payload] (σ : Evidence.EvidenceRecord Signer Label) (as : List (Evidence.Node Payload)),
  Evidence.owedCount wellFormed labelOf closureOk P σ as = 0 ↔
    Evidence.StandsOnSeeds wellFormed labelOf closureOk P σ as
---
info: 'Evidence.owedCount_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Evidence.owedCount_eq_zero_iff

/--
info: @Evidence.closed_iff_owes_nothing : ∀ {Payload Label Signer : Type} [inst : DecidableEq Label]
  (wellFormed : Payload → Bool) (labelOf : Payload → Label) (ty : Payload → Factoring.Profile)
  (P : Evidence.Policy Signer) (σ : Evidence.EvidenceRecord Signer Label) (m : Evidence.Node Payload),
  Evidence.classify wellFormed labelOf (Evidence.owesNothing ty) P σ m = Evidence.Bucket.closed ↔
    m.seed? = false ∧
      ∀ n ∈ Evidence.depclosure m,
        n.seed? = true ∨
          ∃ i p xs,
            n = Evidence.Node.derived i p xs ∧
              ty p = Factoring.Profile.full ∧
                Evidence.established wellFormed labelOf P σ i p = true ∧ Evidence.corroborated P σ n = true
---
info: 'Evidence.closed_iff_owes_nothing' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#flagship Evidence.closed_iff_owes_nothing

/--
info: @Evidence.linRealization : {Payload : Type} →
  [DecidableEq Payload] → (a : Evidence.Node Payload) → Evidence.RecordRealization Payload (Evidence.Node Payload) a
---
info: 'Evidence.linRealization' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#flagship Evidence.linRealization

/--
info: @Evidence.no_seed_discharged : ∀ {Payload Entry Context : Type} {T : Factoring.Stratum} {Comm : Type} {e : T.Enc Comm}
  {a : Evidence.Node Payload} (C : Factoring.Record Entry → Comm) (φ_bind : Factoring.Claim Entry Context),
  ¬Factoring.Determined φ_bind →
    ∀ (ρ : Evidence.RecordRealization Payload Entry a) (S : Factoring.Scheme T e C φ_bind) (m : Evidence.Node Payload),
      ¬Evidence.Discharges C φ_bind ρ S m
---
info: 'Evidence.no_seed_discharged' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#flagship Evidence.no_seed_discharged

/--
info: @Evidence.discharges_nonvacuous : ∀ {Payload Entry Context Comm : Type} {a : Evidence.Node Payload}
  (C : Factoring.Record Entry → Comm) (ρ : Evidence.RecordRealization Payload Entry a) (m : Evidence.Node Payload)
  [Nonempty Context], ∃ S, Evidence.Discharges C (Evidence.trivialClaim Entry Context) ρ S m
---
info: 'Evidence.discharges_nonvacuous' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#flagship Evidence.discharges_nonvacuous

/--
info: @Evidence.openSurface_of_linRecord : ∀ {Payload : Type} [inst : DecidableEq Payload] {Label Signer : Type}
  [inst_1 : DecidableEq Label] (wellFormed : Payload → Bool) (labelOf : Payload → Label) (closureOk : Payload → Bool)
  (P : Evidence.Policy Signer) (σ : Evidence.EvidenceRecord Signer Label),
  ∃ F,
    ∀ (a : Evidence.Node Payload),
      a.seed? = false →
        Evidence.openSurface wellFormed labelOf closureOk P σ [a] = F ((Evidence.linRealization a).recordOf a)
---
info: 'Evidence.openSurface_of_linRecord' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#flagship Evidence.openSurface_of_linRecord

/--
info: Evidence.SelfInstance.grades_machineOnly : Evidence.Grades.verdicts Evidence.Grades.machineOnly
    Evidence.SelfInstance.claims =
  List.map (fun c ↦ Evidence.Grades.Grade.bucket false c.2) Evidence.SelfInstance.claims
---
info: 'Evidence.SelfInstance.grades_machineOnly' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#flagship Evidence.SelfInstance.grades_machineOnly

/--
info: Evidence.SelfInstance.grades_readerAdmitting : Evidence.Grades.verdicts Evidence.Grades.readerAdmitting
    Evidence.SelfInstance.claims =
  List.map (fun c ↦ Evidence.Grades.Grade.bucket true c.2) Evidence.SelfInstance.claims
---
info: 'Evidence.SelfInstance.grades_readerAdmitting' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#flagship Evidence.SelfInstance.grades_readerAdmitting

/-- The paper graded by its own grades (`Evidence.SelfInstance`, generated
    from its claim markers) numbers its parts positionally, so its closure
    is identified: no two members share an id. -/
example : Evidence.Identified [Evidence.Grades.paper Evidence.SelfInstance.claims] := by
  decide +kernel

/--
info: @Evidence.Endures.closed_endures : ∀ {Entry Context Label Signer : Type} [inst : DecidableEq Label]
  {S : Factoring.Stratum} {eR : S.Enc (Factoring.Record Entry)} {eX : S.Enc Context}
  {L : Log.Calculus.Lang Entry Context eR eX} (hS : S.Closed)
  (wellFormed : Factoring.Term (Log.Calculus.foldHost L hS) → Bool)
  (labelOf : Factoring.Term (Log.Calculus.foldHost L hS) → Label),
  S.DecOr →
    (Factoring.Certifiable S (S.prod eR eR) fun p x ↦ (Factoring.prefixGrowth Entry).star p.1 p.2) →
      ∀ (P : Evidence.Policy Signer) (σ : Evidence.EvidenceRecord Signer Label)
        {m : Evidence.Node (Factoring.Term (Log.Calculus.foldHost L hS))},
        Evidence.classify wellFormed labelOf (Evidence.owesNothing Factoring.Term.ty) P σ m = Evidence.Bucket.closed →
          ∃ i t inputs,
            m = Evidence.Node.derived i t inputs ∧
              Factoring.Certifiable S eR t.den ∧ Factoring.Monotone (Factoring.prefixGrowth Entry) t.den
---
info: 'Evidence.Endures.closed_endures' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Evidence.Endures.closed_endures

/--
info: @Evidence.Endures.standsOnSeeds_all_full : ∀ {Entry Context Label Signer : Type} [inst : DecidableEq Label]
  {S : Factoring.Stratum} {eR : S.Enc (Factoring.Record Entry)} {eX : S.Enc Context}
  {L : Log.Calculus.Lang Entry Context eR eX} (hS : S.Closed)
  (wellFormed : Factoring.Term (Log.Calculus.foldHost L hS) → Bool)
  (labelOf : Factoring.Term (Log.Calculus.foldHost L hS) → Label),
  S.DecOr →
    (Factoring.Certifiable S (S.prod eR eR) fun p x ↦ (Factoring.prefixGrowth Entry).star p.1 p.2) →
      ∀ (P : Evidence.Policy Signer) (σ : Evidence.EvidenceRecord Signer Label)
        {as : List (Evidence.Node (Factoring.Term (Log.Calculus.foldHost L hS)))},
        Evidence.StandsOnSeeds wellFormed labelOf (Evidence.owesNothing Factoring.Term.ty) P σ as →
          ∀ (t : Factoring.Term (Log.Calculus.foldHost L hS)) (us : List (Factoring.Term (Log.Calculus.foldHost L hS))),
            (∀ u ∈ t :: us, ∃ i inputs, Evidence.Node.derived i u inputs ∈ Evidence.parts as) →
              (Factoring.Term.all us t).ty = Factoring.Profile.full ∧
                Factoring.Certifiable S eR (Factoring.Term.all us t).den ∧
                  Factoring.Monotone (Factoring.prefixGrowth Entry) (Factoring.Term.all us t).den
---
info: 'Evidence.Endures.standsOnSeeds_all_full' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Evidence.Endures.standsOnSeeds_all_full

/--
info: @Evidence.roots_iff_parts : ∀ {Payload R : Type} (ν : Payload → R → Prop) (as : List (Evidence.Node Payload)) (x : R),
  (∀ r ∈ as, Evidence.Node.claim ν r x) ↔ ∀ n ∈ Evidence.parts as, Evidence.Node.own ν n x
---
info: 'Evidence.roots_iff_parts' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#flagship Evidence.roots_iff_parts

/--
info: @Evidence.Endures.standsOnSeeds_parts_full : ∀ {Entry Context Label Signer : Type} [inst : DecidableEq Label]
  {S : Factoring.Stratum} {eR : S.Enc (Factoring.Record Entry)} {eX : S.Enc Context}
  {L : Log.Calculus.Lang Entry Context eR eX} (hS : S.Closed)
  (wellFormed : Factoring.Term (Log.Calculus.foldHost L hS) → Bool)
  (labelOf : Factoring.Term (Log.Calculus.foldHost L hS) → Label) (P : Evidence.Policy Signer)
  (σ : Evidence.EvidenceRecord Signer Label) {as : List (Evidence.Node (Factoring.Term (Log.Calculus.foldHost L hS)))},
  Evidence.StandsOnSeeds wellFormed labelOf (Evidence.owesNothing Factoring.Term.ty) P σ as →
    ∀ m ∈ Evidence.parts as,
      ∀ (i : ℕ) (u : Factoring.Term (Log.Calculus.foldHost L hS))
        (inputs : List (Evidence.Node (Factoring.Term (Log.Calculus.foldHost L hS)))),
        m = Evidence.Node.derived i u inputs → u.ty = Factoring.Profile.full
---
info: 'Evidence.Endures.standsOnSeeds_parts_full' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#flagship Evidence.Endures.standsOnSeeds_parts_full

/--
info: @Evidence.standsOnSeeds_verifiable : ∀ {Entry Context Label Signer : Type} [inst : DecidableEq Label]
  {S : Factoring.Stratum} {eR : S.Enc (Factoring.Record Entry)} {eX : S.Enc Context}
  {L : Log.Calculus.Lang Entry Context eR eX} (hS : S.Closed)
  (wellFormed : Factoring.Term (Log.Calculus.foldHost L hS) → Bool)
  (labelOf : Factoring.Term (Log.Calculus.foldHost L hS) → Label),
  S.DecOr →
    (Factoring.Certifiable S (S.prod eR eR) fun p x ↦ (Factoring.prefixGrowth Entry).star p.1 p.2) →
      ∀ {Comm : Type} {eC : S.Enc Comm} (κ : Factoring.Record Entry → Comm),
        S.Fn eR eC κ →
          (S.Dec (S.prod eC eC) fun p ↦ p.1 = p.2) →
            Factoring.Cohesive (Factoring.prefixGrowth Entry) κ →
              ∀ (P : Evidence.Policy Signer) (σ : Evidence.EvidenceRecord Signer Label)
                {as : List (Evidence.Node (Factoring.Term (Log.Calculus.foldHost L hS)))},
                Evidence.StandsOnSeeds wellFormed labelOf (Evidence.owesNothing Factoring.Term.ty) P σ as →
                  (∃ m ∈ Evidence.parts as, ∃ i u inputs, m = Evidence.Node.derived i u inputs) →
                    ∀ (z : Context),
                      Factoring.Verifiable S eC κ (Factoring.prefixGrowth Entry).grow fun x x_1 ↦
                        ∀ r ∈ as, Evidence.Node.claim (fun u y ↦ u.den y z) r x
---
info: 'Evidence.standsOnSeeds_verifiable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Evidence.standsOnSeeds_verifiable

/--
info: @Evidence.Endures.endures_not_closed : ∀ {Entry Context Label Signer : Type} [inst : DecidableEq Label],
  ∃ t,
    Evidence.owesNothing Factoring.Term.ty t = true ∧
      ∀ (wellFormed : Factoring.Term (Evidence.Endures.oracleHost Entry Context) → Bool)
        (labelOf : Factoring.Term (Evidence.Endures.oracleHost Entry Context) → Label) (P : Evidence.Policy Signer)
        (i : ℕ) (inputs : List (Evidence.Node (Factoring.Term (Evidence.Endures.oracleHost Entry Context)))),
        Evidence.classify wellFormed labelOf (Evidence.owesNothing Factoring.Term.ty) P []
            (Evidence.Node.derived i t inputs) =
          Evidence.Bucket.anonymous
---
info: 'Evidence.Endures.endures_not_closed' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#flagship Evidence.Endures.endures_not_closed

/-! #### Admission: `Evidence.Premises`, `Evidence.Faults` -/

/--
info: @Evidence.not_bounded_and_defeasible : ∀ {Payload : Type} (defeasibleStep : Payload → Bool)
  (as : List (Evidence.Node Payload)), ¬(Evidence.Bounded defeasibleStep as ∧ Evidence.Defeasible defeasibleStep as)
---
info: 'Evidence.not_bounded_and_defeasible' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#flagship Evidence.not_bounded_and_defeasible

/--
info: @Evidence.neither_iff : ∀ {Payload : Type} (defeasibleStep : Payload → Bool) (as : List (Evidence.Node Payload)),
  ¬Evidence.Bounded defeasibleStep as ∧ ¬Evidence.Defeasible defeasibleStep as ↔
    (∃ m ∈ Evidence.parts as, ∃ i, m = Evidence.Node.ground i false) ∧ ¬Evidence.Defeasible defeasibleStep as
---
info: 'Evidence.neither_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Evidence.neither_iff

/--
info: @Evidence.bounded_or_defeasible_of_provenanceThreshold : ∀ {Payload Label Signer : Type}
  (defeasibleStep : Payload → Bool) [inst : DecidableEq Label] (wellFormed : Payload → Bool) (labelOf : Payload → Label)
  (P : Evidence.Policy Signer) (σ : Evidence.EvidenceRecord Signer Label) {as : List (Evidence.Node Payload)},
  Evidence.ProvenanceThreshold wellFormed labelOf P σ as →
    Evidence.Bounded defeasibleStep as ∨ Evidence.Defeasible defeasibleStep as
---
info: 'Evidence.bounded_or_defeasible_of_provenanceThreshold' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Evidence.bounded_or_defeasible_of_provenanceThreshold

/--
info: @Evidence.bounded_never_struck : ∀ {Payload Label Signer : Type} (defeasibleStep : Payload → Bool)
  (labelOf : Payload → Label) (P : Evidence.Policy Signer) (refutes : Label → Label → Bool)
  {as : List (Evidence.Node Payload)},
  Evidence.Bounded defeasibleStep as →
    ∀ (σ : Evidence.EvidenceRecord Signer Label), ¬Evidence.Struck defeasibleStep labelOf P refutes σ as
---
info: 'Evidence.bounded_never_struck' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#flagship Evidence.bounded_never_struck

/--
info: @Evidence.admission_kept : ∀ {Payload Label Signer : Type} (defeasibleStep : Payload → Bool) (labelOf : Payload → Label)
  (P : Evidence.Policy Signer) (refutes : Label → Label → Bool) (as : List (Evidence.Node Payload)),
  (Factoring.Verifiable Factoring.oracle () id (Factoring.inclGrowth (Evidence.Item Signer Label)).grow fun σ x ↦
      ¬Evidence.Struck defeasibleStep labelOf P refutes σ as) ↔
    ∀ (σ σ' : Evidence.EvidenceRecord Signer Label),
      Factoring.Incl σ σ' →
        ¬Evidence.Struck defeasibleStep labelOf P refutes σ as → ¬Evidence.Struck defeasibleStep labelOf P refutes σ' as
---
info: 'Evidence.admission_kept' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Evidence.admission_kept

/--
info: @Evidence.bounded_admission_kept : ∀ {Payload Label Signer : Type} (defeasibleStep : Payload → Bool)
  (labelOf : Payload → Label) (P : Evidence.Policy Signer) (refutes : Label → Label → Bool)
  {as : List (Evidence.Node Payload)},
  Evidence.Bounded defeasibleStep as →
    Factoring.Verifiable Factoring.oracle () id (Factoring.inclGrowth (Evidence.Item Signer Label)).grow fun σ x ↦
      ¬Evidence.Struck defeasibleStep labelOf P refutes σ as
---
info: 'Evidence.bounded_admission_kept' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Evidence.bounded_admission_kept

/--
info: @Evidence.strikes_or_contradicts : ∀ {Payload Label Signer : Type} (defeasibleStep : Payload → Bool)
  (labelOf : Payload → Label) (P : Evidence.Policy Signer) (refutes : Label → Label → Bool) [inst : DecidableEq Label]
  (wellFormed : Payload → Bool) {σ₀ : Evidence.EvidenceRecord Signer Label} {as : List (Evidence.Node Payload)},
  Evidence.ProvenanceThreshold wellFormed labelOf P σ₀ as →
    ∀ (σ : Evidence.EvidenceRecord Signer Label) {m : Evidence.Node Payload},
      m ∈ Evidence.parts as →
        Evidence.refuted labelOf P refutes σ m = true →
          Evidence.Struck defeasibleStep labelOf P refutes σ as ∨
            Evidence.Contradicted defeasibleStep labelOf P refutes σ as
---
info: 'Evidence.strikes_or_contradicts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Evidence.strikes_or_contradicts

/--
info: @Evidence.strikeable_iff_of_provenanceThreshold : ∀ {Payload Label Signer : Type} (labelOf : Payload → Label)
  (P : Evidence.Policy Signer) (refutes : Label → Label → Bool) [inst : DecidableEq Label] (wellFormed : Payload → Bool)
  {σ : Evidence.EvidenceRecord Signer Label} {as : List (Evidence.Node Payload)},
  Evidence.ProvenanceThreshold wellFormed labelOf P σ as →
    ∀ {i : ℕ} {p : Payload} {xs : List (Evidence.Node Payload)},
      Evidence.Node.derived i p xs ∈ Evidence.parts as →
        ((∃ σ', Factoring.Incl σ σ' ∧ Evidence.refuted labelOf P refutes σ' (Evidence.Node.derived i p xs) = true) ↔
          ∃ l, refutes l (labelOf p) = true)
---
info: 'Evidence.strikeable_iff_of_provenanceThreshold' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Evidence.strikeable_iff_of_provenanceThreshold

/--
info: @Evidence.identified_no_naming_fault : ∀ {Payload : Type} [inst : DecidableEq Payload]
  {as : List (Evidence.Node Payload)},
  Evidence.Identified as →
    Evidence.shadowed as = false ∧
      Evidence.equivocal as = false ∧ ¬Evidence.SomePart (fun m ↦ Evidence.circularPart m = true) as
---
info: 'Evidence.identified_no_naming_fault' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#flagship Evidence.identified_no_naming_fault

/--
info: @Evidence.inflated_anti : ∀ {Payload Label Signer : Type} (labelOf : Payload → Label) (P : Evidence.Policy Signer)
  [inst : DecidableEq Label] (wellFormed closureOk : Payload → Bool) (asserted : ℕ → Option Evidence.Bucket)
  {σ σ' : Evidence.EvidenceRecord Signer Label},
  Factoring.Incl σ σ' →
    ∀ (m : Evidence.Node Payload),
      Evidence.inflatedPart labelOf P wellFormed closureOk asserted σ' m = true →
        Evidence.inflatedPart labelOf P wellFormed closureOk asserted σ m = true
---
info: 'Evidence.inflated_anti' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Evidence.inflated_anti

/--
info: @Evidence.sealedB_iff : ∀ {Payload Label : Type} (defeasibleStep : Payload → Bool) (labelOf : Payload → Label)
  (refutes : Label → Label → Bool) (open_ : Label → Bool),
  (∀ (x : Label), open_ x = true ↔ ∃ l, refutes l x = true) →
    ∀ (m : Evidence.Node Payload),
      Evidence.sealedB defeasibleStep labelOf open_ m = true ↔ Evidence.sealedPart defeasibleStep labelOf refutes m
---
info: 'Evidence.sealedB_iff' depends on axioms: [propext]
-/
#guard_msgs in
#flagship Evidence.sealedB_iff

/--
info: @Evidence.core_greatest : ∀ {Payload : Type} (ok : Evidence.Node Payload → Bool) {as bs : List (Evidence.Node Payload)},
  bs ⊆ as → Evidence.AllParts (fun m ↦ ok m = true) bs → bs ⊆ Evidence.core ok as
---
info: 'Evidence.core_greatest' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#flagship Evidence.core_greatest

/--
info: @Evidence.sealedPart_never_refuted : ∀ {Payload Label Signer : Type} (defeasibleStep : Payload → Bool)
  (labelOf : Payload → Label) (P : Evidence.Policy Signer) (refutes : Label → Label → Bool) {m : Evidence.Node Payload},
  Evidence.sealedPart defeasibleStep labelOf refutes m →
    ∀ (σ : Evidence.EvidenceRecord Signer Label), Evidence.refuted labelOf P refutes σ m = false
---
info: 'Evidence.sealedPart_never_refuted' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#flagship Evidence.sealedPart_never_refuted

/--
info: @Evidence.core_faultFree : ∀ {Payload : Type} (ok : Evidence.Node Payload → Bool) (as : List (Evidence.Node Payload)),
  Evidence.AllParts (fun m ↦ ok m = true) (Evidence.core ok as)
---
info: 'Evidence.core_faultFree' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#flagship Evidence.core_faultFree

/--
info: @Evidence.accommodated_mono : ∀ {Payload Label Signer : Type} (defeasibleStep : Payload → Bool)
  (P : Evidence.Policy Signer) (builtFrom : Signer → ℕ → List ℕ) {σ σ' : Evidence.EvidenceRecord Signer Label},
  Factoring.Incl σ σ' →
    ∀ (m : Evidence.Node Payload),
      Evidence.accommodatedPart defeasibleStep P builtFrom σ m = true →
        Evidence.accommodatedPart defeasibleStep P builtFrom σ' m = true
---
info: 'Evidence.accommodated_mono' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#flagship Evidence.accommodated_mono

/--
info: Evidence.collision_not_union_closed : Evidence.shadowed [Evidence.Node.ground 1 true] = false ∧
  Evidence.shadowed [Evidence.Node.derived 1 false []] = false ∧
    Evidence.shadowed [Evidence.Node.ground 1 true, Evidence.Node.derived 1 false []] = true
---
info: 'Evidence.collision_not_union_closed' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#flagship Evidence.collision_not_union_closed

/-! ### Part 8: the computable stratum -/

/--
info: @Effective.computable_dec_eq : ∀ {α : Type} [inst : Primcodable α], ComputablePred fun p ↦ p.1 = p.2
---
info: 'Effective.computable_dec_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Effective.computable_dec_eq

/--
info: @Effective.characterization : ∀ {R X Comm : Type} [inst : Primcodable R] [inst_1 : Primcodable Comm]
  {G : Factoring.Growth R} (Γ : Factoring.Commitment G Comm) [inst_2 : Primcodable Γ.VCProof],
  Computable Γ.C →
    (ComputablePred fun p ↦ Γ.VC p.1 p.2.1 p.2.2) →
      ∀ (φ : R → X → Prop),
        Factoring.Verifiable Effective.computable inferInstance Γ.C G.grow φ ↔
          Factoring.Certifiable Effective.computable inferInstance φ ∧ Factoring.Monotone G φ
---
info: 'Effective.characterization' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Effective.characterization

/--
info: Effective.computable_closed : Effective.computable.Closed
---
info: 'Effective.computable_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Effective.computable_closed

/--
info: @Effective.verifiable_iff_isOpen : ∀ {R X Comm : Type} [inst : Preorder R] [inst_1 : TopologicalSpace R]
  [Topology.IsUpperSet R] (κ : R → Comm),
  Factoring.Cohesive (Effective.preGrowth R) κ →
    ∀ (φ : R → X → Prop),
      Factoring.Determined φ →
        (Factoring.Verifiable Factoring.oracle PUnit.unit κ (Effective.preGrowth R).grow φ ↔
          ∀ (ξ : X), IsOpen {w | φ w ξ})
---
info: 'Effective.verifiable_iff_isOpen' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#flagship Effective.verifiable_iff_isOpen

/--
info: @Effective.NonCertifiable.stuckClaim_not_certifiable : ∀ {Entry : Type} [inst : Denumerable Entry] (Context : Type)
  [Nonempty Context],
  ¬Factoring.Certifiable Effective.computable inferInstance (Effective.NonCertifiable.stuckClaim Context)
---
info: 'Effective.NonCertifiable.stuckClaim_not_certifiable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Effective.NonCertifiable.stuckClaim_not_certifiable

/--
info: @Effective.NonCertifiable.provable_certifiable : ∀ {Entry : Type} [inst : Primcodable Entry] (Prf : ℕ → Entry → Prop),
  (ComputablePred fun q ↦ Prf q.1 q.2) →
    ∀ (Context : Type), Factoring.Certifiable Effective.computable inferInstance fun w x ↦ ∃ e ∈ w, ∃ p, Prf p e
---
info: 'Effective.NonCertifiable.provable_certifiable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Effective.NonCertifiable.provable_certifiable

/--
info: @Effective.NonCertifiable.no_sound_complete_prover : ∀ {Entry : Type} [inst : Denumerable Entry]
  (Prf : ℕ → Entry → Prop),
  (ComputablePred fun q ↦ Prf q.1 q.2) →
    (∀ (p : ℕ) (e : Entry), Prf p e → Effective.NonCertifiable.Diverges e) →
      ¬∀ (e : Entry), Effective.NonCertifiable.Diverges e → ∃ p, Prf p e
---
info: 'Effective.NonCertifiable.no_sound_complete_prover' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Effective.NonCertifiable.no_sound_complete_prover

/--
info: @Effective.Lifting.lift_snapshot_scheme_iff : ∀ {Entry Context EA CommA : Type} [inst : Primcodable Entry]
  [inst_1 : Primcodable EA] [inst_2 : Primcodable CommA] {CommB : Type} [inst_3 : Primcodable CommB]
  (embed : CommA → Entry),
  Computable embed →
    ∀ (CA : Factoring.Record EA → CommA),
      Computable CA →
        ∀ (ψ : Factoring.Record EA → Prop) (ΓB : Factoring.Commitment (Factoring.prefixGrowth Entry) CommB),
          Computable ΓB.C →
            ((Factoring.Certifiable Effective.computable inferInstance fun wA x ↦ ψ wA) →
                Factoring.Verifiable Effective.computable inferInstance ΓB.C Eq (Factoring.liftedClaim embed CA ψ)) ∧
              ((∀ (h h' : CommA), embed h = embed h' → h = h') →
                (∀ (w w' : Factoring.Record EA), CA w = CA w' → w = w') →
                  Factoring.Verifiable Effective.computable inferInstance ΓB.C Eq (Factoring.liftedClaim embed CA ψ) →
                    Factoring.Certifiable Effective.computable inferInstance fun wA x ↦ ψ wA)
---
info: 'Effective.Lifting.lift_snapshot_scheme_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Effective.Lifting.lift_snapshot_scheme_iff

/--
info: Effective.Conservation.erasurePullback_certifiable_iff : ∀ (EntryR New : Type) [inst : Primcodable EntryR]
  [inst_1 : Primcodable New] {Context : Type} {φ : Factoring.Claim EntryR Context},
  Factoring.Certifiable Effective.computable inferInstance (Factoring.erasurePullback EntryR New φ) ↔
    Factoring.Certifiable Effective.computable inferInstance φ
---
info: 'Effective.Conservation.erasurePullback_certifiable_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Effective.Conservation.erasurePullback_certifiable_iff

/--
info: @Effective.Profiles.cube_realized : ∀ {Entry : Type} [inst : Denumerable Entry] (p : Factoring.Profile),
  ∃ φ, Effective.Profiles.Exact p φ
---
info: 'Effective.Profiles.cube_realized' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Effective.Profiles.cube_realized

/--
info: @Effective.Profiles.once_rule_best_computable : ∀ {Entry : Type} [inst : Denumerable Entry]
  (r : Factoring.Profile → Factoring.Profile),
  (∀ (p : Factoring.Profile) (φ : Factoring.Claim Entry Bool),
      Effective.Profiles.Holds p φ → Effective.Profiles.Holds (r p) (Factoring.once (Factoring.prefixGrowth Entry) φ)) →
    ∀ (p : Factoring.Profile), (r p).le { det := p.det, given := p.given, mono := true }
---
info: 'Effective.Profiles.once_rule_best_computable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Effective.Profiles.once_rule_best_computable

/--
info: @Effective.Profiles.conditions_realized_iff : ∀ {Entry : Type} [inst : Denumerable Entry] (d c m : Bool),
  (∃ φ,
      (Factoring.Determined φ ↔ d = true) ∧
        (Factoring.Certifiable Effective.computable inferInstance φ ↔ c = true) ∧
          (Factoring.Monotone (Factoring.prefixGrowth Entry) φ ↔ m = true)) ↔
    c = true → d = true
---
info: 'Effective.Profiles.conditions_realized_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Effective.Profiles.conditions_realized_iff

/--
info: @Effective.Profiles.profile_minimal_sufficient : ∀ {Entry : Type} [inst : Denumerable Entry],
  (∀ (φ ψ : Factoring.Claim Entry Bool),
      (Factoring.Verifiable Effective.computable inferInstance Log.idCommitment.C (Factoring.prefixGrowth Entry).grow
              φ ↔
            Factoring.Verifiable Effective.computable inferInstance Log.idCommitment.C
              (Factoring.prefixGrowth Entry).grow ψ) ∧
          (Factoring.Verifiable Effective.computable inferInstance Log.idCommitment.C Eq φ ↔
              Factoring.Verifiable Effective.computable inferInstance Log.idCommitment.C Eq ψ) ∧
            (Factoring.Verifiable Factoring.oracle () Log.idCommitment.C (Factoring.prefixGrowth Entry).grow φ ↔
                Factoring.Verifiable Factoring.oracle () Log.idCommitment.C (Factoring.prefixGrowth Entry).grow ψ) ∧
              (Factoring.Verifiable Factoring.oracle () Log.idCommitment.C Eq φ ↔
                  Factoring.Verifiable Factoring.oracle () Log.idCommitment.C Eq ψ) ∧
                (Factoring.Verifiable Effective.computable (Effective.computable.prod inferInstance inferInstance)
                      Log.idCommitment.withCtx.C (Factoring.withCtx (Factoring.prefixGrowth Entry)).grow
                      (Factoring.recorded φ) ↔
                    Factoring.Verifiable Effective.computable (Effective.computable.prod inferInstance inferInstance)
                      Log.idCommitment.withCtx.C (Factoring.withCtx (Factoring.prefixGrowth Entry)).grow
                      (Factoring.recorded ψ)) ∧
                  (Factoring.Verifiable Effective.computable (Effective.computable.prod inferInstance inferInstance)
                        Log.idCommitment.withCtx.C Eq (Factoring.recorded φ) ↔
                      Factoring.Verifiable Effective.computable (Effective.computable.prod inferInstance inferInstance)
                        Log.idCommitment.withCtx.C Eq (Factoring.recorded ψ)) ∧
                    (Factoring.Verifiable Factoring.oracle () Log.idCommitment.withCtx.C
                          (Factoring.withCtx (Factoring.prefixGrowth Entry)).grow (Factoring.recorded φ) ↔
                        Factoring.Verifiable Factoring.oracle () Log.idCommitment.withCtx.C
                          (Factoring.withCtx (Factoring.prefixGrowth Entry)).grow (Factoring.recorded ψ)) ∧
                      (Factoring.Verifiable Factoring.oracle () Log.idCommitment.withCtx.C Eq (Factoring.recorded φ) ↔
                        Factoring.Verifiable Factoring.oracle () Log.idCommitment.withCtx.C Eq (Factoring.recorded ψ)) ↔
        (Factoring.Determined φ ↔ Factoring.Determined ψ) ∧
          (Factoring.CertifiableGiven Effective.computable inferInstance inferInstance φ ↔
              Factoring.CertifiableGiven Effective.computable inferInstance inferInstance ψ) ∧
            (Factoring.Monotone (Factoring.prefixGrowth Entry) φ ↔
              Factoring.Monotone (Factoring.prefixGrowth Entry) ψ)) ∧
    ∀ (p : Factoring.Profile), ∃ φ, Effective.Profiles.Exact p φ
---
info: 'Effective.Profiles.profile_minimal_sufficient' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Effective.Profiles.profile_minimal_sufficient

/--
info: @Effective.Profiles.verdict_iff_live : ∀ {Entry : Type} [inst : Denumerable Entry] (s : Factoring.Setting)
  (φ : Factoring.Claim Entry Bool),
  Effective.Profiles.verdict s φ ↔
    (s.hidden = true → Factoring.Determined φ) ∧
      (s.stratum = true → Factoring.CertifiableGiven Effective.computable inferInstance inferInstance φ) ∧
        (s.growth = true → Factoring.Monotone (Factoring.prefixGrowth Entry) φ)
---
info: 'Effective.Profiles.verdict_iff_live' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Effective.Profiles.verdict_iff_live

/--
info: @Effective.Profiles.verdicts_complete : ∀ {Entry : Type} [inst : Denumerable Entry]
  (f : (Factoring.Setting → Bool) → Bool),
  (∀ (φ : Factoring.Claim Entry Bool), (f fun s ↦ decide (Effective.Profiles.verdict s φ)) = true) ↔
    ∀ (p : Factoring.Profile), (f fun s ↦ s.live p) = true
---
info: 'Effective.Profiles.verdicts_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Effective.Profiles.verdicts_complete

/--
info: @Effective.Profiles.completeness : ∀ {Entry : Type} [inst : Denumerable Entry],
  (∀ {R X Comm : Type} {S : Factoring.Stratum} (G : Factoring.Growth R) (κ : R → Comm) (eR : S.Enc R) (eC : S.Enc Comm)
      (eX : S.Enc X),
      S.Closed →
        S.Fn eR eC κ →
          Factoring.Cohesive (Factoring.discrete R) κ →
            (S.Dec (S.prod eC eC) fun p ↦ p.1 = p.2) →
              (S.Dec (S.prod eX eX) fun p ↦ p.1 = p.2) →
                ∀ (φ : R → X → Prop), Factoring.LocalVector fun s ↦ decide (Factoring.verdictAt G κ eC eX s φ)) ∧
    ∀ (v : Factoring.Setting → Bool),
      Factoring.LocalVector v ↔ ∃ φ, (fun s ↦ decide (Effective.Profiles.verdict s φ)) = v
---
info: 'Effective.Profiles.completeness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Effective.Profiles.completeness

/--
info: @Effective.Profiles.each_parameter_moves : ∀ {Entry : Type} [inst : Denumerable Entry] (k : Factoring.Factor),
  ∃ φ,
    Effective.Profiles.verdict { hidden := false, stratum := false, growth := false } φ ∧
      ¬Effective.Profiles.verdict (Factoring.Setting.only k) φ
---
info: 'Effective.Profiles.each_parameter_moves' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Effective.Profiles.each_parameter_moves

/--
info: @Effective.Profiles.hidden_patterns : ∀ {Entry : Type} [inst : Denumerable Entry] (v : Bool × Bool × Bool × Bool),
  (∃ φ,
      (Factoring.Verifiable Effective.computable inferInstance Log.idCommitment.C (Factoring.prefixGrowth Entry).grow
            φ ↔
          v.1 = true) ∧
        (Factoring.Verifiable Effective.computable inferInstance Log.idCommitment.C Eq φ ↔ v.2.1 = true) ∧
          (Factoring.Verifiable Factoring.oracle () Log.idCommitment.C (Factoring.prefixGrowth Entry).grow φ ↔
              v.2.2.1 = true) ∧
            (Factoring.Verifiable Factoring.oracle () Log.idCommitment.C Eq φ ↔ v.2.2.2 = true)) ↔
    v ∈
      [(false, false, false, false), (false, false, false, true), (false, true, false, true),
        (false, false, true, true), (true, true, true, true)]
---
info: 'Effective.Profiles.hidden_patterns' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Effective.Profiles.hidden_patterns

/--
info: Effective.Profiles.and_optimal : ∀ (a b : Factoring.Profile),
  ∃ φ ψ,
    Effective.Profiles.Exact a φ ∧
      Effective.Profiles.Exact b ψ ∧ Effective.Profiles.Exact (a.meet b) (Factoring.Claim.and φ ψ)
---
info: 'Effective.Profiles.and_optimal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Effective.Profiles.and_optimal

/--
info: Effective.Profiles.or_optimal : ∀ (a b : Factoring.Profile),
  ∃ φ ψ,
    Effective.Profiles.Exact a φ ∧
      Effective.Profiles.Exact b ψ ∧ Effective.Profiles.Exact (a.meet b) (Factoring.Claim.or φ ψ)
---
info: 'Effective.Profiles.or_optimal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Effective.Profiles.or_optimal

/--
info: Effective.Profiles.not_optimal : ∀ (a : Factoring.Profile),
  ∃ φ, Effective.Profiles.Exact a φ ∧ Effective.Profiles.Exact a.neg (Factoring.Claim.not φ)
---
info: 'Effective.Profiles.not_optimal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Effective.Profiles.not_optimal

/--
info: Effective.Profiles.sound_rules_below : (∀ (R : Factoring.Profile → Factoring.Profile → Factoring.Profile),
    (∀ (a b : Factoring.Profile) (φ ψ : Factoring.Claim (ℕ ⊕ ℕ) (Bool × Bool)),
        Effective.Profiles.Exact a φ →
          Effective.Profiles.Exact b ψ → Effective.Profiles.Holds (R a b) (Factoring.Claim.and φ ψ)) →
      ∀ (a b : Factoring.Profile), (R a b).le (a.meet b)) ∧
  (∀ (R : Factoring.Profile → Factoring.Profile → Factoring.Profile),
      (∀ (a b : Factoring.Profile) (φ ψ : Factoring.Claim (ℕ ⊕ ℕ) (Bool × Bool)),
          Effective.Profiles.Exact a φ →
            Effective.Profiles.Exact b ψ → Effective.Profiles.Holds (R a b) (Factoring.Claim.or φ ψ)) →
        ∀ (a b : Factoring.Profile), (R a b).le (a.meet b)) ∧
    ∀ (R : Factoring.Profile → Factoring.Profile),
      (∀ (a : Factoring.Profile) (φ : Factoring.Claim (ℕ ⊕ ℕ) (Bool × Bool)),
          Effective.Profiles.Exact a φ → Effective.Profiles.Holds (R a) (Factoring.Claim.not φ)) →
        ∀ (a : Factoring.Profile), (R a).le a.neg
---
info: 'Effective.Profiles.sound_rules_below' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Effective.Profiles.sound_rules_below

/--
info: Effective.Profiles.no_exact_profile_rule : (¬∃ f,
      ∀ (a b : Factoring.Profile) (φ ψ : Factoring.Claim ℕ Bool),
        Effective.Profiles.Exact a φ →
          Effective.Profiles.Exact b ψ → Effective.Profiles.Exact (f a b) (Factoring.Claim.and φ ψ)) ∧
  (¬∃ f,
        ∀ (a b : Factoring.Profile) (φ ψ : Factoring.Claim ℕ Bool),
          Effective.Profiles.Exact a φ →
            Effective.Profiles.Exact b ψ → Effective.Profiles.Exact (f a b) (Factoring.Claim.or φ ψ)) ∧
    ¬∃ f,
        ∀ (a : Factoring.Profile) (φ : Factoring.Claim ℕ Bool),
          Effective.Profiles.Exact a φ → Effective.Profiles.Exact (f a) (Factoring.Claim.not φ)
---
info: 'Effective.Profiles.no_exact_profile_rule' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Effective.Profiles.no_exact_profile_rule

/--
info: @Effective.Necessity.drop_permanence : ∀ {Entry Context : Type} [inst : Primcodable Entry] (e : Entry)
  [Nonempty Context],
  ∃ φ,
    Factoring.Verifiable Effective.computable inferInstance Log.idCommitment.C Eq φ ∧
      ¬Factoring.Verifiable Factoring.oracle () Log.idCommitment.C (Factoring.prefixGrowth Entry).grow φ
---
info: 'Effective.Necessity.drop_permanence' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Effective.Necessity.drop_permanence

/--
info: @Effective.Necessity.drop_checkability : ∀ {Entry Context : Type} [inst : Denumerable Entry] [Nonempty Context],
  ∃ φ,
    Factoring.Verifiable Factoring.oracle () Log.idCommitment.C (Factoring.prefixGrowth Entry).grow φ ∧
      ¬Factoring.Verifiable Effective.computable inferInstance Log.idCommitment.C (Factoring.prefixGrowth Entry).grow φ
---
info: 'Effective.Necessity.drop_checkability' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Effective.Necessity.drop_checkability

/--
info: @Effective.Necessity.context_factor_live : ∀ {Entry Context Comm : Type}
  (Γ : Factoring.Commitment (Factoring.prefixGrowth Entry) Comm),
  (∃ ξ ξ', ξ ≠ ξ') →
    ∃ φ, Factoring.Monotone (Factoring.prefixGrowth Entry) φ ∧ ¬Factoring.Verifiable Factoring.oracle () Γ.C Eq φ
---
info: 'Effective.Necessity.context_factor_live' does not depend on any axioms
-/
#guard_msgs in
#flagship Effective.Necessity.context_factor_live

/--
info: @Effective.Necessity.drop_context_unsound : ∀ {Entry Context : Type} [inst : Primcodable Entry],
  (∃ ξ ξ', ξ ≠ ξ') →
    ∃ φ ξ₀,
      (Factoring.Verifiable Effective.computable inferInstance Log.idCommitment.C (Factoring.prefixGrowth Entry).grow
          fun w x ↦ φ w ξ₀) ∧
        ¬Factoring.Verifiable Factoring.oracle () Log.idCommitment.C Eq φ
---
info: 'Effective.Necessity.drop_context_unsound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Effective.Necessity.drop_context_unsound

/--
info: @Effective.NormalForm.log_cert_mono_eq_once : ∀ {Entry X : Type} [inst : Primcodable Entry]
  (φ : Factoring.Record Entry → X → Prop),
  Factoring.Certifiable Effective.computable inferInstance φ ∧ Factoring.Monotone (Factoring.prefixGrowth Entry) φ ↔
    ∃ A,
      Factoring.Certifiable Effective.computable inferInstance A ∧ φ = Factoring.once (Factoring.prefixGrowth Entry) A
---
info: 'Effective.NormalForm.log_cert_mono_eq_once' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Effective.NormalForm.log_cert_mono_eq_once

/--
info: @Effective.NormalForm.incl_cert_mono_eq_once : ∀ {E X : Type} [inst : Primcodable E]
  (φ : Factoring.Record E → X → Prop),
  Factoring.Certifiable Effective.computable inferInstance φ ∧ Factoring.Monotone (Factoring.inclGrowth E) φ ↔
    ∃ A, Factoring.Certifiable Effective.computable inferInstance A ∧ φ = Factoring.once (Factoring.inclGrowth E) A
---
info: 'Effective.NormalForm.incl_cert_mono_eq_once' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Effective.NormalForm.incl_cert_mono_eq_once

/--
info: @Effective.Language.Fold.primrec : ∀ {Entry : Type} [inst : Primcodable Entry] [inst_1 : DecidableEq Entry]
  (c : Effective.Language.Fold Entry), Primrec fun w ↦ Log.Indexed.indexedFold c.M c.measure w 0 (List.length w)
---
info: 'Effective.Language.Fold.primrec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Effective.Language.Fold.primrec

/--
info: @Effective.Language.Fold.test_primrec : ∀ {Entry X : Type} [inst : Primcodable Entry] [inst_1 : Primcodable X]
  (c : Effective.Language.Fold Entry) (v : c.N), PrimrecPred fun p ↦ p.1.1 = v
---
info: 'Effective.Language.Fold.test_primrec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Effective.Language.Fold.test_primrec

/--
info: @Effective.Language.codeLang_complete : ∀ {Entry X : Type} [inst : Primcodable Entry] [inst_1 : Primcodable X]
  [Nonempty X], Effective.Language.codeLang.Complete
---
info: 'Effective.Language.codeLang_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Effective.Language.codeLang_complete

/--
info: @Effective.Language.exact_presentation_computable : ∀ {Entry X : Type} [inst : Primcodable Entry]
  [inst_1 : Primcodable X] [Nonempty X] (φ : Factoring.Claim Entry X),
  ∃ t, t.den = φ ∧ Factoring.Profile.Exact inferInstance inferInstance (Factoring.prefixGrowth Entry) t.ty φ
---
info: 'Effective.Language.exact_presentation_computable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Effective.Language.exact_presentation_computable

/--
info: @Effective.Release.lemmaL_verifies : ∀ {Entry : Type} [inst : Primcodable Entry] (tL : Effective.Release.Tm Entry),
  Factoring.Term.ty tL = Factoring.Profile.full →
    ∀ (z : Bool),
      ∃ σ,
        Evidence.StandsOnSeeds Effective.Release.wf Effective.Release.lab (Evidence.owesNothing Factoring.Term.ty)
            Effective.Release.P σ [Effective.Release.lemmaL tL] ∧
          Factoring.Verifiable Effective.computable inferInstance Log.idCommitment.C (Factoring.prefixGrowth Entry).grow
            fun x x_1 ↦
            ∀ r ∈ [Effective.Release.lemmaL tL], Evidence.Node.claim (fun u y ↦ Factoring.Term.den u y z) r x
---
info: 'Effective.Release.lemmaL_verifies' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Effective.Release.lemmaL_verifies

/--
info: @Effective.Release.release_never_stands : ∀ {Entry : Type} [inst : Primcodable Entry]
  (tL tT tR : Effective.Release.Tm Entry),
  ¬Factoring.Determined (Factoring.Term.den tT) →
    ∀ (σ : Evidence.EvidenceRecord Unit Unit),
      ¬Evidence.StandsOnSeeds Effective.Release.wf Effective.Release.lab (Evidence.owesNothing Factoring.Term.ty)
          Effective.Release.P σ [Effective.Release.release tL tT tR]
---
info: 'Effective.Release.release_never_stands' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Effective.Release.release_never_stands

/--
info: @Effective.Release.inhabited : ∀ {Entry : Type} [inst : Primcodable Entry] (e : Entry),
  (∃ tL, Factoring.Term.ty tL = Factoring.Profile.full ∧ Factoring.Term.den tL = Factoring.present Bool e) ∧
    ∃ tT, (Factoring.Term.den tT = fun x ξ ↦ ξ = true) ∧ ¬Factoring.Determined (Factoring.Term.den tT)
---
info: 'Effective.Release.inhabited' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Effective.Release.inhabited

/--
info: @Effective.Language.class_equation : ∀ {Entry X : Type} [inst : Primcodable Entry] [inst_1 : Primcodable X] [Nonempty X]
  (φ : Factoring.Claim Entry X),
  (∃ t, t.ty = Factoring.Profile.full ∧ t.den = φ) ↔
    Factoring.Certifiable Effective.computable inferInstance φ ∧ Factoring.Monotone (Factoring.prefixGrowth Entry) φ
---
info: 'Effective.Language.class_equation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Effective.Language.class_equation

/--
info: @Effective.Language.class_equation_verifiable : ∀ {Entry X : Type} [inst : Primcodable Entry] [inst_1 : Primcodable X]
  [Nonempty X] {Comm : Type} [inst_3 : Primcodable Comm] (Γ : Factoring.Commitment (Factoring.prefixGrowth Entry) Comm)
  (eπ : Effective.computable.Enc Γ.VCProof),
  Effective.computable.Fn inferInstance inferInstance Γ.C →
    (Effective.computable.Dec (Effective.computable.prod inferInstance (Effective.computable.prod inferInstance eπ))
        fun p ↦ Γ.VC p.1 p.2.1 p.2.2) →
      ∀ (φ : Factoring.Claim Entry X),
        (∃ t, t.ty = Factoring.Profile.full ∧ t.den = φ) ↔
          Factoring.Verifiable Effective.computable inferInstance Γ.C (Factoring.prefixGrowth Entry).grow φ
---
info: 'Effective.Language.class_equation_verifiable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Effective.Language.class_equation_verifiable

/--
info: Effective.Language.owesNothing_forced : ∀ (c : Factoring.Profile → Bool),
  (∀ (t : Factoring.Term (Log.Calculus.foldHost Effective.Language.codeLang Effective.computable_closed)),
      c t.ty = true →
        Factoring.Certifiable Effective.computable inferInstance t.den ∧
          Factoring.Monotone (Factoring.prefixGrowth ℕ) t.den) →
    ∀ {p : Factoring.Profile}, c p = true → p = Factoring.Profile.full
---
info: 'Effective.Language.owesNothing_forced' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Effective.Language.owesNothing_forced

/--
info: @Effective.Pins.stuck_pinned : ∀ {Entry : Type} [inst : Denumerable Entry] (w_t : Factoring.Record Entry),
  ¬Factoring.Certifiable Effective.computable inferInstance (Effective.NonCertifiable.stuckClaim Unit) ∧
    Factoring.Certifiable Effective.computable inferInstance
        (Factoring.asOfAlong (Factoring.prefixGrowth Entry) w_t (Effective.NonCertifiable.stuckClaim Unit)) ∧
      Factoring.Monotone (Factoring.prefixGrowth Entry)
          (Factoring.asOfAlong (Factoring.prefixGrowth Entry) w_t (Effective.NonCertifiable.stuckClaim Unit)) ∧
        Factoring.Determined
          (Factoring.asOfAlong (Factoring.prefixGrowth Entry) w_t (Effective.NonCertifiable.stuckClaim Unit))
---
info: 'Effective.Pins.stuck_pinned' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Effective.Pins.stuck_pinned

/--
info: @Effective.Pins.joint_not_certifiable : ∀ {Entry : Type} [inst : Denumerable Entry] {φ : Factoring.Claim Entry Unit},
  ¬Factoring.Certifiable Effective.computable inferInstance φ →
    ¬Factoring.Certifiable Effective.computable inferInstance fun p x ↦
        Factoring.asOfAlong (Factoring.prefixGrowth Entry) p.1 φ p.2 ()
---
info: 'Effective.Pins.joint_not_certifiable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Effective.Pins.joint_not_certifiable

/--
info: @Effective.NoBestRepair.no_least_above : ∀ {R : Type} [inst : Primcodable R] {φ : R → Unit → Prop},
  ¬Factoring.Certifiable Effective.computable inferInstance φ →
    ¬∃ ψ,
        Factoring.Certifiable Effective.computable inferInstance ψ ∧
          (∀ (w : R), φ w () → ψ w ()) ∧
            ∀ (χ : R → Unit → Prop),
              Factoring.Certifiable Effective.computable inferInstance χ →
                (∀ (w : R), φ w () → χ w ()) → ∀ (w : R), ψ w () → χ w ()
---
info: 'Effective.NoBestRepair.no_least_above' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Effective.NoBestRepair.no_least_above

/--
info: @Effective.NoBestRepair.no_greatest_below : ∀ {R : Type} [inst : Primcodable R] {φ : R → Unit → Prop},
  ¬Factoring.Certifiable Effective.computable inferInstance φ →
    ¬∃ ψ,
        Factoring.Certifiable Effective.computable inferInstance ψ ∧
          (∀ (w : R), ψ w () → φ w ()) ∧
            ∀ (χ : R → Unit → Prop),
              Factoring.Certifiable Effective.computable inferInstance χ →
                (∀ (w : R), χ w () → φ w ()) → ∀ (w : R), χ w () → ψ w ()
---
info: 'Effective.NoBestRepair.no_greatest_below' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Effective.NoBestRepair.no_greatest_below

/--
info: @Effective.NoBestRepair.iInter_member_not_certifiable : ∀ {Entry : Type} [inst : Denumerable Entry],
  ¬Factoring.Certifiable Effective.computable inferInstance fun w ξ ↦
      ∀ (c : Nat.Partrec.Code), Effective.NoBestRepair.member c w ξ
---
info: 'Effective.NoBestRepair.iInter_member_not_certifiable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#flagship Effective.NoBestRepair.iInter_member_not_certifiable

/-! ## No axiom declared

The pins above see only what a flagship reaches. The command below walks
every constant whose module has a root in this project's libraries
(`Checks.Roots.projectRoots`), reached by a flagship or not, and fails the
build if one of them is an `axiom`. -/

open Lean Elab Meta in
run_cmd do
  let env ← getEnv
  let ownModule (n : Name) : Bool :=
    match env.getModuleIdxFor? n with
    | some idx => Checks.Roots.projectRoots.contains env.header.moduleNames[idx]!.getRoot
    | none => true -- declared directly in this file
  let axioms := env.constants.toList.filterMap fun (n, ci) =>
    if ci.isAxiom && ownModule n then some n else none
  if axioms.isEmpty then
    logInfo "no axiom declarations anywhere in this project"
  else
    throwError "axiom declarations remain in project modules: {axioms}"

/-! ## The full axiom footprint

A `sorry` leaves no declaration behind: it is `sorryAx`, found only by
tracing what a proof depends on. `#axiom_scan` (`Checks.AxiomScan`) runs that
trace over every `def`, `theorem` and `opaque` the project declares, so a
stray axiom fails the build whether or not a flagship reaches it. -/

/--
info: every project declaration uses at most propext, Classical.choice, Quot.sound
-/
#guard_msgs in
#axiom_scan

/-! ## The trust-escape scan

`opaque`, `unsafe`, `@[extern]` and `@[implemented_by]` each swap a
declaration's checked content for something the kernel takes on faith, the
same way a foreign axiom would; `#trust_escape_scan` (`Checks.AxiomScan`)
fails the build on any of the four in a project module. -/

/--
info: no opaque, unsafe, @[extern] or @[implemented_by] declarations anywhere in this project
-/
#guard_msgs in
#trust_escape_scan

/-! ## The hypothesis registry

A strict accounting of every flagship's own hypotheses (`Checks.Hypotheses`):
each head registered once, by class, against the extraction `[OM12]`
records and `[OM13]`, `[OM15]` rule on. The scan below (`#hypothesis_scan`)
fails the build the moment a flagship carries a head this list does not
name. -/

-- The model's grants and components, and the structures that carry them.
register_hypothesis Factoring.Commitment standard
  "the deployed object, an authenticated data structure's root with sound \
   and complete consistency proofs (Certificate Transparency, RFC 9162; \
   M. Chase, S. Meiklejohn, Transparency overlays and applications, CCS \
   2016). It supplies the first grant (Commitment.cohesive) and is not \
   one."
register_hypothesis Factoring.Commitment.sound standard
  "consistency-proof soundness, which a deployment supplies under \
   collision resistance (as above); a failure exhibits a collision the \
   reach can tell apart (enduring_sound_or_distinguishable_collision)."
register_hypothesis Factoring.Commitment.complete standard
  "every growth has a consistency proof (RFC 9162, as above)."
register_hypothesis Factoring.Binding necessary Factoring.grant_needed
register_hypothesis Factoring.Cohesive grant
register_hypothesis Factoring.Growth grant
register_hypothesis Factoring.Growth.refl standard
  "A snapshot is a growth of itself; Growth.refl."
register_hypothesis Log.Window.OpeningSound grant
register_hypothesis Log.Window.OpeningCompleteOn grant
register_hypothesis Log.Consistency.PeakBinding grant
register_hypothesis Log.Width.PointSound grant
register_hypothesis Log.Width.PointComplete grant
register_hypothesis Log.Boundary.UnitNonOverRevealing grant
register_hypothesis Log.CompactRange.ValidCompact grant
register_hypothesis Log.Calculus.Lang discharged Effective.Language.codeLang_complete
register_hypothesis Log.Calculus.Lang.fold_fn discharged Effective.Language.codeLang_complete
register_hypothesis Log.Calculus.Lang.test_dec discharged Effective.Language.codeLang_complete
register_hypothesis Log.Calculus.Lang.take_fn discharged Effective.Language.codeLang_complete
register_hypothesis Log.Calculus.Lang.len_dec discharged Effective.Language.codeLang_complete
register_hypothesis Log.Calculus.Lang.Complete discharged Effective.Language.codeLang_complete
register_hypothesis Log.FoldMonoid standard
  "A hand-rolled monoid (op, e, assoc, id_left, id_right); standard algebra."
register_hypothesis Log.FoldMonoid.assoc standard "A monoid law."
register_hypothesis Log.FoldMonoid.id_left standard "A monoid law."
register_hypothesis Log.FoldMonoid.id_right standard "A monoid law."
register_hypothesis Factoring.Host definitional
register_hypothesis Factoring.Host.det_sound definitional
register_hypothesis Factoring.Host.given_sound definitional
register_hypothesis Factoring.Host.mono_sound definitional

-- Class (b): other hypotheses.
register_hypothesis Factoring.Stratum.Closed standard
  "closure of a verifier class under reindexing, ∧, composition and \
   pairing; a primary doctrine, every Kleene class meets it."
register_hypothesis Factoring.Stratum.Fn standard
  "a hash family and a commitment scheme are efficiently computable by \
   definition (J. Katz, Y. Lindell, Introduction to Modern Cryptography, \
   the definitions of hash functions and commitment schemes); sufficient, \
   not necessary (a commitment carrying a computable copy of the record \
   admits the verifier without itself being computable)."
register_hypothesis Factoring.Stratum.Dec standard
  "comparing committed values and contexts is decided at every stratum the \
   development instantiates: trivially at the oracle, and at the \
   computable stratum by computable_dec_eq. The same field also decides \
   the deployed verifier's extension check, an efficient algorithm by \
   definition (Katz–Lindell, as above); sufficient, not necessary."
register_hypothesis Factoring.Stratum.DecOr standard
  "a primitive sufficient condition for CertifiableOr (certifiableOr_of_decOr); \
   met at both strata."
register_hypothesis Factoring.CertifiableOr necessary Factoring.or_needed
register_hypothesis WellFounded discharged Factoring.prefix_strict_wf
register_hypothesis Factoring.Reflexive definitional
register_hypothesis Factoring.Transitive argued
  "prefix and inclusion growth are transitive; used only by the lifting chain."
register_hypothesis Factoring.DownLinear necessary
  Factoring.divergence_monotone_needs_downLinear
register_hypothesis Factoring.Setting.Premises definitional
register_hypothesis Log.Boundary.QueryLocal definitional
register_hypothesis Factoring.ErasesNothing definitional
register_hypothesis Factoring.Cover definitional
register_hypothesis Factoring.ReadsLift definitional
register_hypothesis Factoring.Incl definitional
register_hypothesis Nonempty standard
  "with one context, determination is trivial and the impossibility \
   examples cannot exist; necessary in kind."
register_hypothesis DecidableEq standard "data are decidable at the computable stratum."
register_hypothesis Primcodable standard "data are encodable at the computable stratum."
register_hypothesis Denumerable standard "data are encodable at the computable stratum."
register_hypothesis Inhabited argued
  "Lean-only: with no entries every record is empty and the theorem holds \
   trivially, so the hypothesis excludes only the degenerate log, never a \
   mathematical claim."
register_hypothesis Preorder standard
  "the growth read off a preorder (adequacy); any preorder is one instance."
register_hypothesis TopologicalSpace standard
  "the ambient space adequacy reads openness in."
register_hypothesis Topology.IsUpperSet standard
  "Mathlib's own Alexandrov topology of a preorder; independent of this \
   development, after Smyth, Abramsky and Vickers."

-- Non-vacuity: a pinned flagship exemplifying each bundle, where one exists.
register_example Log.Window.OpeningSound Log.Window.honestOpener_sound
register_example Log.Window.OpeningCompleteOn Log.Window.honestOpener_complete
register_example Factoring.Stratum.Closed Factoring.oracle_closed
register_example Factoring.Stratum.Closed Effective.computable_closed
register_example Log.Calculus.Lang Effective.Language.codeLang_complete
register_example Log.Calculus.Lang.Complete Effective.Language.codeLang_complete
register_example WellFounded Factoring.prefix_strict_wf
register_example Factoring.Binding Factoring.prefix_commitment_binds
register_example Factoring.Commitment Log.idCommitment
register_example Factoring.Commitment.sound Log.idCommitment
register_example Factoring.Commitment.complete Log.idCommitment
register_example Log.Consistency.PeakBinding Log.Consistency.entriesComb_peakBinding
register_example Log.Width.PointSound Log.Width.honestPointOpener_sound
register_example Log.Width.PointComplete Log.Width.honestPointOpener_complete
register_example Log.Boundary.UnitNonOverRevealing Log.Boundary.id_unitNonOverRevealing

/--
info: Factoring.Commitment: 44 — Factoring.enduringVerifier_sound, Factoring.enduringVerifier_accepts_iff, Factoring.enduringVerifier_accepts_iff_monotone, Factoring.characterization, Factoring.Commitment.cohesive, Factoring.factoring_forced, Factoring.prefix_commitment_binds, Factoring.characterization_given, Factoring.verifiable_positive_closure, Factoring.LiftChain.andScheme_enduringSound, Factoring.enduringScheme_imageSound_iff, Log.characterization_oracle, Log.snapshot_oracle, Log.endurance_construction, Log.endurance_iff_monotone, Log.Boundary.representation, Log.Boundary.id_unitNonOverRevealing, Log.Boundary.representation_flat, Log.Window.windowScheme_certCost, Log.Window.count_certCost, Log.Window.absence_count_certCost, Log.Window.accepted_verifies, Log.Window.honestOpener_sound, Log.Window.honestOpener_complete, Log.Consistency.compact_nonOverRevealing, Log.Consistency.compactWindow_representation, Log.BoundaryIff.boundary_iff, Log.BoundaryIff.foldQuery_scheme, Log.BoundaryIff.carrier_is_answers, Log.BoundaryIff.free_scheme, Log.Consistency.compactPrefixScheme_certLen, Log.Consistency.compactPrefixScheme_certCost, Log.Consistency.extends_of_accepted, Log.Width.honestPointOpener_sound, Log.Width.honestPointOpener_complete, Log.Width.pointScheme_enduringSound, Log.Width.pointScheme_cost, Log.OffImage.windowScheme_not_imageSound, Evidence.closed_fixed_verifiable, Evidence.vouch_refutation_verifiable, Effective.characterization, Effective.Lifting.lift_snapshot_scheme_iff, Effective.Necessity.context_factor_live, Effective.Language.class_equation_verifiable; example Log.idCommitment
Factoring.Commitment.sound: 44 — Factoring.enduringVerifier_sound, Factoring.enduringVerifier_accepts_iff, Factoring.enduringVerifier_accepts_iff_monotone, Factoring.characterization, Factoring.Commitment.cohesive, Factoring.factoring_forced, Factoring.prefix_commitment_binds, Factoring.characterization_given, Factoring.verifiable_positive_closure, Factoring.LiftChain.andScheme_enduringSound, Factoring.enduringScheme_imageSound_iff, Log.characterization_oracle, Log.snapshot_oracle, Log.endurance_construction, Log.endurance_iff_monotone, Log.Boundary.representation, Log.Boundary.id_unitNonOverRevealing, Log.Boundary.representation_flat, Log.Window.windowScheme_certCost, Log.Window.count_certCost, Log.Window.absence_count_certCost, Log.Window.accepted_verifies, Log.Window.honestOpener_sound, Log.Window.honestOpener_complete, Log.Consistency.compact_nonOverRevealing, Log.Consistency.compactWindow_representation, Log.BoundaryIff.boundary_iff, Log.BoundaryIff.foldQuery_scheme, Log.BoundaryIff.carrier_is_answers, Log.BoundaryIff.free_scheme, Log.Consistency.compactPrefixScheme_certLen, Log.Consistency.compactPrefixScheme_certCost, Log.Consistency.extends_of_accepted, Log.Width.honestPointOpener_sound, Log.Width.honestPointOpener_complete, Log.Width.pointScheme_enduringSound, Log.Width.pointScheme_cost, Log.OffImage.windowScheme_not_imageSound, Evidence.closed_fixed_verifiable, Evidence.vouch_refutation_verifiable, Effective.characterization, Effective.Lifting.lift_snapshot_scheme_iff, Effective.Necessity.context_factor_live, Effective.Language.class_equation_verifiable; example Log.idCommitment
Factoring.Commitment.complete: 44 — Factoring.enduringVerifier_sound, Factoring.enduringVerifier_accepts_iff, Factoring.enduringVerifier_accepts_iff_monotone, Factoring.characterization, Factoring.Commitment.cohesive, Factoring.factoring_forced, Factoring.prefix_commitment_binds, Factoring.characterization_given, Factoring.verifiable_positive_closure, Factoring.LiftChain.andScheme_enduringSound, Factoring.enduringScheme_imageSound_iff, Log.characterization_oracle, Log.snapshot_oracle, Log.endurance_construction, Log.endurance_iff_monotone, Log.Boundary.representation, Log.Boundary.id_unitNonOverRevealing, Log.Boundary.representation_flat, Log.Window.windowScheme_certCost, Log.Window.count_certCost, Log.Window.absence_count_certCost, Log.Window.accepted_verifies, Log.Window.honestOpener_sound, Log.Window.honestOpener_complete, Log.Consistency.compact_nonOverRevealing, Log.Consistency.compactWindow_representation, Log.BoundaryIff.boundary_iff, Log.BoundaryIff.foldQuery_scheme, Log.BoundaryIff.carrier_is_answers, Log.BoundaryIff.free_scheme, Log.Consistency.compactPrefixScheme_certLen, Log.Consistency.compactPrefixScheme_certCost, Log.Consistency.extends_of_accepted, Log.Width.honestPointOpener_sound, Log.Width.honestPointOpener_complete, Log.Width.pointScheme_enduringSound, Log.Width.pointScheme_cost, Log.OffImage.windowScheme_not_imageSound, Evidence.closed_fixed_verifiable, Evidence.vouch_refutation_verifiable, Effective.characterization, Effective.Lifting.lift_snapshot_scheme_iff, Effective.Necessity.context_factor_live, Effective.Language.class_equation_verifiable; example Log.idCommitment
Factoring.Binding: 3 — Factoring.pullback_of_binding, Factoring.cohesive_of_binding, Factoring.factoring_forced; example Factoring.prefix_commitment_binds
Factoring.Cohesive: 26 — Factoring.snapshot, Factoring.Cohesive.mono, Factoring.presence_endures_iff_erases_nothing, Factoring.characterization_cohesive, Factoring.verifiable_iff_certifiable_monotone, Factoring.Cohesive.withCtx, Factoring.non_crossing_hidden_S_eq, Factoring.non_crossing_hidden_oracle_G, Factoring.non_crossing_hidden_oracle_eq, Factoring.non_crossing_recorded_S_G, Factoring.non_crossing_recorded_S_eq, Factoring.non_crossing_recorded_oracle_G, Factoring.non_crossing_recorded_oracle_eq, Factoring.verdictAt_local, Factoring.verdictVector_eq_live, Factoring.verdicts_iff_profile, Factoring.verdict_laws_iff_image, Factoring.verdictAt_forced, Factoring.design_S_G, Factoring.design_oracle_G, Factoring.asOfStar_verifiable, Factoring.refuted_verifiable, Factoring.divergence_enduring, Factoring.splitClaim_snapshot, Evidence.standsOnSeeds_verifiable, Effective.verifiable_iff_isOpen
Factoring.Growth: 89 — Factoring.Verifiable.monotone, Factoring.writeOnce_iff, Factoring.writeOnce_sorts_admission, Factoring.enduringVerifier_sound, Factoring.enduringVerifier_accepts_iff, Factoring.enduringVerifier_accepts_iff_monotone, Factoring.enduringVerifier_sound_or_ungrown, Factoring.characterization, Factoring.verifiable_of_pullback, Factoring.verifiable_iff_pullback, Factoring.pullback_id_iff, Factoring.oracle_cohesive_iff, Factoring.cohesive_of_uniform_oracle, Factoring.cohesive_of_binding, Factoring.Cohesive.mono, Factoring.Cohesive.mono, Factoring.Commitment.cohesive, Factoring.noncohesive_pair_of_failure, Factoring.factoring_forced, Factoring.commitment_iff_ker_nbhd, Factoring.binding_iff_nbhd_separates, Factoring.binding_iff_antisymm, Factoring.certifiedGrowth, Factoring.certifiedCommitment, Factoring.grow_le_certifiedGrowth, Factoring.monotone_of_certifiedGrowth, Factoring.enduring_sound_or_distinguishable_collision, Factoring.deployed_instance, Factoring.presence_endures_iff_erases_nothing, Factoring.enduring_le_iff_star_le, Factoring.enduring_le_iff_star_le, Factoring.enduring_eq_iff_star_eq, Factoring.enduring_eq_iff_star_eq, Factoring.characterization_given, Factoring.characterization_cohesive, Factoring.verifiable_iff_certifiable_monotone, Factoring.verifiable_positive_closure, Factoring.Profile.Holds.and, Factoring.Profile.Holds.or, Factoring.Profile.Holds.not, Factoring.exact_not_rule, Factoring.and_mono_summary_injective, Factoring.record_all_least_owed, Factoring.owesUnder_const_iff, Factoring.Cohesive.withCtx, Factoring.cohesive_withCtx_iff, Factoring.non_crossing_hidden_oracle_G, Factoring.non_crossing_recorded_S_G, Factoring.non_crossing_recorded_oracle_G, Factoring.non_crossing, Factoring.verdictC_iff, Factoring.verdictAt_iff_live, Factoring.verdictAt_commitment_invariant, Factoring.premises_iff, Factoring.verdictAt_iff_nothing_owed, Factoring.owes_iff_only_fails, Factoring.verdictAt_iff_each_only, Factoring.verdictAt_local, Factoring.verdictAt_localOn, Factoring.owes_iff_setting, Factoring.verdictVector_eq_live, Factoring.verdicts_iff_profile, Factoring.verdict_laws_iff_image, Factoring.verdictAt_forced, Factoring.growth_face, Factoring.design_S_G, Factoring.design_oracle_G, Factoring.owes_witness_iff, Factoring.repair_monotone, Factoring.asOf_joint_monotone, Factoring.asOfStar_verifiable, Factoring.once_least, Factoring.once_certifiableGiven, Factoring.once_graph_necessary, Factoring.conditions_stable_formers, Factoring.or_needed, Factoring.anchors_interval, Factoring.cert_mono_eq_once, Factoring.Term.sound, Factoring.all_full, Factoring.refuted_verifiable, Factoring.conservation_monotone_iff, Factoring.conservation_monotone_iff, Factoring.LiftChain.andScheme_enduringSound, Factoring.enduringScheme_imageSound_iff, Factoring.oneView_agreement_undetermined, Factoring.divergence_monotone, Factoring.divergence_monotone, Effective.characterization
Factoring.Growth.refl: 89 — Factoring.Verifiable.monotone, Factoring.writeOnce_iff, Factoring.writeOnce_sorts_admission, Factoring.enduringVerifier_sound, Factoring.enduringVerifier_accepts_iff, Factoring.enduringVerifier_accepts_iff_monotone, Factoring.enduringVerifier_sound_or_ungrown, Factoring.characterization, Factoring.verifiable_of_pullback, Factoring.verifiable_iff_pullback, Factoring.pullback_id_iff, Factoring.oracle_cohesive_iff, Factoring.cohesive_of_uniform_oracle, Factoring.cohesive_of_binding, Factoring.Cohesive.mono, Factoring.Cohesive.mono, Factoring.Commitment.cohesive, Factoring.noncohesive_pair_of_failure, Factoring.factoring_forced, Factoring.commitment_iff_ker_nbhd, Factoring.binding_iff_nbhd_separates, Factoring.binding_iff_antisymm, Factoring.certifiedGrowth, Factoring.certifiedCommitment, Factoring.grow_le_certifiedGrowth, Factoring.monotone_of_certifiedGrowth, Factoring.enduring_sound_or_distinguishable_collision, Factoring.deployed_instance, Factoring.presence_endures_iff_erases_nothing, Factoring.enduring_le_iff_star_le, Factoring.enduring_le_iff_star_le, Factoring.enduring_eq_iff_star_eq, Factoring.enduring_eq_iff_star_eq, Factoring.characterization_given, Factoring.characterization_cohesive, Factoring.verifiable_iff_certifiable_monotone, Factoring.verifiable_positive_closure, Factoring.Profile.Holds.and, Factoring.Profile.Holds.or, Factoring.Profile.Holds.not, Factoring.exact_not_rule, Factoring.and_mono_summary_injective, Factoring.record_all_least_owed, Factoring.owesUnder_const_iff, Factoring.Cohesive.withCtx, Factoring.cohesive_withCtx_iff, Factoring.non_crossing_hidden_oracle_G, Factoring.non_crossing_recorded_S_G, Factoring.non_crossing_recorded_oracle_G, Factoring.non_crossing, Factoring.verdictC_iff, Factoring.verdictAt_iff_live, Factoring.verdictAt_commitment_invariant, Factoring.premises_iff, Factoring.verdictAt_iff_nothing_owed, Factoring.owes_iff_only_fails, Factoring.verdictAt_iff_each_only, Factoring.verdictAt_local, Factoring.verdictAt_localOn, Factoring.owes_iff_setting, Factoring.verdictVector_eq_live, Factoring.verdicts_iff_profile, Factoring.verdict_laws_iff_image, Factoring.verdictAt_forced, Factoring.growth_face, Factoring.design_S_G, Factoring.design_oracle_G, Factoring.owes_witness_iff, Factoring.repair_monotone, Factoring.asOf_joint_monotone, Factoring.asOfStar_verifiable, Factoring.once_least, Factoring.once_certifiableGiven, Factoring.once_graph_necessary, Factoring.conditions_stable_formers, Factoring.or_needed, Factoring.anchors_interval, Factoring.cert_mono_eq_once, Factoring.Term.sound, Factoring.all_full, Factoring.refuted_verifiable, Factoring.conservation_monotone_iff, Factoring.conservation_monotone_iff, Factoring.LiftChain.andScheme_enduringSound, Factoring.enduringScheme_imageSound_iff, Factoring.oneView_agreement_undetermined, Factoring.divergence_monotone, Factoring.divergence_monotone, Effective.characterization
Log.Window.OpeningSound: 6 — Log.Window.windowScheme_certCost, Log.Window.count_certCost, Log.Window.absence_count_certCost, Log.Consistency.compactWindow_representation, Log.Consistency.compactPrefixScheme_certCost, Log.Consistency.extends_of_accepted; example Log.Window.honestOpener_sound
Log.Window.OpeningCompleteOn: 8 — Log.Window.windowScheme_certCost, Log.Window.count_certCost, Log.Window.absence_count_certCost, Log.Window.accepted_verifies, Log.Consistency.compactWindow_representation, Log.Consistency.compactPrefixScheme_certLen, Log.Consistency.compactPrefixScheme_certCost, Log.Consistency.extends_of_accepted; example Log.Window.honestOpener_complete
Log.Consistency.PeakBinding: 1 — Log.Consistency.extends_of_accepted; example Log.Consistency.entriesComb_peakBinding
Log.Width.PointSound: 1 — Log.Width.pointScheme_enduringSound; example Log.Width.honestPointOpener_sound
Log.Width.PointComplete: 2 — Log.Width.pointScheme_enduringSound, Log.Width.pointScheme_cost; example Log.Width.honestPointOpener_complete
Log.Boundary.UnitNonOverRevealing: 1 — Log.Boundary.representation_flat; example Log.Boundary.id_unitNonOverRevealing
Log.CompactRange.ValidCompact: 1 — Log.CompactRange.ValidCompact.prefix_length_le
Log.Calculus.Lang: 10 — Log.Calculus.FAtom.given_sound, Log.Calculus.FAtom.mono_sound, Log.Calculus.blind_kind, Log.Calculus.blind_den, Log.Calculus.exact_presentation, Log.Calculus.full_endures, Evidence.Endures.closed_endures, Evidence.Endures.standsOnSeeds_all_full, Evidence.Endures.standsOnSeeds_parts_full, Evidence.standsOnSeeds_verifiable; example Effective.Language.codeLang_complete
Log.Calculus.Lang.fold_fn: 10 — Log.Calculus.FAtom.given_sound, Log.Calculus.FAtom.mono_sound, Log.Calculus.blind_kind, Log.Calculus.blind_den, Log.Calculus.exact_presentation, Log.Calculus.full_endures, Evidence.Endures.closed_endures, Evidence.Endures.standsOnSeeds_all_full, Evidence.Endures.standsOnSeeds_parts_full, Evidence.standsOnSeeds_verifiable
Log.Calculus.Lang.test_dec: 10 — Log.Calculus.FAtom.given_sound, Log.Calculus.FAtom.mono_sound, Log.Calculus.blind_kind, Log.Calculus.blind_den, Log.Calculus.exact_presentation, Log.Calculus.full_endures, Evidence.Endures.closed_endures, Evidence.Endures.standsOnSeeds_all_full, Evidence.Endures.standsOnSeeds_parts_full, Evidence.standsOnSeeds_verifiable
Log.Calculus.Lang.take_fn: 10 — Log.Calculus.FAtom.given_sound, Log.Calculus.FAtom.mono_sound, Log.Calculus.blind_kind, Log.Calculus.blind_den, Log.Calculus.exact_presentation, Log.Calculus.full_endures, Evidence.Endures.closed_endures, Evidence.Endures.standsOnSeeds_all_full, Evidence.Endures.standsOnSeeds_parts_full, Evidence.standsOnSeeds_verifiable
Log.Calculus.Lang.len_dec: 10 — Log.Calculus.FAtom.given_sound, Log.Calculus.FAtom.mono_sound, Log.Calculus.blind_kind, Log.Calculus.blind_den, Log.Calculus.exact_presentation, Log.Calculus.full_endures, Evidence.Endures.closed_endures, Evidence.Endures.standsOnSeeds_all_full, Evidence.Endures.standsOnSeeds_parts_full, Evidence.standsOnSeeds_verifiable
Log.Calculus.Lang.Complete: 1 — Log.Calculus.exact_presentation; example Effective.Language.codeLang_complete
Log.FoldMonoid: 12 — Log.Indexed.isLocalHom_iff_fold, Log.Boundary.representation, Log.Boundary.id_unitNonOverRevealing, Log.Boundary.representation_flat, Log.Window.windowScheme_certCost, Log.Window.accepted_verifies, Log.Window.honestOpener_sound, Log.Window.honestOpener_complete, Log.BoundaryIff.foldQuery_answersCompose, Log.BoundaryIff.foldQuery_scheme, Log.BoundaryIff.carrier_is_answers, Log.OffImage.windowScheme_not_imageSound
Log.FoldMonoid.assoc: 12 — Log.Indexed.isLocalHom_iff_fold, Log.Boundary.representation, Log.Boundary.id_unitNonOverRevealing, Log.Boundary.representation_flat, Log.Window.windowScheme_certCost, Log.Window.accepted_verifies, Log.Window.honestOpener_sound, Log.Window.honestOpener_complete, Log.BoundaryIff.foldQuery_answersCompose, Log.BoundaryIff.foldQuery_scheme, Log.BoundaryIff.carrier_is_answers, Log.OffImage.windowScheme_not_imageSound
Log.FoldMonoid.id_left: 12 — Log.Indexed.isLocalHom_iff_fold, Log.Boundary.representation, Log.Boundary.id_unitNonOverRevealing, Log.Boundary.representation_flat, Log.Window.windowScheme_certCost, Log.Window.accepted_verifies, Log.Window.honestOpener_sound, Log.Window.honestOpener_complete, Log.BoundaryIff.foldQuery_answersCompose, Log.BoundaryIff.foldQuery_scheme, Log.BoundaryIff.carrier_is_answers, Log.OffImage.windowScheme_not_imageSound
Log.FoldMonoid.id_right: 12 — Log.Indexed.isLocalHom_iff_fold, Log.Boundary.representation, Log.Boundary.id_unitNonOverRevealing, Log.Boundary.representation_flat, Log.Window.windowScheme_certCost, Log.Window.accepted_verifies, Log.Window.honestOpener_sound, Log.Window.honestOpener_complete, Log.BoundaryIff.foldQuery_answersCompose, Log.BoundaryIff.foldQuery_scheme, Log.BoundaryIff.carrier_is_answers, Log.OffImage.windowScheme_not_imageSound
Factoring.Host: 2 — Factoring.Term.sound, Factoring.all_full
Factoring.Host.det_sound: 2 — Factoring.Term.sound, Factoring.all_full
Factoring.Host.given_sound: 2 — Factoring.Term.sound, Factoring.all_full
Factoring.Host.mono_sound: 2 — Factoring.Term.sound, Factoring.all_full
Factoring.Stratum.Closed: 38 — Factoring.Verifiable.certifiable, Factoring.characterization, Factoring.snapshot, Factoring.factoring_forced, Factoring.record_more_keeps_certifiable, Factoring.certifiableUnder_iff_given, Factoring.certifiable_iff_det_given_at, Factoring.characterization_given, Factoring.characterization_cohesive, Factoring.verifiable_iff_certifiable_monotone, Factoring.verifiable_positive_closure, Factoring.Profile.Holds.and, Factoring.Stratum.Closed.dec_eq_prod, Factoring.non_crossing_hidden_S_eq, Factoring.non_crossing_recorded_S_G, Factoring.non_crossing_recorded_S_eq, Factoring.verdictAt_local, Factoring.verdictVector_eq_live, Factoring.verdicts_iff_profile, Factoring.verdict_laws_iff_image, Factoring.verdictAt_forced, Factoring.stratum_face, Factoring.design_S_G, Factoring.design_S_Eq, Factoring.repair_certifiable, Factoring.once_certifiableGiven, Factoring.once_graph_necessary, Factoring.cert_mono_eq_once, Factoring.Term.sound, Factoring.conservation_certifiable_iff, Log.Calculus.FAtom.given_sound, Log.Calculus.exact_presentation, Log.Calculus.full_endures, Log.Calculus.no_exact_profile_rule, Evidence.Endures.closed_endures, Evidence.Endures.standsOnSeeds_all_full, Evidence.Endures.standsOnSeeds_parts_full, Evidence.standsOnSeeds_verifiable; example Factoring.oracle_closed
Factoring.Stratum.Fn: 24 — Factoring.Verifiable.certifiable, Factoring.characterization, Factoring.snapshot, Factoring.factoring_forced, Factoring.record_more_keeps_certifiable, Factoring.certifiableUnder_iff_given, Factoring.characterization_given, Factoring.characterization_cohesive, Factoring.verifiable_iff_certifiable_monotone, Factoring.verifiable_positive_closure, Factoring.non_crossing_hidden_S_eq, Factoring.non_crossing_recorded_S_G, Factoring.non_crossing_recorded_S_eq, Factoring.verdictAt_local, Factoring.verdictVector_eq_live, Factoring.verdicts_iff_profile, Factoring.verdict_laws_iff_image, Factoring.verdictAt_forced, Factoring.design_S_G, Factoring.design_S_Eq, Factoring.conservation_certifiable_iff, Factoring.conservation_certifiable_iff, Evidence.standsOnSeeds_verifiable, Effective.Language.class_equation_verifiable
Factoring.Stratum.Dec: 32 — Factoring.characterization, Factoring.snapshot, Factoring.factoring_forced, Factoring.certifiableUnder_iff_given, Factoring.characterization_given, Factoring.characterization_cohesive, Factoring.verifiable_iff_certifiable_monotone, Factoring.verifiable_positive_closure, Factoring.Stratum.Closed.dec_eq_prod, Factoring.Stratum.Closed.dec_eq_prod, Factoring.non_crossing_hidden_S_eq, Factoring.non_crossing_recorded_S_G, Factoring.non_crossing_recorded_S_G, Factoring.non_crossing_recorded_S_eq, Factoring.non_crossing_recorded_S_eq, Factoring.verdictAt_local, Factoring.verdictAt_local, Factoring.verdictVector_eq_live, Factoring.verdictVector_eq_live, Factoring.verdicts_iff_profile, Factoring.verdicts_iff_profile, Factoring.verdict_laws_iff_image, Factoring.verdict_laws_iff_image, Factoring.verdictAt_forced, Factoring.verdictAt_forced, Factoring.design_S_G, Factoring.design_S_Eq, Log.Calculus.no_exact_profile_rule, Log.Calculus.no_exact_profile_rule, Log.Calculus.no_exact_profile_rule, Evidence.standsOnSeeds_verifiable, Effective.Language.class_equation_verifiable
Factoring.Stratum.DecOr: 4 — Log.Calculus.full_endures, Evidence.Endures.closed_endures, Evidence.Endures.standsOnSeeds_all_full, Evidence.standsOnSeeds_verifiable
Factoring.CertifiableOr: 3 — Factoring.Profile.Holds.or, Factoring.Term.sound, Log.Calculus.no_exact_profile_rule
WellFounded: 1 — Factoring.anchors_interval; example Factoring.prefix_strict_wf
Factoring.Reflexive: 5 — Factoring.Verifiable.collapse, Factoring.Verifiable.determined, Factoring.Verifiable.certifiable, Factoring.determination_face, Factoring.repair_determination
Factoring.Transitive: 2 — Factoring.binding_iff_antisymm, Factoring.divergence_monotone
Factoring.DownLinear: 1 — Factoring.divergence_monotone
Factoring.Setting.Premises: 6 — Factoring.verdictAt_iff_live, Factoring.verdictAt_commitment_invariant, Factoring.verdictAt_commitment_invariant, Factoring.verdictAt_iff_nothing_owed, Factoring.owes_iff_only_fails, Factoring.verdictAt_iff_each_only
Log.Boundary.QueryLocal: 4 — Log.Boundary.representation, Log.BoundaryIff.boundary_iff, Log.BoundaryIff.answersCompose_iff_syntactic, Log.BoundaryIff.free_scheme
Factoring.ErasesNothing: 2 — Factoring.refuted_verifiable, Factoring.LiftChain.andScheme_enduringSound
Factoring.Cover: 1 — Factoring.three_cover_unique
Factoring.ReadsLift: 1 — Factoring.forced_of_readsLift
Factoring.Incl: 5 — Evidence.distance_anti_evidence_of_provenanceThreshold, Evidence.classify_rank_monotone, Evidence.owedCount_anti, Evidence.inflated_anti, Evidence.accommodated_mono
Nonempty: 21 — Factoring.oracle_cohesive_iff, Factoring.cohesive_of_uniform_oracle, Factoring.snapshot_kernel_necessity, Factoring.snapshot_eq_iff_kernel_eq, Factoring.binding_of_uniform_snapshot, Factoring.presence_endures_iff_erases_nothing, Factoring.enduring_le_iff_star_le, Factoring.enduring_eq_iff_star_eq, Factoring.cohesive_withCtx_iff, Factoring.enduringScheme_imageSound_iff, Factoring.no_enduring_scheme_for_view_consistency, Log.Consistency.extends_of_accepted, Log.Calculus.exact_presentation, Evidence.discharges_nonvacuous, Effective.NonCertifiable.stuckClaim_not_certifiable, Effective.Necessity.drop_permanence, Effective.Necessity.drop_checkability, Effective.Language.codeLang_complete, Effective.Language.exact_presentation_computable, Effective.Language.class_equation, Effective.Language.class_equation_verifiable
DecidableEq: 39 — Evidence.vouched_iff, Evidence.closedClaim_monotone, Evidence.closed_fixed_verifiable, Evidence.standsOnSeeds_enduring, Evidence.distance_eq_card_established, Evidence.distance_eq_card_established, Evidence.seed_mem_openSurface, Evidence.standsOnSeeds_subset_provenanceThreshold, Evidence.standsOnSeeds_iff_closed_or_seed, Evidence.provenanceThreshold_iff_reliedOn_determined, Evidence.reliedOnClaim_monotone_of_provenanceThreshold, Evidence.distance_anti_evidence_of_provenanceThreshold, Evidence.distance_anti_evidence_of_provenanceThreshold, Evidence.openSurface_partition, Evidence.openSurface_partition, Evidence.classify_rank_monotone, Evidence.standsOnSeeds_necessary, Evidence.attainable_iff, Evidence.provenanceThreshold_attainable_iff, Evidence.seeds_least, Evidence.owedCount_anti, Evidence.owedCount_anti, Evidence.owedCount_eq_zero_iff, Evidence.owedCount_eq_zero_iff, Evidence.closed_iff_owes_nothing, Evidence.linRealization, Evidence.openSurface_of_linRecord, Evidence.openSurface_of_linRecord, Evidence.Endures.closed_endures, Evidence.Endures.standsOnSeeds_all_full, Evidence.Endures.standsOnSeeds_parts_full, Evidence.standsOnSeeds_verifiable, Evidence.Endures.endures_not_closed, Evidence.bounded_or_defeasible_of_provenanceThreshold, Evidence.strikes_or_contradicts, Evidence.strikeable_iff_of_provenanceThreshold, Evidence.identified_no_naming_fault, Evidence.inflated_anti, Effective.Language.Fold.primrec
Primcodable: 32 — Effective.computable_dec_eq, Effective.characterization, Effective.characterization, Effective.characterization, Effective.NonCertifiable.provable_certifiable, Effective.Lifting.lift_snapshot_scheme_iff, Effective.Lifting.lift_snapshot_scheme_iff, Effective.Lifting.lift_snapshot_scheme_iff, Effective.Lifting.lift_snapshot_scheme_iff, Effective.Conservation.erasurePullback_certifiable_iff, Effective.Conservation.erasurePullback_certifiable_iff, Effective.Necessity.drop_permanence, Effective.Necessity.drop_context_unsound, Effective.NormalForm.log_cert_mono_eq_once, Effective.NormalForm.incl_cert_mono_eq_once, Effective.Language.Fold.primrec, Effective.Language.Fold.test_primrec, Effective.Language.Fold.test_primrec, Effective.Language.codeLang_complete, Effective.Language.codeLang_complete, Effective.Language.exact_presentation_computable, Effective.Language.exact_presentation_computable, Effective.Release.lemmaL_verifies, Effective.Release.release_never_stands, Effective.Release.inhabited, Effective.Language.class_equation, Effective.Language.class_equation, Effective.Language.class_equation_verifiable, Effective.Language.class_equation_verifiable, Effective.Language.class_equation_verifiable, Effective.NoBestRepair.no_least_above, Effective.NoBestRepair.no_greatest_below
Denumerable: 15 — Effective.NonCertifiable.stuckClaim_not_certifiable, Effective.NonCertifiable.no_sound_complete_prover, Effective.Profiles.cube_realized, Effective.Profiles.once_rule_best_computable, Effective.Profiles.conditions_realized_iff, Effective.Profiles.profile_minimal_sufficient, Effective.Profiles.verdict_iff_live, Effective.Profiles.verdicts_complete, Effective.Profiles.completeness, Effective.Profiles.each_parameter_moves, Effective.Profiles.hidden_patterns, Effective.Necessity.drop_checkability, Effective.Pins.stuck_pinned, Effective.Pins.joint_not_certifiable, Effective.NoBestRepair.iInter_member_not_certifiable
Inhabited: 6 — Log.Window.list_not_foldBounded, Log.BoundaryIff.boundary_iff, Log.BoundaryIff.foldQuery_scheme, Log.BoundaryIff.answersCompose_iff_syntactic, Log.BoundaryIff.free_scheme, Log.OffImage.windowScheme_not_imageSound
Preorder: 1 — Effective.verifiable_iff_isOpen
TopologicalSpace: 1 — Effective.verifiable_iff_isOpen
Topology.IsUpperSet: 1 — Effective.verifiable_iff_isOpen
-/
#guard_msgs in
#hypothesis_scan

/-! ## Flagship tags: layer, role, component

Every pinned flagship classified (`Checks.Tags`): the layer and role are
declared below, the component derived from the module path. `#tag_scan`
checks that every flagship has exactly one tag and that role `law` agrees
exactly with `Checks.Laws`'s own registration, then prints the layer x
role x component counts, pinned here so that a flagship added or moved
changes the tally the build checks. -/

flagship_tags Factoring.Certifiable.determined foundation law
flagship_tags Factoring.Verifiable.collapse foundation «example»
flagship_tags Factoring.Verifiable.determined foundation law
flagship_tags Factoring.Verifiable.monotone foundation law
flagship_tags Factoring.Verifiable.certifiable foundation law
flagship_tags Factoring.writeOnce_iff foundation law
flagship_tags Factoring.sound_iff_le_all foundation «example»
flagship_tags Factoring.complete_iff_ex_le foundation «example»
flagship_tags Factoring.undominated_iff foundation «example»
flagship_tags Factoring.sound_undominated_iff foundation «example»
flagship_tags Factoring.complete_undominated_iff foundation «example»
flagship_tags Factoring.unrefuted_not_kept foundation «example»
flagship_tags Factoring.writeOnce_sorts_admission foundation law
flagship_tags Factoring.enduringVerifier_sound foundation law
flagship_tags Factoring.enduringVerifier_accepts_iff foundation «example»
flagship_tags Factoring.enduringVerifier_accepts_iff_monotone foundation «example»
flagship_tags Factoring.enduringVerifier_sound_or_ungrown foundation limit
flagship_tags Factoring.characterization foundation law
flagship_tags Factoring.snapshot foundation law
flagship_tags Factoring.verifiable_of_pullback foundation law
flagship_tags Factoring.verifiable_iff_pullback foundation law
flagship_tags Factoring.pullback_id_iff foundation «example»
flagship_tags Factoring.pullback_of_binding foundation limit
flagship_tags Factoring.oracle_cohesive_iff foundation limit
flagship_tags Factoring.cohesive_of_uniform_oracle foundation limit
flagship_tags Factoring.snapshot_kernel_necessity foundation limit
flagship_tags Factoring.snapshot_eq_iff_kernel_eq foundation «example»
flagship_tags Factoring.binding_of_uniform_snapshot foundation limit
flagship_tags Factoring.cohesive_discrete_iff_binding foundation law
flagship_tags Factoring.cohesive_of_binding foundation «example»
flagship_tags Factoring.Cohesive.mono foundation «example»
flagship_tags Factoring.Commitment.cohesive foundation «example»
flagship_tags Factoring.noncohesive_pair_of_failure foundation limit
flagship_tags Factoring.oracle_certifiable_iff foundation law
flagship_tags Factoring.oracle_closed foundation «example»
flagship_tags Factoring.unique_fibred foundation «example»
flagship_tags Factoring.factoring_forced foundation «example»
flagship_tags Factoring.commitment_iff_ker_nbhd foundation «example»
flagship_tags Factoring.binding_iff_nbhd_separates foundation «example»
flagship_tags Factoring.binding_iff_antisymm foundation «example»
flagship_tags Factoring.binding_forced_of_uniform_soundness foundation law
flagship_tags Factoring.certifiedGrowth foundation «example»
flagship_tags Factoring.certifiedCommitment foundation «example»
flagship_tags Factoring.grow_le_certifiedGrowth foundation limit
flagship_tags Factoring.monotone_of_certifiedGrowth foundation limit
flagship_tags Factoring.enduring_sound_or_distinguishable_collision
  foundation limit
flagship_tags Factoring.deployed_instance foundation «example»
flagship_tags Factoring.presence_endures_iff_erases_nothing foundation law
flagship_tags Factoring.enduring_le_iff_star_le foundation «example»
flagship_tags Factoring.enduring_eq_iff_star_eq foundation «example»
flagship_tags Factoring.inclGrowth_star_iff foundation «example»
flagship_tags Factoring.incl_upset_iff_presence foundation «example»
flagship_tags Factoring.prefix_commitment_binds foundation law
flagship_tags Factoring.prefix_cohesive_iff_binding foundation «example»
flagship_tags Log.idCommitment foundation «example»
flagship_tags Factoring.no_uniform_soundness_over_bool foundation law
flagship_tags Factoring.record_more_keeps foundation «example»
flagship_tags Factoring.record_more_keeps_certifiable foundation «example»
flagship_tags Factoring.record_more_gains foundation «example»
flagship_tags Factoring.certifiableUnder_iff_given foundation «example»
flagship_tags Factoring.certifiable_iff_det_given_at foundation «example»
flagship_tags Factoring.characterization_given foundation «example»
flagship_tags Factoring.characterization_cohesive foundation law
flagship_tags Factoring.verifiable_iff_certifiable_monotone foundation law
flagship_tags Factoring.verifiable_positive_closure foundation «example»
flagship_tags Factoring.Profile.Holds.and foundation «example»
flagship_tags Factoring.Profile.Holds.or foundation «example»
flagship_tags Factoring.Profile.Holds.not foundation «example»
flagship_tags Factoring.exact_not_rule foundation law
flagship_tags Factoring.and_det_summary_injective foundation law
flagship_tags Factoring.and_mono_summary_injective foundation law
flagship_tags Factoring.or_det_summary_injective foundation law
flagship_tags Factoring.no_exact_rule foundation law
flagship_tags Factoring.record_all_least_owed foundation law
flagship_tags Factoring.owesUnder_const_iff foundation «example»
flagship_tags Factoring.Cohesive.withCtx foundation «example»
flagship_tags Factoring.cohesive_withCtx_iff foundation «example»
flagship_tags Factoring.Stratum.Closed.dec_eq_prod foundation «example»
flagship_tags Factoring.non_crossing_hidden_S_eq foundation law
flagship_tags Factoring.non_crossing_hidden_oracle_G foundation law
flagship_tags Factoring.non_crossing_hidden_oracle_eq foundation law
flagship_tags Factoring.non_crossing_recorded_S_G foundation «example»
flagship_tags Factoring.non_crossing_recorded_S_eq foundation law
flagship_tags Factoring.non_crossing_recorded_oracle_G foundation «example»
flagship_tags Factoring.non_crossing_recorded_oracle_eq foundation law
flagship_tags Factoring.non_crossing foundation «example»
flagship_tags Factoring.verdictC_iff foundation «example»
flagship_tags Factoring.verdictAt_iff_live foundation «example»
flagship_tags Factoring.verdictAt_commitment_invariant foundation «example»
flagship_tags Factoring.premises_iff foundation «example»
flagship_tags Factoring.grant_needed foundation «example»
flagship_tags Factoring.verdictAt_iff_nothing_owed foundation «example»
flagship_tags Factoring.owes_iff_only_fails foundation «example»
flagship_tags Factoring.verdictAt_iff_each_only foundation «example»
flagship_tags Factoring.Local.represents foundation «example»
flagship_tags Factoring.Local.represents_unique foundation «example»
flagship_tags Factoring.Local.of_represents foundation «example»
flagship_tags Factoring.verdictAt_local foundation «example»
flagship_tags Factoring.LocalOn.represents foundation «example»
flagship_tags Factoring.LocalOn.represents_unique foundation «example»
flagship_tags Factoring.verdictAt_localOn foundation «example»
flagship_tags Factoring.localVector_iff foundation «example»
flagship_tags Factoring.three_cover foundation «example»
flagship_tags Factoring.no_two_cover foundation «example»
flagship_tags Factoring.three_cover_unique foundation «example»
flagship_tags Factoring.owes_iff_setting foundation «example»
flagship_tags Factoring.verdicts_iff_profile foundation «example»
flagship_tags Factoring.verdict_laws_iff_image foundation «example»
flagship_tags Factoring.verdictAt_forced foundation «example»
flagship_tags Factoring.verdictVector_eq_live foundation «example»
flagship_tags Factoring.determination_face foundation «example»
flagship_tags Factoring.growth_face foundation «example»
flagship_tags Factoring.stratum_face foundation «example»
flagship_tags Factoring.design_S_G foundation «example»
flagship_tags Factoring.design_S_Eq foundation «example»
flagship_tags Factoring.design_oracle_G foundation «example»
flagship_tags Factoring.design_oracle_Eq foundation «example»
flagship_tags Factoring.owes_witness_iff foundation «example»
flagship_tags Factoring.repair_determination foundation «example»
flagship_tags Factoring.repair_monotone foundation «example»
flagship_tags Factoring.repair_certifiable foundation «example»
flagship_tags Factoring.asOf_joint_monotone foundation «example»
flagship_tags Factoring.asOfStar_verifiable foundation law
flagship_tags Factoring.once_least foundation «example»
flagship_tags Factoring.once_certifiableGiven foundation «example»
flagship_tags Factoring.once_graph_necessary foundation limit
flagship_tags Factoring.conditions_stable_formers foundation «example»
flagship_tags Factoring.prefix_strict_wf foundation «example»
flagship_tags Factoring.or_needed calculus «example»
flagship_tags Factoring.anchors_interval foundation «example»
flagship_tags Factoring.log_anchors_interval foundation «example»
flagship_tags Factoring.cert_mono_eq_once foundation «example»
flagship_tags Factoring.Term.sound calculus «example»
flagship_tags Factoring.all_full calculus «example»
flagship_tags Factoring.refuted_verifiable foundation law
flagship_tags Factoring.conservation_determined_iff foundation law
flagship_tags Factoring.conservation_monotone_iff foundation law
flagship_tags Factoring.conservation_certifiable_iff foundation law
flagship_tags Factoring.forced_of_readsLift foundation law
flagship_tags Factoring.LiftChain.verifierOf_spec foundation «example»
flagship_tags Factoring.LiftChain.andScheme_enduringSound foundation «example»
flagship_tags Factoring.enduringScheme_imageSound_iff foundation law
flagship_tags Factoring.oneView_agreement_undetermined foundation domain
flagship_tags Factoring.divergence_monotone foundation domain
flagship_tags Factoring.divergence_monotone_needs_downLinear foundation limit
flagship_tags Factoring.neutral_cannot_cure foundation «example»
flagship_tags Factoring.no_enduring_scheme_for_view_consistency foundation law
flagship_tags Factoring.oneView_agreement_no_scheme foundation law
flagship_tags Factoring.divergence_enduring foundation law
flagship_tags Factoring.splitClaim_snapshot foundation law
flagship_tags Log.characterization_oracle foundation law
flagship_tags Log.snapshot_oracle foundation law
flagship_tags Log.endurance_construction foundation law
flagship_tags Log.endurance_iff_monotone foundation law
flagship_tags Log.Indexed.isLocalHom_iff_fold calculus «example»
flagship_tags Log.Indexed.leak_not_fold calculus limit
flagship_tags Log.Boundary.representation calculus law
flagship_tags Log.Boundary.id_unitNonOverRevealing calculus «example»
flagship_tags Log.Boundary.representation_flat calculus «example»
flagship_tags Log.CompactRange.compactMonoid eusynoptic «example»
flagship_tags Log.CompactRange.peak_count_not_flat eusynoptic limit
flagship_tags Log.CompactRange.ValidCompact.prefix_length_le eusynoptic «example»
flagship_tags Log.Window.windowScheme_certCost eusynoptic «example»
flagship_tags Log.Window.list_not_foldBounded eusynoptic limit
flagship_tags Log.Window.count_certCost eusynoptic «example»
flagship_tags Log.Window.refutationAbsence_iff_count eusynoptic «example»
flagship_tags Log.Window.absence_count_certCost eusynoptic «example»
flagship_tags Log.Window.accepted_verifies eusynoptic «example»
flagship_tags Log.Window.honestOpener_sound eusynoptic «example»
flagship_tags Log.Window.honestOpener_complete eusynoptic «example»
flagship_tags Log.Window.Instance.cover_thirteen eusynoptic «example»
flagship_tags Log.Window.Instance.summaries_eq eusynoptic «example»
flagship_tags Log.Window.Instance.combined_eq_direct eusynoptic «example»
flagship_tags Log.Window.Instance.not_expired eusynoptic «example»
flagship_tags Log.Window.Instance.summary_bits eusynoptic «example»
flagship_tags Log.Window.Instance.cost_within_bound eusynoptic «example»
flagship_tags Log.Consistency.compact_nonOverRevealing eusynoptic domain
flagship_tags Log.Consistency.compactWindow_representation eusynoptic domain
flagship_tags Log.BoundaryIff.boundary_iff calculus law
flagship_tags Log.BoundaryIff.foldQuery_answersCompose calculus «example»
flagship_tags Log.BoundaryIff.foldQuery_scheme calculus «example»
flagship_tags Log.BoundaryIff.answersCompose_iff_syntactic calculus «example»
flagship_tags Log.BoundaryIff.carrier_is_answers calculus «example»
flagship_tags Log.BoundaryIff.free_scheme calculus «example»
flagship_tags Log.Consistency.compactPrefixClaim eusynoptic domain
flagship_tags Log.Consistency.compactPrefixScheme_certLen eusynoptic domain
flagship_tags Log.Consistency.compact_foldBounded eusynoptic domain
flagship_tags Log.Consistency.compactPrefixScheme_certCost eusynoptic domain
flagship_tags Log.Consistency.extends_of_accepted eusynoptic domain
flagship_tags Log.Consistency.compactRoot eusynoptic domain
flagship_tags Log.Consistency.entriesComb_rootBinding eusynoptic domain
flagship_tags Log.Consistency.entriesComb_peakBinding eusynoptic «example»
flagship_tags Log.Calculus.FAtom.given_sound calculus «example»
flagship_tags Log.Calculus.FAtom.mono_sound calculus «example»
flagship_tags Log.Calculus.blind_kind calculus «example»
flagship_tags Log.Calculus.blind_den calculus «example»
flagship_tags Log.Calculus.exact_presentation calculus «example»
flagship_tags Log.Calculus.full_endures calculus «example»
flagship_tags Log.Calculus.no_exact_profile_rule calculus law
flagship_tags Log.Width.width_iff eusynoptic «example»
flagship_tags Log.Width.honestPointOpener_sound eusynoptic «example»
flagship_tags Log.Width.honestPointOpener_complete eusynoptic «example»
flagship_tags Log.Width.pointScheme_enduringSound eusynoptic «example»
flagship_tags Log.Width.pointScheme_cost eusynoptic «example»
flagship_tags Log.Width.twoPointEq_width eusynoptic «example»
flagship_tags Log.OffImage.windowScheme_not_imageSound eusynoptic limit
flagship_tags Evidence.vouched_iff classes «example»
flagship_tags Evidence.readable_iff classes «example»
flagship_tags Evidence.baseLandmarks_eq_iff classes «example»
flagship_tags Evidence.base_coarsest classes «example»
flagship_tags Evidence.landmarks_injective classes «example»
flagship_tags Evidence.grades_coarsest classes «example»
flagship_tags Evidence.corroboration_not_graded classes limit
flagship_tags Evidence.closedClaim_monotone ceiling «example»
flagship_tags Evidence.closed_fixed_verifiable ceiling «example»
flagship_tags Evidence.standsOnSeeds_enduring ceiling «example»
flagship_tags Evidence.vouch_refutation_verifiable ceiling «example»
flagship_tags Evidence.reliedOnClaim_not_monotone ceiling limit
flagship_tags Evidence.distance_eq_card_established threshold «example»
flagship_tags Evidence.seed_mem_openSurface ceiling law
flagship_tags Evidence.standsOnSeeds_subset_provenanceThreshold threshold «example»
flagship_tags Evidence.standsOnSeeds_iff_closed_or_seed ceiling «example»
flagship_tags Evidence.provenanceThreshold_not_hereditary threshold limit
flagship_tags Evidence.provenanceThreshold_iff_reliedOn_determined threshold «example»
flagship_tags Evidence.reliedOnClaim_monotone_of_provenanceThreshold threshold «example»
flagship_tags Evidence.distance_diamond_shared threshold «example»
flagship_tags Evidence.distance_anti_evidence_of_provenanceThreshold threshold «example»
flagship_tags Evidence.openSurface_partition classes «example»
flagship_tags Evidence.classify_rank_monotone ceiling «example»
flagship_tags Evidence.standsOnSeeds_necessary ceiling limit
flagship_tags Evidence.attainable_iff ceiling law
flagship_tags Evidence.provenanceThreshold_attainable_iff threshold «example»
flagship_tags Evidence.attainable_conditions_independent ceiling «example»
flagship_tags Evidence.seeds_least ceiling law
flagship_tags Evidence.owedCount_anti ceiling «example»
flagship_tags Evidence.owedCount_eq_zero_iff ceiling «example»
flagship_tags Evidence.closed_iff_owes_nothing ceiling «example»
flagship_tags Evidence.linRealization ceiling «example»
flagship_tags Evidence.no_seed_discharged ceiling law
flagship_tags Evidence.discharges_nonvacuous ceiling «example»
flagship_tags Evidence.openSurface_of_linRecord ceiling «example»
flagship_tags Evidence.SelfInstance.grades_machineOnly classes domain
flagship_tags Evidence.SelfInstance.grades_readerAdmitting classes domain
flagship_tags Evidence.Endures.closed_endures ceiling «example»
flagship_tags Evidence.Endures.standsOnSeeds_all_full ceiling «example»
flagship_tags Evidence.roots_iff_parts ceiling «example»
flagship_tags Evidence.Endures.standsOnSeeds_parts_full ceiling «example»
flagship_tags Evidence.standsOnSeeds_verifiable ceiling «example»
flagship_tags Evidence.Endures.endures_not_closed ceiling limit
flagship_tags Evidence.not_bounded_and_defeasible classes «example»
flagship_tags Evidence.neither_iff classes «example»
flagship_tags Evidence.bounded_or_defeasible_of_provenanceThreshold threshold «example»
flagship_tags Evidence.bounded_never_struck classes limit
flagship_tags Evidence.admission_kept classes «example»
flagship_tags Evidence.bounded_admission_kept classes «example»
flagship_tags Evidence.strikes_or_contradicts classes «example»
flagship_tags Evidence.strikeable_iff_of_provenanceThreshold threshold «example»
flagship_tags Evidence.identified_no_naming_fault classes «example»
flagship_tags Evidence.inflated_anti classes «example»
flagship_tags Evidence.sealedB_iff classes «example»
flagship_tags Evidence.core_greatest classes «example»
flagship_tags Evidence.sealedPart_never_refuted classes limit
flagship_tags Evidence.core_faultFree classes «example»
flagship_tags Evidence.accommodated_mono classes «example»
flagship_tags Evidence.collision_not_union_closed classes limit
flagship_tags Evidence.Trace.parts_eq threshold «example»
flagship_tags Evidence.Trace.closeStep_eq threshold «example»
flagship_tags Effective.computable_dec_eq foundation «example»
flagship_tags Effective.characterization foundation law
flagship_tags Effective.computable_closed foundation «example»
flagship_tags Effective.verifiable_iff_isOpen foundation «example»
flagship_tags Effective.NonCertifiable.stuckClaim_not_certifiable foundation limit
flagship_tags Effective.NonCertifiable.provable_certifiable foundation «example»
flagship_tags Effective.NonCertifiable.no_sound_complete_prover foundation limit
flagship_tags Effective.Lifting.lift_snapshot_scheme_iff foundation «example»
flagship_tags Effective.Conservation.erasurePullback_certifiable_iff foundation «example»
flagship_tags Effective.Profiles.cube_realized calculus «example»
flagship_tags Effective.Profiles.once_rule_best_computable calculus «example»
flagship_tags Effective.Profiles.conditions_realized_iff calculus «example»
flagship_tags Effective.Profiles.profile_minimal_sufficient calculus «example»
flagship_tags Effective.Profiles.verdict_iff_live calculus «example»
flagship_tags Effective.Profiles.verdicts_complete calculus «example»
flagship_tags Effective.Profiles.completeness calculus «example»
flagship_tags Effective.Profiles.each_parameter_moves calculus «example»
flagship_tags Effective.Profiles.hidden_patterns calculus «example»
flagship_tags Effective.Profiles.and_optimal calculus «example»
flagship_tags Effective.Profiles.or_optimal calculus «example»
flagship_tags Effective.Profiles.not_optimal calculus «example»
flagship_tags Effective.Profiles.sound_rules_below calculus law
flagship_tags Effective.Profiles.no_exact_profile_rule calculus «example»
flagship_tags Effective.Necessity.drop_permanence foundation «example»
flagship_tags Effective.Necessity.drop_checkability foundation «example»
flagship_tags Effective.Necessity.context_factor_live foundation «example»
flagship_tags Effective.Necessity.drop_context_unsound foundation limit
flagship_tags Effective.NormalForm.log_cert_mono_eq_once calculus «example»
flagship_tags Effective.NormalForm.incl_cert_mono_eq_once calculus «example»
flagship_tags Effective.Language.Fold.primrec calculus «example»
flagship_tags Effective.Language.Fold.test_primrec calculus «example»
flagship_tags Effective.Language.codeLang_complete calculus «example»
flagship_tags Effective.Language.exact_presentation_computable calculus «example»
flagship_tags Effective.Release.lemmaL_verifies ceiling «example»
flagship_tags Effective.Release.release_never_stands ceiling «example»
flagship_tags Effective.Release.inhabited ceiling «example»
flagship_tags Effective.Language.class_equation calculus «example»
flagship_tags Effective.Language.class_equation_verifiable calculus «example»
flagship_tags Effective.Language.owesNothing_forced calculus «example»
flagship_tags Effective.Pins.stuck_pinned foundation «example»
flagship_tags Effective.Pins.joint_not_certifiable foundation limit
flagship_tags Effective.NoBestRepair.no_least_above foundation limit
flagship_tags Effective.NoBestRepair.no_greatest_below foundation limit
flagship_tags Effective.NoBestRepair.iInter_member_not_certifiable foundation limit

/--
info: calculus example Core.Owed.Calculus: 3
calculus example Effective.Language: 7
calculus example Effective.NormalForm: 2
calculus example Effective.Profiles: 13
calculus example Log.Boundary: 2
calculus example Log.BoundaryIff: 5
calculus example Log.Calculus: 6
calculus example Log.Indexed: 1
calculus law Effective.Profiles: 1
calculus law Log.Boundary: 1
calculus law Log.BoundaryIff: 1
calculus law Log.Calculus: 1
calculus limit Log.Indexed: 1
ceiling example Effective.Release: 3
ceiling example Evidence.Accounting: 1
ceiling example Evidence.Claim: 3
ceiling example Evidence.Closure: 2
ceiling example Evidence.Endures: 3
ceiling example Evidence.Grounding: 6
ceiling example Evidence.Realization: 3
ceiling law Evidence.Accounting: 1
ceiling law Evidence.Grounding: 2
ceiling law Evidence.Realization: 1
ceiling limit Evidence.Claim: 1
ceiling limit Evidence.Endures: 1
ceiling limit Evidence.Grounding: 1
classes domain Evidence.SelfInstance: 2
classes example Evidence.Classify: 6
classes example Evidence.Faults: 6
classes example Evidence.Partition: 1
classes example Evidence.Premises: 5
classes limit Evidence.Classify: 1
classes limit Evidence.Faults: 1
classes limit Evidence.Premises: 2
eusynoptic domain Log.Consistency: 9
eusynoptic example Log.CompactRange: 2
eusynoptic example Log.Consistency: 1
eusynoptic example Log.Width: 6
eusynoptic example Log.WindowInstance: 6
eusynoptic example Log.WindowScheme: 7
eusynoptic limit Log.CompactRange: 1
eusynoptic limit Log.OffImage: 1
eusynoptic limit Log.WindowScheme: 1
foundation domain Core.Carrying.Equivocation: 2
foundation example Core.Carrying.AtTheLog: 1
foundation example Core.Carrying.Image: 2
foundation example Core.Operations.Connectives: 4
foundation example Core.Operations.Design: 6
foundation example Core.Owed.AtTheLog: 2
foundation example Core.Owed.DesignReduction: 5
foundation example Core.Owed.NonCrossing: 33
foundation example Core.Owed.Owes: 1
foundation example Core.Owed.Repairs: 15
foundation example Core.Parameters.AtTheLog: 1
foundation example Core.Parameters.Commitment: 6
foundation example Core.Parameters.Erasure: 4
foundation example Core.Verification.Characterization: 10
foundation example Core.Verification.Model: 1
foundation example Effective.Adequacy: 1
foundation example Effective.Computable: 2
foundation example Effective.Conservation: 1
foundation example Effective.Lifting: 1
foundation example Effective.Necessity: 3
foundation example Effective.NonCertifiable: 1
foundation example Effective.Pins: 1
foundation example Log.ListModel: 1
foundation law Core.Carrying.AtTheLog: 4
foundation law Core.Carrying.Conservation: 3
foundation law Core.Carrying.Image: 2
foundation law Core.Operations.AtTheLog: 1
foundation law Core.Operations.Connectives: 4
foundation law Core.Operations.Design: 1
foundation law Core.Owed.NonCrossing: 5
foundation law Core.Owed.Owes: 1
foundation law Core.Owed.Repairs: 3
foundation law Core.Parameters.AtTheLog: 2
foundation law Core.Parameters.Commitment: 1
foundation law Core.Parameters.Erasure: 1
foundation law Core.Verification.Characterization: 13
foundation law Effective.Computable: 1
foundation law Log.ListModel: 4
foundation limit Core.Carrying.Equivocation: 1
foundation limit Core.Owed.Repairs: 1
foundation limit Core.Parameters.Commitment: 3
foundation limit Core.Verification.Characterization: 7
foundation limit Effective.Necessity: 1
foundation limit Effective.NoBestRepair: 3
foundation limit Effective.NonCertifiable: 2
foundation limit Effective.Pins: 1
threshold example Evidence.Accounting: 6
threshold example Evidence.Grounding: 1
threshold example Evidence.Premises: 2
threshold example Evidence.Trace: 2
threshold limit Evidence.Grounding: 1
-/
#guard_msgs in
#tag_scan

/-! ## The structural gates

Each gate's module states its rule. Each fails the build on a violation,
and the message pinned above it is what it prints when it passes. -/

/--
info: every imported module's root is a project or dependency root, Core, Log and Evidence import no dependency beyond Lean's own, and the lakefile's libraries and default targets are the project roots
-/
#guard_msgs in
#roots_guard

/--
info: the list model appears only at the log
-/
#guard_msgs in
#lists_only

/--
info: D1 and D2 hold
-/
#guard_msgs in
#directions

/--
info: the core path, the import closure of Core.Owed.NonCrossing, is [Core.Verification.Model,
 Core.Verification.Characterization,
 Core.Operations.Design,
 Core.Owed.Owes,
 Core.Owed.NonCrossing]
-/
#guard_msgs in
#core_path_guard
