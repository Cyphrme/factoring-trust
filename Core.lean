import Core.Foundation.Model
import Core.Foundation.Characterization
import Core.Foundation.AtTheLog
import Core.Given.Signature
import Core.Given.Cohesion
import Core.Given.Deployed
import Core.Given.Erasure
import Core.Given.AtTheLog
import Core.Maps.Reindex
import Core.Maps.Design
import Core.Maps.Formers
import Core.Maps.AtTheLog
import Core.Foundation.Representation
import Core.Maps.DesignReduction
import Core.Maps.Exits
import Core.Maps.Calculus
import Core.Maps.Image

/-!
# Core — the model and its general results, Mathlib-free

`Core` states the problem once, over any record type, context type, growth
relation and stratum, and proves what holds there. It is the first three
ranks of the development, one object, trust owed, studied at each. Rank is
what varies, the claim being held last, and each rank holds fixed what the
next varies:

* **The foundation** (`Core.Foundation`), the predicate: when a claim
  verifies, and what a failure to verify is. The characterization, the
  collapse and its legs, and the representation, its faces, faithfulness and
  forcedness.
* **The frame** (`Core.Given`), the commitment map and the growth: what they
  must be for that answer to be exact. The first grant,
  cohesion, with Incompressibility; growth that erases nothing, with Erasure;
  the deployed commitment as the grant's form.
* **The maps** (`Core.Maps`), the transport of the three bits: how the
  conditions move when a claim is built, designed, recoded or carried. The
  formers and the calculus, the exits, the design, reindexing and carrying.

The structures, the models in which the three ranks are read, are the
libraries `Log`, `Evidence` and `Effective`. The build checks the order:
`#rank_guard` (`Checks.Tags`) refuses a declaration that uses one of a higher
rank, and `Checks.Laws` checks the same on the fourteen laws and that each
corollary is a one-line reading of what it names.

Each rank ends, where it has one, with its running example, the log, in a
module of its own named `AtTheLog`; nothing else in `Core` mentions the log's
growth. The development declares no axiom: the record and context types are
parameters, and a declaration that needs a witness context takes
`[Nonempty Context]`, one that needs two distinct contexts an explicit
separating pair `hnt : ∃ ξ ξ' : Context, ξ ≠ ξ'`.

## Module map, by rank

The foundation, when a claim is enduring and what it owes when it is not:
* `Core.Foundation.Model` — the model: records with a reflexive growth
  relation, a commitment function, a stratum, a claim, and the deployed
  commitment (`Commitment`); the three conditions
  (`Determined`, `Certifiable`, `Monotone`) and certifiability given the
  context; the closure of growth (`Growth.star`), along which a monotone
  claim stays true (`mono_closure`); the scheme (`Scheme`), its soundness
  along a relation, and `Verifiable`; the index of the three conditions
  (`Factor`) and the cube of profiles (`Profile`); verifier predicates
  closed under `∨` (`Stratum.DecOr`), kept apart from `Stratum.Closed`
  since `Stratum` encodes pairs, not sums.
* `Core.Foundation.Characterization` — determination from the record
  (`Certifiable.determined`), `Verifiable.collapse` and its three readings,
  the legs, the collapse itself, the paper's Theorem 5
  (`verifiable_iff_pullback`),
  Write-once as its reading at the identity (`writeOnce_iff`), cohesion
  (`Cohesive`), the characterization (`verifiable_iff_certifiable_monotone`,
  `characterization_cohesive`) and its snapshot leg (`snapshot`), the anchor
  construction (`enduringVerifier`), certifiability at the oracle
  (`oracle_certifiable_iff`), and the uniqueness of the factoring
  (`unique_fibred`).
* `Core.Foundation.Representation` — the trust a claim owes, one party per
  condition (`Owes`), and the representation theorem: the eight settings,
  each line with only its own premises (`non_crossing`), read as one law, a
  claim verifies at a setting exactly when it meets every condition live
  there (`verdictAt_iff_live`), admissibility being the grant and the
  verifier running (`premises_iff`), with the commitment function no fourth
  parameter (`verdictAt_commitment_invariant`); the duality
  (`verdictAt_iff_nothing_owed`, `owes_iff_only_fails`,
  `verdictAt_iff_each_only`) and its locality (`Local`, `verdictAt_local`);
  the local vectors, one claim's eight verdicts (`LocalVector`,
  `localVector_iff`, `verdictVector_eq_live`); faithfulness, the verdicts
  and the profile determining each other (`verdicts_iff_profile`);
  forcedness (`verdictAt_forced`); Boolean rank three (`three_cover`,
  `no_two_cover`, `three_cover_unique`); and the three faces, one per
  condition (`determination_face`, `stratum_face`, `growth_face`).
* `Core.Foundation.AtTheLog` — the log, and the running examples under the
  names the development cites (`present`, `contextClaim`, `absenceClaim`,
  `isTip`, `happened`).

The frame, what the commitment map and the growth must be:
* `Core.Given.Signature` — the component table: each component of the
  model forced, absorbed, a parameter, a clause of the question, the first
  grant, or a clause of the verifier's running, with admissibility named
  there once.
* `Core.Given.Cohesion` — the commitment function read off the verdicts at
  the oracle: cohesion necessary and sufficient (`oracle_cohesive_iff`),
  binding along equality (`cohesive_discrete_iff_binding`), Incompressibility
  (`binding_of_uniform_snapshot`) as the kernel invariant's necessity half
  (`snapshot_kernel_necessity`), and the pair a failure exhibits
  (`noncohesive_pair_of_failure`).
* `Core.Given.Deployed` — the deployed commitment: its kernel (`ker_nbhd`,
  `Commitment.ker'`), binding where growth separates records by their
  neighbourhoods (`binding_iff_nbhd_separates`; for a preorder, where it is
  antisymmetric), what erasing growth costs (`snapshot_needs_binding`), the
  certified relation (`certifiedGrowth`), collision extraction, the deployed
  instance (`deployed_instance`) and the characterization over a commitment
  (`characterization`).
* `Core.Given.Erasure` — growth that erases nothing (`ErasesNothing`),
  characterized by Erasure (`presence_endures_iff_erases_nothing`), a
  corollary of the closure of growth as an order (`enduring_le_iff_star_le`),
  with inclusion and overwriting as its two sides.
* `Core.Given.AtTheLog` — binding at the log (`prefix_commitment_binds`),
  where the grant is binding (`prefix_cohesive_iff_binding`), and
  Incompressibility closed at the smallest digest space.

The maps, the transport of the three bits:
* `Core.Maps.Reindex` — reindexing along maps of records (`reindex`) and
  existential image along relations (`image`); the conditions' stability
  under reindexing (`Monotone.pull`, `Determined.pull`, `Certifiable.pull`),
  reflection along a retraction (`reflect`), and Conservation
  (`conservation_determined_iff`, `conservation_monotone_iff`,
  `conservation_certifiable_iff`).
* `Core.Maps.Formers` — `∧`, `∨`, `¬` on claims; soundness over the cube of
  profiles (`Profile.Holds.and`, `Profile.Holds.or`, `Profile.Holds.not`);
  atoms separate, so no rule from the parts' conditions is exact
  (`and_det_summary_injective`, `exact_not_rule`, Composition);
  `CertifiableOr` from verifier predicates closed under `∨`
  (`certifiableOr_of_decOr`).
* `Core.Maps.Exits` — two exits or trust owed (`repair_determination`,
  `repair_monotone`, `repair_certifiable`); the best exits; once, written
  ◆ (`once`), the reflector onto the monotone claims, left adjoint to
  their inclusion (`once_least`); the conditions' stability under the four
  formers (`conditions_stable_formers`); the generating sets of a monotone
  claim, over well-founded strict growth an interval (`anchors_interval`);
  the as-of restriction and uniform pins (`asOfStar_least`,
  `asOf_joint_monotone`); the normal form (`cert_mono_eq_once`); Write-once
  at the two modes of admission (`writeOnce_sorts_admission`); and
  Refutation (`asOfStar_verifiable`, `refuted_verifiable`).
* `Core.Maps.Calculus` — terms over a host's atoms, their types calculated
  from each atom's form, never declared (`Host`, `Term`), sound with no
  premise on the term (`Term.sound`); the ◆ rule is the best sound rule
  wherever the monotone face is full (`once_rule_best`); a citation owes
  exactly what its parts owe (`all_full`).
* `Core.Maps.Design` — what the record carries: determination and
  certifiability under a design, recording more (`record_more_keeps`,
  `record_more_gains`), trust owed under a design (`OwesUnder`), and the
  least design over a domain's recordable facts (`record_all_least_owed`).
* `Core.Maps.DesignReduction` — every design reduces to the bare record
  (`design_oracle_Eq`, `owes_witness_iff`).
* `Core.Maps.Image` — the lift as an existential image, read by a verifier
  exactly when it is complete and image-sound (`forced_of_readsLift`),
  monotone over growth that erases nothing, with its schemes and chains
  (`LiftChain.verifierOf_spec`, `LiftChain.andScheme_enduringSound`,
  `enduringScheme_imageSound_iff`).
* `Core.Maps.AtTheLog` — the constant and empty claims, contamination on
  overlap, Composition's limit (`no_exact_rule`), prefix growth's strict
  closure well founded (`prefix_strict_wf`), so the generating sets read
  `[min φ, φ]` at the log (`log_anchors_interval`), and the coproduct
  alphabet with its erasure, the negated lift, and Conservation at the log.

The structures are read in `Log` (the log), `Evidence` (the evidence record)
and `Effective` (the computable stratum). Two views of one history,
Equivocation, are `Log.Equivocation`.
-/
