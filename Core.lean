import Core.Verification.Model
import Core.Verification.Characterization
import Core.Verification.AtTheLog
import Core.Parameters.Signature
import Core.Parameters.Commitment
import Core.Parameters.Erasure
import Core.Parameters.AtTheLog
import Core.Operations.Reindex
import Core.Operations.Design
import Core.Operations.Connectives
import Core.Operations.AtTheLog
import Core.Owed.Owes
import Core.Owed.NonCrossing
import Core.Owed.DesignReduction
import Core.Owed.Repairs
import Core.Owed.AtTheLog
import Core.Owed.Calculus
import Core.Carrying.Conservation
import Core.Carrying.Image
import Core.Carrying.Equivocation
import Core.Carrying.AtTheLog

/-!
# Core — the model and its general results, Mathlib-free

`Core` states the problem once, over any record type, context type, growth
relation and stratum, and proves what holds there. Parts 1, 2, 3 and 5 close
with their running example, the log, in a module of their own named
`AtTheLog`; nothing else in `Core` mentions the log's growth. The development declares no axiom:
the record and context types are parameters, and a declaration that needs a
witness context takes `[Nonempty Context]`, one that needs two distinct
contexts an explicit separating pair `hnt : ∃ ξ ξ' : Context, ξ ≠ ξ'`.

## Module map, in reading order

Part 1, when a claim is enduring:
* `Core.Verification.Model` — the model: records with a reflexive growth
  relation, a commitment function, a stratum, a claim, and the deployed
  commitment (`Commitment`); the three conditions
  (`Determined`, `Certifiable`, `Monotone`) and certifiability given the
  context; the closure of growth (`Growth.star`), along which a monotone
  claim stays true (`mono_closure`); the scheme (`Scheme`), its soundness
  along a relation, and `Verifiable`; the index of the three conditions
  (`Factor`) and the cube of profiles (`Profile`); verifier predicates
  closed under `∨` (`Stratum.DecOr`), kept apart from `Stratum.Closed`
  since `Stratum` encodes pairs, not sums.
* `Core.Verification.Characterization` — determination from the record
  (`Certifiable.determined`), the collapse (`Verifiable.collapse`) and its
  three readings, Write-once (`writeOnce_iff`), the pullback
  (`verifiable_iff_pullback`), cohesion, the first grant (`Cohesive`,
  `oracle_cohesive_iff`), the snapshot leg (`snapshot`), the anchor
  construction and the characterization over a commitment
  (`enduringVerifier`, `characterization`), certifiability at the oracle
  (`oracle_certifiable_iff`), and the uniqueness of the factoring
  (`unique_fibred`).
* `Core.Verification.AtTheLog` — the log, and the running examples under the
  names the development cites (`present`, `contextClaim`, `absenceClaim`,
  `isTip`, `happened`).

Part 2, why the model is what it is:
* `Core.Parameters.Signature` — the component table: each component of the
  model forced, absorbed, a setting, a clause of the problem, the first
  grant, or a clause of the verifier's running, with admissibility named
  there once.
* `Core.Parameters.Commitment` — the commitment's kernel (`ker_nbhd`,
  `Commitment.ker'`), binding where growth separates records by their
  neighbourhoods (`binding_iff_nbhd_separates`; for a preorder, where it is
  antisymmetric) and from uniform soundness
  (`binding_forced_of_uniform_soundness`), what erasing growth costs
  (`snapshot_needs_binding`), collision extraction, and the deployed
  instance (`deployed_instance`).
* `Core.Parameters.Erasure` — growth that erases nothing (`ErasesNothing`),
  characterized by Erasure (`presence_endures_iff_erases_nothing`), with
  inclusion and overwriting as its two sides.
* `Core.Parameters.AtTheLog` — binding at the log
  (`prefix_commitment_binds`), where the grant is binding
  (`prefix_cohesive_iff_binding`), and incompressibility.

Part 3, what happens to a claim under operations:
* `Core.Operations.Reindex` — reindexing along maps of records (`reindex`)
  and existential image along relations (`image`); the conditions' stability
  under reindexing (`Monotone.pull`, `Determined.pull`) and reflection along a
  retraction (`reflect`); determination as factoring through the record
  (`determined_iff_factors`, `monotone_iff_projUpClosed`).
* `Core.Operations.Design` — what the record carries: determination and
  certifiability under a design, recording more (`record_more_keeps`,
  `record_more_gains`), certifiability as determination with
  certifiability given the context (`certifiableUnder_iff_given`,
  `certifiable_iff_det_given_at`), and the characterization in those
  three conditions (`characterization_cohesive`).
* `Core.Operations.Connectives` — `∧`, `∨`, `¬` on claims; positive closure
  (`verifiable_positive_closure`); soundness over the cube of profiles
  (`Profile.Holds.and`, `Profile.Holds.or`, `Profile.Holds.not`); atoms separate
  (`and_det_summary_injective`); `CertifiableOr` from verifier predicates
  closed under `∨` (`certifiableOr_of_decOr`).
* `Core.Operations.AtTheLog` — the constant and empty claims, and
  contamination on overlap.

Part 4, when verification fails, whom must you trust:
* `Core.Owed.Owes` — the trust a claim owes, one party per condition
  (`Owes`), and the least design over a domain's recordable facts
  (`record_all_least_owed`).
* `Core.Owed.NonCrossing` — the representation theorem: the eight settings,
  each line with only its own premises (`non_crossing`), read as one law, a
  claim verifies at a setting exactly when it meets every condition live
  there (`verdictAt_iff_live`), admissibility being the grant and the
  verifier running (`premises_iff`), with the commitment function no fourth
  parameter (`verdictAt_commitment_invariant`); trust owed read off them
  (`owes_iff_setting`), the duality (`verdictAt_iff_nothing_owed`,
  `owes_iff_only_fails`, `verdictAt_iff_each_only`) and its locality
  (`verdictAt_local`); the local vectors, one claim's eight verdicts
  (`LocalVector`, `localVector_iff`, `verdictVector_eq_live`), and
  faithfulness, the verdicts and the profile determining each other
  (`verdicts_iff_profile`); Boolean rank three (`three_cover`,
  `no_two_cover`, `three_cover_unique`); and the faces of a failure
  (`determination_face`, `stratum_face`, `growth_face`).
* `Core.Owed.DesignReduction` — every design reduces to the bare record
  (`design_S_G`, `design_S_Eq`, `design_oracle_G`, `design_oracle_Eq`,
  `owes_witness_iff`).
* `Core.Owed.Repairs` — two repairs or trust owed (`repair_determination`,
  `repair_monotone`, `repair_certifiable`); the best repairs; once, written
  ◆ (`once`), the reflector onto the monotone claims, left adjoint to
  their inclusion (`once_least`) and sound for determination and, at a
  closed stratum whose closure of growth has a certifiable graph,
  certifiability given the context (`once_certifiableGiven`); the
  generating sets of a monotone claim, over well-founded strict growth an
  interval (`anchors_interval`); the as-of restriction along the closure,
  least at its anchor (`asOfStar_least`), and uniform pins
  (`asOf_joint_monotone`); a claim is certifiable from the record and
  monotone exactly when it is ◆ of a claim certifiable from the record
  (`cert_mono_eq_once`); and Refutation's fact half (`refuted_verifiable`).
* `Core.Owed.AtTheLog` — prefix growth's strict closure is well founded
  (`prefix_strict_wf`), so the generating sets read `[min φ, φ]` at the log
  (`log_anchors_interval`).
* `Core.Owed.Calculus` — terms over a host's atoms, their types
  calculated from each atom's form, never declared (`Host`, `Term`), sound
  with no premise on the term (`Term.sound`); the ◆ rule is the best sound
  rule wherever the monotone face is full (`once_rule_best`); a citation
  owes exactly what its parts owe (`all_full`).

Part 5, what happens when a claim is carried to another record:
* `Core.Carrying.Conservation` — reindexing along a map with a section
  preserves and reflects each condition (`conservation_determined_iff`,
  `conservation_monotone_iff`, `conservation_certifiable_iff`).
* `Core.Carrying.Image` — the lift as an existential image, read by a
  verifier exactly when it is complete and image-sound
  (`forced_of_readsLift`), monotone over growth that erases nothing, with its
  schemes and chains (`LiftChain.verifierOf_spec`,
  `LiftChain.andScheme_enduringSound`, `enduringScheme_imageSound_iff`).
* `Core.Carrying.Equivocation` — two views along a pair of growth maps:
  agreement from one view is undetermined
  (`oneView_agreement_undetermined`), and disagreement is monotone
  (`divergence_monotone`).
* `Core.Carrying.AtTheLog` — the coproduct alphabet and its erasure, the
  negated lift, and the split and joint views of one log.

The log's results at the oracle stratum are in the `Log` library
(`Log.ListModel`).
-/
