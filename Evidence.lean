import Evidence.Node
import Evidence.Items
import Evidence.Classify
import Evidence.Claim
import Evidence.Distinct
import Evidence.Accounting
import Evidence.Partition
import Evidence.Grounding
import Evidence.Premises
import Evidence.Faults
import Evidence.Realization
import Evidence.SuretyLite
import Evidence.Grades
import Evidence.SelfInstance
import Evidence.Trace
import Evidence.Endures
import Evidence.Closure
import Evidence.BoundedSound

/-!
# Evidence — the evidence record, and what an artifact stands on

**Rank: structures (3).** The evidence record is one of the three
structures, the models in which the lower ranks are read. It reads the
foundation (the model; the characterization,
`Factoring.verifiable_iff_certifiable_monotone`; the representation and its
determination face), the frame (inclusion growth erases nothing, and
cohesion of the identity), the maps (the formers and the calculus,
`Factoring.Term`, and Write-once's admission readings) and the log's
calculus (`Log.Calculus.foldHost`, `Log.Calculus.full_endures`). It
contributes only what none of them gives: an order theory over the evidence
record, Grounding, and the accounting of a list of roots that the
grades generate. Everything else here is a corollary, a realization or a
domain reading of a lower rank.

## One question, one varying condition

An artifact is built from parts, and each part is judged on the evidence
recorded about it. That a part was produced by its step from its inputs is a
claim its content does not fix, so it owes a witness: determination is the
condition that varies here, and certifiability and monotonicity stay as the
model has them. Evidence is the discharging of that witness, and the
grades are its stages: `anonymous`, no witness named; `vouched`, named;
`closed`, checked; `given`, a declared seed, which is declared and not
discharged. The paper calls the vouch an *attestation*, a vouched part
*attested* and its signer an *attester*; the Lean keeps `Item.vouch`,
`vouched` and the policy's voucher (`Evidence.Classify`, `Evidence.Items`).
The provenance threshold is determination at *who*: it holds where the
party relied on for each part is fixed by the record
(`provenanceThreshold_iff_reliedOn_determined`).

The evidence record is where a list is judged, not the thing judged: it holds
items naming ids, not artifacts, growing by inclusion
(`Factoring.inclGrowth`), so nothing recorded is erased. Its records are
evidence records (`EvidenceRecord`), its context is a part (`Node`), and its
claim is that the part is closed (`closedClaim`), `classify`'s verdict under
an admission policy.

**What is judged.** The landmarks are judged of a finite list of roots, read
only through its members (`mem_parts`), on everything the list stands on,
`parts as`, the union of the roots' dependency closures; one artifact is the
one-root case `[a]`. A list of roots stands on its seeds at an evidence
record when every part it stands on is closed there or is a declared seed
(`StandsOnSeeds`), and meets the provenance threshold there when every such
part that is not a seed is established (`ProvenanceThreshold`). Evidence
names a part by id and label, so the statements are exact relative to that
identity; they read part-wise exactly when ids are unique across everything
the list stands on (`Identified as`), which per-root `Identified` does not
give, since two roots may share an id.

**What it takes as given.** It takes as parameters what a domain supplies:
the node structure, the payload checks `wellFormed`, `labelOf` and
`closureOk`, and the admission policy, and, for admission, each step's mode
(`defeasibleStep`) and the refutation channel between labels (`refutes`),
with, for the faults, the domain's step check (`entails`), the grades a
presentation asserts (`asserted`) and what each corroboration read
(`builtFrom`). The hypotheses its flagships carry are classified in
`Checks/Hypotheses.lean`. The library is Mathlib-free.

## Reading order

The modules follow the evidence record's own order: the record, the grades,
the threshold, Grounding, standing, admission, the faults, the closure
theorem and the domains.

* `Evidence.Node` — `Node`, `depclosure`, `parts`, seeds, `Identified`.
* `Evidence.Items` — `Item`, `EvidenceRecord`, `Policy`: the record.
* `Evidence.Classify` — `established`, `corroborated`, `classify`, the
  cascade lemmas, and the grades as the partition the named landmarks
  generate (`landmarks_injective`, `grades_coarsest`).
* `Evidence.Claim` — closure as a claim of the model: monotone
  (`closedClaim_monotone`), not determined while the part is the context
  (`closedClaim_not_determined`), Refutation over the evidence record, and
  the party relied on (`reliedOnClaim`).
* `Evidence.Distinct` — counting parts rather than paths.
* `Evidence.Accounting` — `openSurface`, `basis`, `StandsOnSeeds`,
  `ProvenanceThreshold`, `distance`; the threshold as determination at *who*
  (`provenanceThreshold_iff_reliedOn_determined`); and standing endures
  along the evidence record (`standsOnSeeds_enduring`), a corollary of the
  oracle line along growth, `Factoring.non_crossing_hidden_oracle_G`.
* `Evidence.Partition` — `surfaceSeeds`/`surfaceVouched`/`surfaceAnonymous`,
  the surface partition, and its two marks, `ProvenanceThreshold` and
  `StandsOnSeeds`, as biconditionals over it.
* `Evidence.Grounding` — Grounding, the structure's own theorem: the
  weakest link, grades that only rise, when a list of roots can come to
  stand on its seeds or reach the threshold (`attainable_iff`), the seeds as
  the least open surface (`seeds_least`), the parts still owed
  (`owedCount_anti`, `owedCount_eq_zero_iff`), and the grade link: for a
  domain whose closing check reads a calculated type off the payload's own
  form, `classify` closes a part exactly when every non-seed part beneath
  it owes nothing by that type and has its evidence on record
  (`Evidence.closed_iff_owes_nothing`).
* `Evidence.Premises` — admission. A step's mode, `Bounded` and `Defeasible`
  as the two exclusive classes it reads, an admission kept exactly when no
  extension strikes it (`admission_kept`, `bounded_admission_kept`,
  corollaries of Write-once, `Factoring.kept_iff`), the strike and
  contradiction sorting theorem past the provenance threshold
  (`strikes_or_contradicts`), and the seal a presumption nothing refutes.
* `Evidence.Faults` — the six named defects of a submission: circular,
  shadowed, equivocal, unentailed, inflated and accommodated, and the core,
  the greatest fault-free sub-list of roots for the per-part ones among
  them.
* `Evidence.Realization` — what a log determines of the open surface: a
  record that forgets the parts leaves it owed
  (`openSurface_not_function_of_record`), a record that carries them
  determines it (`openSurface_of_linRecord`).
* `Evidence.Endures` and `Evidence.Closure` — the calculus read at the
  evidence record. A part whose closing check is "owes nothing" carries an
  enduring claim (`Endures.closed_endures`) and not conversely
  (`Endures.endures_not_closed`); a closure is one claim, flattened to the
  conjunction over everything it stands on (`claim_iff_closure`,
  `roots_iff_parts`); and standing on the seeds makes every derived part's
  term full and the roots' claim enduring (`Endures.standsOnSeeds_parts_full`,
  `standsOnSeeds_verifiable`, the coupling corollary).
* `Evidence.BoundedSound` — under a sound step check, a bounded closure free
  of the unentailed fault claims only what holds at every record
  (`bounded_sound_valid`, by `claim_of_sound_steps`): leaves carry no
  content, so validity is the strongest semantic form.
* `Evidence.SuretyLite`, `Evidence.Grades`, `Evidence.SelfInstance`,
  `Evidence.Trace` — the domains (below).

## The theorems, by role

**Grounding is the structure's law.** The seeds are the least the open
surface can be, when some evidence brings the roots to stand on their seeds
(`seeds_least`). No evidence record removes a seed
(`seed_mem_openSurface`), because a seed's binding claim is undetermined, so
no scheme discharges the witness it owes (`Factoring.determination_face`);
and some evidence brings a list of roots to stand on its seeds exactly when
the leaves are seeds, the derived parts pass their checks, and the policy
admits whom the evidence needs (`attainable_iff`). Standing on the seeds is
read off the roots, because being closed is a weakest-link grade
(`standsOnSeeds_iff_closed_or_seed`); the threshold is not, since one
established root can stand over an unestablished input
(`provenanceThreshold_not_hereditary`), which is why the threshold is a
landmark of its own. Both landmarks are monotone in evidence
(`standsOnSeeds_mono_evidence`, `provenanceThreshold_mono_evidence`), and
standing on the seeds is antitone in the roots (`standsOnSeeds_of_subset`)
and not monotone in them.

**Standing endures.** Standing on the seeds is an enduring claim over the
evidence record's growth (`standsOnSeeds_enduring`), a corollary of the
foundation's oracle line along growth.

**Admission is Write-once at the evidence record.** A domain admits each
derived step one of two ways: offered as entailed, or admitted as a
presumption, kept only while unrefuted. A list of roots is *bounded* when
every part is a declared seed or a step offered as entailed, and
*defeasible* when some part is a presumption. The two are exclusive
(`not_bounded_and_defeasible`), and past the provenance threshold every list
is one or the other (`bounded_or_defeasible_of_provenanceThreshold`); there,
an admitted refutation of any part strikes the presumptions beneath it or
contradicts a bounded part (`strikes_or_contradicts`). The class is read off
how each step was admitted, not off what its content is about
(`Evidence.Worked.conjecture_defeasible`).

**The faults** are fault checks, each an ∃ over the same closure,
identified from the record by exhibiting the failing part: circular,
shadowed, equivocal, unentailed, inflated and accommodated; a presumption
nothing can refute is sealed. The naming faults are the evidence record's
version of the requirement that names bind (`Identified`).

**The closure theorem is a coupling corollary.** Endurance is the
foundation's and the calculus's, and the evidence record says who stands
behind the parts; the closing check couples the two, and that check is
forced to be "owes nothing" once it reads the calculated type alone
(`Effective.Language.owesNothing_forced`). Who stands and whether the claim
endures are independent (`Endures.endures_not_closed`).

## The shape of closure

The instance fixes the shape of establishment and closure, and the domain
supplies only payload-level predicates. Establishment is `wellFormed` and an
admitted vouch; closure adds an admitted corroboration, the domain's closure
check, and the closure of every input. Every `closed` verdict therefore
rests on at least one derived item, a corroboration, which closes what is
certifiable from the record, and one asserted item, a vouch, which closes
what the record does not determine and so, since a certifiable claim is
determined, only testimony closes (`closed_carries_corroboration_in_basis`,
`closed_carries_vouch_in_basis`). Monotonicity is not a third species: it is
the model's own condition, which closure meets (`closedClaim_monotone`).

## Domains

Each domain supplies concrete `Payload`, `Label`, `Signer` types (with
`[DecidableEq Label]`) and the three payload predicates `wellFormed`,
`labelOf`, `closureOk`. A domain that states the trust owed at the seeds
supplies besides its own binding claim `φ_bind : Factoring.Claim` with its
`hfiber : ¬ Factoring.Determined φ_bind` hypothesis (explicit, never proved,
never a fresh axiom), a seed inventory, and the non-vacuity examples (a
closed node; a `StandsOnSeeds` closure through a seed; a defeated
`StandsOnSeeds`; and, when the domain's policy admits no vouchers,
`no_vouchers_no_standsOnSeeds`'s example). `Evidence.SuretyLite` supplies
them as `w1_closed_artifact`, `w2_base_bounded_standsOnSeeds`,
`w3_defeated_standsOnSeeds` and `w4_no_vouchers_no_standsOnSeeds`. The
parametrization itself, the section variables threaded through
`Evidence.Classify` and `Evidence.Accounting`, is the plug-in point; a
domain is a module that opens these definitions at concrete types rather
than a separate bundling structure.

The domains are domain readings: `Evidence.SuretyLite`, the surety ceiling,
which is Grounding at the build domain (`surety_ceiling`);
`Evidence.Grades`, the manuscript grading model, with `Evidence.SelfInstance`
auditing the three companion manuscripts' formal results, grants, prose
arguments, and cited external claims; and `Evidence.Endures`, parts whose
payloads are terms of the log's calculus, whose closed parts' terms denote
enduring claims. `Evidence.Trace` is a realization, one closure traced
admission by admission, the source of the paper's closure figure.
`Effective.Release` is a further domain, a specification, Lemma L, a test
run and a release, whose terms are typed at the computable stratum; it
lives in `Effective` because it needs Mathlib, which `Evidence` does not
import.

The light surety witness's scope is enforced structurally: this workspace's
`lakefile.toml` requires only `mathlib`, so no fuller build-domain model is
importable here at all — a domain that tried to import one would fail to
build, not merely fail review.
-/
