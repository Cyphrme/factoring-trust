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

/-!
# Part 7: the evidence record, and what an artifact stands on

`Core.Verification` states one model: claims over records that grow by a
reflexive relation, read by a verifier of bounded power. The log, records
growing by prefix, is its running instance (part 6). This part is a second
instance, for the question of what an artifact stands on: an artifact is
built from parts, and each part is judged on the evidence recorded about it.

**What is judged.** The landmarks are judged of a finite list of roots, read
only through its members (`mem_parts`) — so a set presented as a list — on
everything the list stands on, `parts as`, the union of the roots' dependency
closures; one artifact is the one-root case `[a]`. A list of
roots stands on its seeds at an evidence record when every part it stands on
is closed there or is a declared seed (`StandsOnSeeds`), and meets the
provenance threshold there when every such part that is not a seed is
established (`ProvenanceThreshold`). The evidence record is where the list
is judged, not the thing judged: it holds items naming ids, not artifacts.
Three results are this part's claims about a list of roots:

1. Standing on the seeds is read off the roots: a list stands on its seeds
   exactly when every root is closed or a declared seed, because being
   closed is a weakest-link grade (`standsOnSeeds_iff_closed_or_seed`).
2. The threshold is not: establishment is a part's own, so the threshold
   ranges over every part beneath the roots, and one established root can
   stand over an unestablished input (`provenanceThreshold_not_hereditary`).
   With (1), this is why the threshold is a landmark of its own.
3. The parts still owed, counted once across the list, never rise as evidence
   grows and reach zero exactly at standing on the seeds (`owedCount_anti`,
   `owedCount_eq_zero_iff`).

Both landmarks are monotone in evidence (`standsOnSeeds_mono_evidence`,
`provenanceThreshold_mono_evidence`) and attainable exactly under explicit
conditions (`attainable_iff`, `provenanceThreshold_attainable_iff`). Standing
on the seeds is antitone in the roots (`standsOnSeeds_of_subset`) and not
monotone in them: a root added later leaves its parts open until its own
evidence arrives. Evidence names a part by id and label, so the statements
are exact relative to that identity; they read part-wise exactly when ids
are unique across everything the list stands on (`Identified as`), which
per-root `Identified` does not give, since two roots may share an id.

**What this part takes as given, forces and absorbs.** It takes as
parameters what a domain supplies: the node structure, the payload checks
`wellFormed`, `labelOf` and `closureOk`, and the admission policy, and,
for admission, each step's mode (`defeasibleStep`) and the refutation
channel between labels (`refutes`), with, for the faults, the domain's
step check (`entails`), the grades a presentation asserts (`asserted`)
and what each corroboration read (`builtFrom`). It
chooses inclusion growth for the evidence record (`Factoring.inclGrowth`),
so nothing recorded is erased, and it also reads logs by prefix, where an
artifact is realized as logs (`Evidence.Realization`). It forces that the
seeds stay open under every evidence record and every policy
(`seeds_least`), the conditions under which a list of roots comes to stand
on its seeds (`attainable_iff`), and that the open surface is not a function of the build
record (`openSurface_not_function_of_record`). Everything else is parts 1 to
5, read there.

* **The records** are evidence records (`EvidenceRecord`): signed
  corroborations and vouches.
* **The context** is a part of an artifact (`Node`): a declared seed, an
  undeclared leaf, or a payload derived from inputs.
* **The claim** is that the part is closed (`closedClaim`): `classify`'s
  verdict, under an admission policy.

The model's conditions read on that claim as on any other
(`Evidence.Claim`): it is monotone, it is not determined while the part is
the context, and it is enduring once the part is fixed; Refutation holds
over the evidence record. Nothing here is a second theory. Each result is a
condition of the model read at this instance (closure's monotonicity is
proved here, by `classify`'s own recursion), an unfolding of `classify`, the
determination face applied to a seed's binding claim, a count over a
closure, or what a log realizing the artifact determines. The vocabulary
(the open surface, the basis, `StandsOnSeeds`, the provenance threshold, the
distance) names what the per-part verdicts say about everything a list of
roots stands on. The library is Mathlib-free.

**Grounding** is this part's law: the seeds are the least the open surface
can be, when some evidence brings the roots to stand on their seeds
(`Evidence.Grounding`). No evidence record removes a seed, and no scheme
discharges one; and some evidence brings a list of roots to stand on its
seeds exactly when the leaves are seeds, the derived parts pass their checks, and
the policy admits whom the evidence needs.

**Admission** reads the same closure with a different per-part check
(`Evidence.Premises`, `Evidence.Faults`). A domain admits each derived step
one of two ways: offered as entailed, or admitted as a presumption, kept
only while unrefuted. A list of roots is *bounded* when every part is a
declared seed or a step offered as entailed, and *defeasible* when some
part is a presumption. The two are exclusive
(`not_bounded_and_defeasible`), and past the provenance threshold every
list is one or the other (`bounded_or_defeasible_of_provenanceThreshold`);
there, an admitted refutation of any part strikes the presumptions beneath
it or contradicts a bounded part (`strikes_or_contradicts`). The class is
read off how each step was admitted, not off what its content is about
(`Evidence.Worked.conjecture_defeasible`). The faults of a submission are
fault checks, each an ∃ over the same closure, identified from the record
by exhibiting the failing part: circular, shadowed, equivocal, unentailed,
inflated and accommodated; a presumption nothing can refute is sealed.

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

## Module map, in reading order

* `Evidence.Node` — `Node`, `depclosure`, `parts`, seeds.
* `Evidence.Items` — `Item`, `EvidenceRecord`, `Policy`.
* `Evidence.Classify` — `established`, `corroborated`, `classify`, the
  cascade lemmas, and the grades as the partition the named landmarks
  generate.
* `Evidence.Claim` — closure as a claim of the model: monotone
  (`closedClaim_monotone`), not determined while the part is the context
  (`closedClaim_not_determined`), enduring for a fixed part
  (`closed_fixed_verifiable`); and a vouch's warrant, Refutation over the
  evidence record (`vouch_refutation_verifiable`).
* `Evidence.Distinct` — counting parts rather than paths.
* `Evidence.Accounting` — `openSurface`, `basis`, `StandsOnSeeds`,
  `ProvenanceThreshold`, `distance`; completeness, non-vacuity, and closure's
  monotonicity read over a closure.
* `Evidence.Partition` — `surfaceSeeds`/`surfaceVouched`/`surfaceAnonymous`,
  the surface partition, and its two marks, `ProvenanceThreshold` and
  `StandsOnSeeds`, as biconditionals over it.
* `Evidence.Grounding` — the weakest link, grades that only rise, when a
  list of roots can come to stand on its seeds or reach the threshold, the
  seeds as the least open surface, Grounding's variant, the parts still
  owed, and the grade link: for a domain whose closing check reads a
  calculated type off the payload's own form, `classify` closes a part
  exactly when every non-seed part beneath it owes nothing by that type
  and has its evidence on record (`Evidence.closed_iff_owes_nothing`).
* `Evidence.Premises` — a step's admission mode, `Bounded` and `Defeasible`
  as the two exclusive classes it reads, the strike/contradiction sorting
  theorem past the provenance threshold (`strikes_or_contradicts`), and the
  seal a presumption nothing refutes.
* `Evidence.Faults` — the six named defects of a submission: circular,
  shadowed, equivocal, unentailed, inflated and accommodated, and the core,
  the greatest fault-free sub-list of roots for the per-part ones among
  them.
* `Evidence.Realization` — an artifact's parts as logs of the list model;
  determination at the seeds, the trust owed at the seeds
  (`seeds_undischargeable_and_open`); and what a log determines of the open
  surface.
* `Evidence.SuretyLite`, `Evidence.Grades`, `Evidence.SelfInstance`,
  `Evidence.Trace`, `Evidence.Endures` — the domains (below).
* `Evidence.Closure` — a closure is one claim: each part's own content and,
  by pointer, its inputs' claims, flattened to the conjunction over
  everything it stands on (`claim_iff_closure`, `roots_iff_parts`); standing
  on the seeds makes every derived part's term full, and the roots' claim
  enduring (`Endures.standsOnSeeds_parts_full`,
  `standsOnSeeds_verifiable`).

## Domains

Each domain supplies concrete `Payload`, `Label`, `Signer` types (with
`[DecidableEq Label]`) and the three payload predicates `wellFormed`,
`labelOf`, `closureOk`. A domain that states the trust owed at the seeds supplies besides
its own binding claim `φ_bind : Factoring.Claim` with its
`hfiber : ¬ Factoring.Determined φ_bind` hypothesis (explicit, never proved,
never a fresh axiom), a seed inventory, and the non-vacuity examples (a
closed node; a `StandsOnSeeds` closure through a seed; a defeated
`StandsOnSeeds`; and, when the domain's policy admits no vouchers,
`no_vouchers_no_standsOnSeeds`'s example). `Evidence.SuretyLite` supplies
them as `w1_closed_artifact`, `w2_base_bounded_standsOnSeeds`,
`w3_defeated_standsOnSeeds` and `w4_no_vouchers_no_standsOnSeeds`.
The parametrization itself — the section variables threaded through
`Evidence.Classify`/`Evidence.Accounting`/`Evidence.Realization` — IS
the plug-in point; a domain is a module that opens these definitions at
concrete types rather than a separate bundling structure. The domains:
`Evidence.SuretyLite`, the surety ceiling; `Evidence.Grades`, the paper's own
grades, with `Evidence.SelfInstance` generated from its claim markers;
`Evidence.Trace`, one closure traced admission by admission, the source of
the paper's closure figure; and `Evidence.Endures`, parts whose payloads are
terms of the log's calculus, whose closed parts' terms denote enduring
claims. `Effective.Release` is a further instance of that
kind, a specification, Lemma L, a test run and a release, whose terms are
typed at the computable stratum; it lives in `Effective` because it needs
Mathlib, which `Evidence` does not import.

The light surety witness's scope is enforced structurally: this workspace's
`lakefile.toml` requires only `mathlib`, so no fuller build-domain model is
importable here at all — a domain that tried to import one would fail to
build, not merely fail review.
-/
