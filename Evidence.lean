import Evidence.Node
import Evidence.Evidence
import Evidence.Classify
import Evidence.Claim
import Evidence.Distinct
import Evidence.Accounting
import Evidence.Partition
import Evidence.Grounding
import Evidence.Realization
import Evidence.SuretyLite
import Evidence.Grades
import Evidence.SelfInstance
import Evidence.Trace
import Evidence.Endures

/-!
# Evidence — the artifact instance

`Core.Verification` states one calculus: claims over records that grow by a
reflexive relation, read by a verifier of bounded power. The list model, logs
growing by prefix, is its flagship instance. This package is a second
instance, for the question of what an artifact stands on: an artifact is
built from parts, and each part is judged on the evidence recorded about it.

* **The records** are evidence records (`EvidenceRecord`): signed
  corroborations and vouches, growing by inclusion (`Factoring.inclGrowth`),
  so nothing recorded is erased.
* **The context** is a part of an artifact (`Node`): a declared seed, an
  undeclared leaf, or a payload derived from inputs.
* **The claim** is that the part is closed (`closedClaim`): `classify`'s
  verdict, under an admission policy.

The calculus's conditions read on that claim as on any other
(`Evidence.Claim`): it is monotone, it is not determined while the part is
the context, and it endures once the part is fixed; Refutation holds over the
evidence record. Nothing here is a second theory. Each result is a condition
of the calculus read at this instance (closure's monotonicity is proved here,
by `classify`'s own recursion), an unfolding of `classify`, the gate applied
to a seed's binding claim, a count over a closure, or what a log realizing
the artifact determines. The
vocabulary (the open surface, the basis, `Total`, the provenance threshold, the
distance) names what the per-part verdicts say about a whole closure. The
package is Mathlib-free; it imports `Core`.

## The one principled decision

The core of this instance fixes the SHAPE of establishment and closure; the
domain supplies only payload-level predicates. Establishment is
`wellFormed ∧ admitted-vouch`; closure additionally demands
`admitted-corroboration ∧ domain-closure ∧ recursive closure`. This is NOT
domain parochialism promoted to a core — it is the derived/asserted evidence
partition made structural: every `closed`
verdict rests on at least one **derived** item (a corroboration — a
re-runnable record, closing what is certifiable from the record) and at
least one **asserted** item (a vouch — keyed judgment, closing what is not
record-determined and hence, by the gate, closable by testimony only). The
two mandatory species are the determination split showing up in the
accounting. Monotonicity is not a third species of evidence: it is the
calculus's own condition, which closure meets (`closedClaim_monotone`).

The rejected alternative: a fully-parametric admission rule under which the
domain returns whatever evidence set it counts. More general, but every
accounting theorem then carries lawfulness side-conditions for no motivating
second domain — one fixed shape serves every domain here.

## Module map, in reading order

* `Evidence.Node` — `Node`, `depclosure`, seeds.
* `Evidence.Evidence` — `Evidence`, `EvidenceRecord`, `Policy`.
* `Evidence.Classify` — `established`, `corroborated`, `classify`, and the
  cascade lemmas.
* `Evidence.Claim` — closure as a claim of the calculus: monotone
  (`closedClaim_monotone`), not determined while the part is the context
  (`closedClaim_not_determined`), enduring for a fixed part
  (`closedClaim_verifiable`); and a vouch's warrant, Refutation over the
  evidence record (`vouch_refutation_endures`).
* `Evidence.Distinct` — counting parts rather than paths.
* `Evidence.Accounting` — `openSurface`, `basis`, `Total`,
  `ProvenanceThreshold`, `distance`; completeness, non-vacuity, and closure's
  monotonicity read over a closure.
* `Evidence.Partition` — `surfaceSeeds`/`surfaceVouched`/`surfaceAnonymous`,
  the surface partition, and the provenance-threshold/total marks as
  biconditionals over it.
* `Evidence.Realization` — an artifact's parts as logs of the list model;
  the gate at the seeds, the seed residue (`seeds_undischargeable_and_residual`);
  and what a log determines of the open surface.

## Domains

Each domain supplies concrete `Payload`, `Label`, `Signer` types (with
`[DecidableEq Label]`) and the three payload predicates `wellFormed`,
`labelOf`, `closureOk`. A domain that states the seed residue supplies besides
its own binding claim `φ_bind : Factoring.Claim` with its
`hfiber : ¬ Factoring.Determined φ_bind` hypothesis (explicit, never proved,
never a fresh axiom), a seed inventory, and the four non-vacuity witnesses (a
closed node; a `Total` closure through a seed; a defeated `Total`; and, when
the domain's policy admits no vouchers, `no_vouchers_no_total`'s witness).
The parametrization itself — the section variables threaded through
`Evidence.Classify`/`Evidence.Accounting`/`Evidence.Realization` — IS
the plug-in point; a domain is a module that opens these definitions at
concrete types rather than a separate bundling structure. The domains live in
the `Instance` library, outside this package: `Evidence.SuretyLite`, the
surety ceiling; `Evidence.Grades`, the paper's own grades; and
`Evidence.Endures`, parts whose payloads are claims of the list model.

The light surety witness's scope is enforced structurally: this workspace's
`lakefile.toml` requires only `mathlib`, so no fuller build-domain model is
importable here at all — a domain that tried to import one would fail to
build, not merely fail review.
-/
