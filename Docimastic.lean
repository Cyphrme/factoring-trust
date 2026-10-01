import Docimastic.Node
import Docimastic.Evidence
import Docimastic.Classify
import Docimastic.Claim
import Docimastic.Distinct
import Docimastic.Accounting
import Docimastic.Partition
import Docimastic.Ceiling

/-!
# Docimastic — the neutral verification ceiling

The general (domain-neutral) companion to the trichotomy: the trust residue
is minimal and bounded. No Mathlib dependency anywhere in this package; it
imports `Core`, whose claims its evidence records carry.

## The one principled decision

The neutral core fixes the SHAPE of establishment and closure; the domain
supplies only payload-level predicates. Establishment is
`wellFormed ∧ admitted-vouch`; closure additionally demands
`admitted-corroboration ∧ domain-closure ∧ recursive closure`. This is NOT
domain parochialism promoted to a core — it is the derived/asserted evidence
partition made structural: every `closed`
verdict rests on at least one **derived** item (a corroboration — a
re-runnable record, closing what is certifiable from the record) and at
least one **asserted** item (a vouch — keyed judgment, closing what is not
record-determined and hence, by the gate, closable by testimony only). The
two mandatory species are the determination split showing up in the
accounting. Monotonicity is *not* promoted to a third evidence species here
— it enters as σ-relativity (retraction-as-omission and re-evaluation), not
as a species of evidence.

The rejected alternative: a fully-parametric admission rule under which the
domain returns whatever evidence set it counts. More general, but every
accounting theorem then carries lawfulness side-conditions for no motivating
second instance — one instance, one fixed shape.

## Module map

* `Docimastic.Node` — `Node`, `depclosure`, seeds.
* `Docimastic.Evidence` — `Evidence`, `EvidenceRecord`, `Policy`.
* `Docimastic.Classify` — `established`, `corroborated`, `classify`, and the
  cascade lemmas.
* `Docimastic.Claim` — closure as a claim of the calculus over the evidence
  record: monotone (`closedClaim_monotone`), not determined while the part is
  the context, enduring for a fixed part; and a vouch's warrant, Refutation
  over the evidence record (`vouch_refutation_endures`).
* `Docimastic.Accounting` — `openSurface`, `basis`, `Total`, and the
  completeness/non-vacuity theorems.
* `Docimastic.Partition` — `surfaceSeeds`/`surfaceVouched`/`surfaceAnonymous`,
  the surface partition, and the provenance-floor/total marks as
  biconditionals over it.
* `Docimastic.Ceiling` — `Discharges` and the `ceiling` display: the actual
  junction between the accounting world (`Node`) and the scheme world
  (`Record`/`Claim`/`Scheme`).

## The instance interface

Each instance over this one neutral core supplies: concrete `Payload`, `Label`,
`Signer` types (with `[DecidableEq Label]`); the three payload predicates
`wellFormed`, `labelOf`, `closureOk`; its own binding claim `φ_bind : Factoring.Claim`
with its `hfiber : ¬ Factoring.Determined φ_bind` hypothesis (explicit,
never proved, never a fresh axiom); a seed inventory; and the four
non-vacuity witnesses (a closed node; a `Total` closure through a seed; a
defeated `Total`; and, when the instance's policy admits no vouchers,
`no_vouchers_no_total`'s witness). The parametrization itself — the section
variables threaded through `Docimastic.Classify`/`Docimastic.Accounting`/
`Docimastic.Ceiling` — IS the plug-in point; an instance is a module that opens
these definitions at concrete types rather than a separate bundling
structure. The instance, `Instance.SuretyLite`, lives
in the `Instance` library, outside this package.

The light surety witness's scope is enforced structurally: this workspace's
`lakefile.toml` requires only `mathlib`, so no fuller build-domain model is
importable here at all — an instance that tried to import one would fail to
build, not merely fail review.
-/
