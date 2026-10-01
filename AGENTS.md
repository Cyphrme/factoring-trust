# Factoring Trust — project boundary

## Goal
The canonical, self-contained, machine-checked Lean artifact and paper for
**Factoring Trust: An Exact, Mechanized Characterization of Enduring Claims**. The result: trust is the complement of verifiability, and above a floor
that complement FACTORS — verification fails for exactly three reasons
(determination, certifiability, monotonicity), each failure naming whom you must
trust and what the cure costs, with the "exactly" carried by a machine-checked
biconditional.

This repository is the CANONICAL home of that contribution — a stand-alone
result, independent of any product — built for a reviewer: one small repository
that is exactly the artifact plus the paper.

## The prime directive — MINIMAL REPRESENTATION, not preservation
The mathematics is already proven true elsewhere; this repository exists to
present it MINIMALLY, for an elegant, exhaustive, reviewer-legible exposition.
**Optimize on minimality and reviewer clarity alone. Never preserve structure
for its own sake.** The question is always "what is the minimal, most legible
form" — never "what already exists." This is the single most important
instruction here: the default pull is to preserve prior code, and that default
is wrong for this artifact.

## Scope — the flagship
- The one theorem: the characterization, stated once over any verifier
  stratum closed under the operations its proof uses and any growth relation
  (`Factoring.characterization`, with its snapshot leg `Factoring.snapshot`);
  the oracle and computable strata are its instances. The polynomial stratum
  is future work, and the statement says so.
- Corollaries: EON and EALM, as clean specializations of the one theorem, and
  one impossibility corner ("pick two") per condition.
- One calculus, two instances. The flagship: claims over a log growing by
  prefix (the list model). The artifact instance: the claim that a part of an
  artifact is closed, over an evidence record growing by inclusion
  (`Docimastic`). The artifact instance carries no companion theorem: its
  growth facts are closure's monotonicity (`Docimastic.closedClaim_monotone`)
  read over a closure, and its **seed residue** is the gate applied to the
  seeds' binding claims (`Docimastic.seeds_undischargeable_and_residual`), a
  corollary.
- Two domains exercise the instances: the identity instance (equivocation over
  the list model) and a deliberately light surety instance, a domain of the
  artifact instance (the surety instance is not fully exposited; its empirical
  treatment is a follow-up paper, cited not included).
- The floor: two residuals (binding, fidelity), scoped as prose where
  unmechanized (and said so).

NOT in this artifact — cited, never vendored, to keep the reviewer's trusted base
minimal: the full surety/build model, the deployment (eml) bridge, and the
companion engine. The paper reports the engine's scale run of the bounded
construction in one paragraph, cited as a companion artifact, measured rather
than proved; everything else those artifacts do is follow-up work.

## Structure — target
A single self-contained Lean workspace:
- `Core/` — no Mathlib: the model stated once (`Core/Factoring.lean`: growth,
  commitment, the three conditions, the characterization over any stratum and
  growth relation, and the canonical factoring); the record class and
  the erasure property, with Refutation over any growth that erases nothing
  (`Core/Growth.lean`); the list model as its instance, with the record-side
  forms of determination and monotonicity (`Core/Model.lean`); binding and
  incompressibility (`Core/Commitment.lean`, `Core/CollisionExtraction.lean`);
  schemes; corollaries, including the order of failure (`failureMode`, over
  `Factor`); design-level optimality (`Core/Design.lean`: the design that
  records every recordable fact is least in trust owed); and Admission, the
  law of unenforced invariants (`Core/Admission.lean`).
- `Effective/` — Mathlib: the computable stratum, the necessity ablations,
  lifting at the computable stratum, the conservation of certifiability
  under neutral transport, honest tags, the connective rule for compound
  claims, and the canonical factoring and its cells at the computable
  stratum.
- `Transport/` — the record-transport law.
- `Docimastic/` — the artifact instance: the calculus read over an evidence
  record that grows by inclusion, with a part of an artifact as the context.
  Parts and evidence; `classify`, and closure as a claim of the calculus
  (monotone, not determined while the part is the context, enduring for a
  fixed part; Refutation over evidence); the open surface, basis, `Total`,
  provenance floor and distance, read over a closure; and an artifact's parts
  realized as logs: the gate at the seeds (the seed residue) and what a log
  determines of the open surface. Mathlib-free; it imports `Core`.
- `Monimic/` — the cell table; the connective rule's
  soundness, optimality and inexactness; the query term
  grammar and its coverage/nominative adequacy legs, over a flat fold monoid
  and, widened, over positional summaries typed by their window's endpoints;
  and the positional boundary theorem (extracting a local positional
  homomorphism from any sound, complete, non-over-revealing window scheme).
- `Instance/` — the identity and light-surety witnesses; the prefix/window
  bounded schemes and their positional generalization; and the
  Certificate-Transparency-style consistency claim, exhibited as a member of
  the positional grammar; and the domains of the artifact instance: the
  surety instance, closure over the list model's own claims
  (`Instance/MonimicGrade.lean`), and the paper's own grades
  (`Instance/Grades.lean`, with `Instance/SelfInstance.lean` generated from
  the paper's claim markers by `docs/paper/tools/make_appendices.py`).
- `Checks.lean` — the axiom evaluator and the kernel-checked non-vacuity
  instances; it imports every library, so it is its own library. With it,
  `Checks/Laws.lean`: the law registry, whose `#rests_on` output, pinned in
  the build, is what each law rests on.
- `docs/` — the paper.

## Toolchain, build, acceptance
Lean `leanprover/lean4:v4.29.1` (pinned in `lean-toolchain`); build with
`lake build`. Acceptance bar for any change: `lake build` clean with zero
warnings. `Entry` and `Context` are parameters, so the development declares no
axiom of its own, and `Checks.lean` enforces that inside the build: it guards
the flagship theorems' `#print axioms` footprints, scans every project
declaration's own axiom footprint the same way (Lean's own three at most,
never `sorryAx`), and fails on any axiom declaration in a project module. A
change that adds a flagship adds its guard there.

## Names
"The characterization" is the theorem (`Factoring.characterization`;
"trichotomy" is retired from prose); "Factoring Trust" is the work. There is
one calculus, the *monimic*: claims over a record that grows. *Docimastic* names
its artifact instance (what an artifact stands on, after the Athenian
scrutiny), not a second calculus; the `Monimic` and `Docimastic` libraries
are named for the flagship's claim language and for that instance. The *seed
residue*, formerly the "verification ceiling", is the gate read at an
artifact's seeds: a corollary, not a companion theorem. The *total ceiling*
is `Total`, the open surface holding nothing but seeds. "Surety ceiling" is
the seed residue at the build domain (the follow-up paper).
