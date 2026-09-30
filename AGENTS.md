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
- The one theorem: the trichotomy, stated once over any verifier stratum closed
  under the operations its proof uses (`EonEalm.trichotomy_at`); the oracle and
  computable strata are its instances. The polynomial stratum is future work,
  and the statement says so.
- Corollaries: EON and EALM, as clean specializations of the one theorem, and
  one impossibility corner ("pick two") per condition.
- Companion theorem: the general **verification ceiling** — the trust residue is
  minimal and bounded.
- Two witnesses of generality over ONE neutral core: an identity instance and a
  deliberately light surety instance (the surety instance is not fully exposited;
  its empirical treatment is a follow-up paper, cited not included).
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
  commitment, the three conditions, one trichotomy over any stratum and growth
  relation, and the canonical factoring), the list model as its instance,
  axes, schemes, corollaries, the erasure property, design-level optimality
  (`Core/Design.lean`: the design that records every recordable fact is least
  in trust owed), Admission, the law of unenforced invariants
  (`Core/Admission.lean`), and the feeding lemmas for the factorization
  display.
- `Effective/` — Mathlib: the computable stratum, the factorization display
  (`factorization_COMP`), the necessity ablations, lifting at the computable
  stratum, the conservation of certifiability under neutral transport, honest
  tags, the connective rule for compound claims, and the canonical factoring
  and its cells at the computable stratum.
- `Transport/` — the record-transport law.
- `Ceiling/` — the docimastic calculus: what an artifact stands on (closed,
  vouched, anonymous parts; distance), and the general (domain-neutral)
  verification ceiling.
- `Witness/` — the cell table; the connective rule's
  soundness, optimality and inexactness; the query term
  grammar and its coverage/nominative adequacy legs, over a flat fold monoid
  and, widened, over positional summaries typed by their window's endpoints;
  and the positional boundary theorem (extracting a local positional
  homomorphism from any sound, complete, non-over-revealing window scheme).
- `Instance/` — the identity and light-surety witnesses; the prefix/window
  bounded schemes and their positional generalization; and the
  Certificate-Transparency-style consistency claim, exhibited as a member of
  the positional grammar; and the paper's own grades as an instance of the
  docimastic calculus (`Instance/Grades.lean`, with `Instance/SelfInstance.lean`
  generated from the paper's claim markers by `docs/paper/tools/make_appendices.py`).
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
"Trichotomy" is the theorem; "Factoring Trust" is the work; the two calculi
are the *monimic* (claims over a record) and the *docimastic* (what an artifact
stands on); "verification ceiling" is the docimastic calculus's general
theorem; "surety ceiling" is its build-domain specialization (the follow-up
paper).
