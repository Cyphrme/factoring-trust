# Factoring Trust

**An Exact Representation of Verification**

This repository contains the Lean 4 mechanization and manuscripts for a research
program on offline, non-interactive verification over evolving committed state.
Under two explicit grants—cohesion of the commitment map along state evolution
and faithful execution of the specified verifier—error-free verification with
unbounded certificates factors uniquely into three orthogonal conditions:
**determination** ($\mathsf{D}$), **certifiability given the context**
($\mathsf{C}$), and **monotonicity** ($\mathsf{M}$).

Each failed condition identifies the trust owed by a claim (witness, voucher, or
watcher), corresponds to one impossibility face of the Boolean cube (the CAP
indistinguishability obstruction, the Kleene / Rice–Shapiro $\Sigma^0_1$
boundary, and the EON trilemma), and bounds every structural exit available to a
system designer. Dually, oracle exactness on determined monotone claims forces
cohesion on the commitment map, and demanding enduring verification of every
entry's presence forces erasure-free state evolution (*monimographs*) on
entry-bearing records.

The compiled manuscripts are at [`factoring-trust.pdf`](factoring-trust.pdf) (Paper 1), [`composing-trust.pdf`](composing-trust.pdf) (Paper 2), and [`grounding-trust.pdf`](grounding-trust.pdf) (Paper 3).

## Research program

All three papers in the series share a single unified Lean 4 workspace:

| Paper | Status | Scope | Lean libraries |
| :--- | :--- | :--- | :--- |
| **Paper 1:** *Factoring Trust: An Exact Representation of Verification* | Preprint ready ([`factoring-trust.pdf`](factoring-trust.pdf), [`docs/paper-1/`](docs/paper-1/)) | Semantic model, cohesion & preimage collision extraction, characterization ($\mathsf{D} \cap \mathsf{C} \cap \mathsf{M}$), eight-setting representation & Boolean rank three, $\Delta^0_1$ completeness, Erasure (*monimographs*), structural transport ($\blacklozenge$ reflector, $\Delta^0_1$ adjoint asymmetry, Refutation, Design/Least Owed, Conservation), three-field coincidences, and formal transparency-log case study (gossip, monitoring, down-linearity characterization, revocation). | `Core/Foundation/`, `Core/Given/`, `Core/Maps/` (`Exits`, `Design`, `DesignReduction`, `Reindex`, `AtTheLog`), `Log/` (`Equivocation`, `ListModel`, `Witnesses`), `Effective/` (`Computable`, `NonCertifiable`, `Profiles`, `Necessity`, `Pins`, `NoBestRepair`, `Adequacy`, `Conservation`) |
| **Paper 2:** *Composing Trust: A Claim Calculus, Cross-Log Carrying, and Bounded Certificates* | Preprint ready ([`composing-trust.pdf`](composing-trust.pdf), [`docs/paper-2/`](docs/paper-2/)) | Monimic claim calculus (soundness, forcedness, optimality, incompleteness, $\Delta^0_1$ complete language), cross-log commitment carrying and image-soundness (`Image`, `Lifting`, `OffImage`), distributive recombining window schemes (`BoundaryIff`), confluent compact-range consistency proofs, and bounded-width point openings (`Width`). | `Core/Maps/` (`Formers`, `Calculus`, `Image`, `AtTheLog`), `Log/` (`Fold`, `QueryProof`, `Calculus`, `Indexed`, `Window*`, `Boundary*`, `CompactRange`, `Consistency`, `Width`, `OffImage`), `Effective/` (`Connectives`, `Language`, `Lifting`, `NormalForm`, `Profiles`) |
| **Paper 3:** *Grounding Trust: Provenance Closures and Defeasible Admission* | Preprint ready ([`grounding-trust.pdf`](grounding-trust.pdf), [`docs/paper-3/`](docs/paper-3/)) | Evidence records, $\mathbf{3}+\mathbf{1}$ grade partial order, admitted-set invariance, provenance threshold as determination of reliance, seed grounding (`seeds_least`, `attainable_iff`), log realizations, Write-once admission endpoints, bounded vs. defeasible refutation sorting (`strikes_or_contradicts`), six presentation faults & fault-free core, coupling to calculated types (`standsOnSeeds_verifiable`), and trace, build-surety, computable release (test poisoning), cryptographic, and kernel-checked three-paper self-audit realizations. | `Core/Maps/Exits.lean`, `Evidence/` (all 18 modules), `Effective/Release.lean`, `Effective/NormalForm.lean` |

## Repository layout

The Lean 4 development (`leanprover/lean4:v4.29.1`) is stratified into four
ranks checked by the build:

- `Core.lean`, `Core/` (Ranks 0–2, Mathlib-free): foundation, commitment/growth
  forcing, and structural transport over arbitrary record spaces, contexts,
  reflexive growths, and closed strata.
- `Log.lean`, `Log/` (Rank 3, Mathlib-free): append-only logs, two-view
  equivocation and down-linearity, fold calculus, and window/boundary schemes.
- `Evidence.lean`, `Evidence/` (Rank 3, Mathlib-free): evidence records,
  grounding, and defeasible admission.
- `Effective.lean`, `Effective/` (Rank 3, imports Mathlib): computable stratum
  ($\Delta^0_1$), eight-corner completeness on one log, $\Sigma^0_1$ and
  Alexandroff upper-set topology coincidences, and no-best-repair asymmetry.
- `Checks.lean`, `Checks/`: build-enforced audit gates pinning flagship
  statements, axiom footprints, trust escapes, Mathlib isolation, rank ordering,
  and the core import closure (`Core/Foundation/`).
- `factoring-trust.pdf`, `docs/paper-1/`: Paper 1 compiled PDF, LaTeX source
  (`lmcs.cls`), TikZ figures, bibliography, and `Makefile`.
- `composing-trust.pdf`, `docs/paper-2/`: Paper 2 compiled PDF, LaTeX source
  (`lmcs.cls`), TikZ figures, bibliography, and `Makefile`.
- `grounding-trust.pdf`, `docs/paper-3/`: Paper 3 compiled PDF, LaTeX source
  (`lmcs.cls`), TikZ figures, bibliography, and `Makefile`.

## Building and verifying

### Lean 4 mechanization

Build the full workspace and run all audit gates with `lake build`, or inside
the pinned Nix shell:

```sh
nix-shell lean.nix --run "lake build"
```

The build completes with zero warnings (1071 jobs) and fails automatically if
any project module declares a custom axiom (beyond Lean's standard `propext`,
`Classical.choice`, and `Quot.sound`), depends on `sorryAx`, uses a trust escape
(`opaque`, `unsafe`, `@[extern]`, `@[implemented_by]`), violates rank ordering,
or pulls Mathlib into `Core`, `Log`, or `Evidence`.

### Papers (LaTeX / LMCS)

Compile Papers 1, 2, or 3 and build standalone arXiv source archives
(`arxiv-bundle.tar.gz`):

```sh
nix-shell --run "make -C docs/paper-1 && make -C docs/paper-1 arxiv-bundle"
nix-shell --run "make -C docs/paper-2 && make -C docs/paper-2 arxiv-bundle"
nix-shell --run "make -C docs/paper-3 && make -C docs/paper-3 arxiv-bundle"
```

## Acknowledgments

We thank early readers and contributors who strengthened the mechanization and
exposition:

- **[@tyrauber](https://github.com/tyrauber)** (Ty Rauber) for enforcing
  `warningAsError` and contributing the GitHub Actions Lean 4 verification
  workflow ([#1](https://github.com/Cyphrme/factoring-trust/pull/1)).
- **[@ahrazzle](https://github.com/ahrazzle)** (`Foundation-0/math0`) for
  pointing out the coupled-growth projection collapse on
  $\mathcal{X} \times \mathcal{Z}$ (mechanized in `Core/Given/Erasure.lean` and
  noted in Paper 1 §2.2), isolating proper world-restriction
  $\Omega \subsetneq \mathcal{X} \times \mathcal{Z}$ as the boundary of the
  product model, and flagging the `LICENSE` SPDX detection mismatch
  ([#2](https://github.com/Cyphrme/factoring-trust/issues/2)).

## License

The Lean 4 formalization is licensed under the Apache License, Version 2.0
([`LICENSE`](LICENSE)). The manuscripts (`docs/paper-1/`, `docs/paper-2/`,
`docs/paper-3/`, `factoring-trust.pdf`, `composing-trust.pdf`,
`grounding-trust.pdf`) are licensed under CC BY 4.0.
