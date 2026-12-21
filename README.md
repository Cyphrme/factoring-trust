# Factoring Trust

**An Exact Representation of Verification**

Trust is the complement of verifiability: a party or component is trusted
precisely where it is relied on without verification. Given two explicit
grants—a commitment map cohesive along state evolution, and faithful execution
of the specified verifier—offline, non-interactive, error-free verification
over any evolving committed state *factors* completely and uniquely into three
orthogonal conditions: **determination** ($\mathsf{D}$), **certifiability given
the context** ($\mathsf{C}$), and **monotonicity** ($\mathsf{M}$).

Each failed condition names the exact trust owed and the party who must carry
it (witness, voucher, or watcher), places the obstruction on one face of the
Boolean cube alongside CAP, Rice–Shapiro, and EON, and bounds every structural
exit available to the designer. Conversely, oracle exactness forces cohesion on
the commitment map, and enduring entry presence forces erasure-free state
evolution (*monimographs*).

This repository is the canonical, self-contained home of the Lean 4
mechanization and Paper 1 (*Factoring Trust: An Exact Representation of
Verification*, targeting arXiv and *Logical Methods in Computer Science*).
The latest compiled manuscript is at [`factoring-trust.pdf`](factoring-trust.pdf).

## Repository layout

The Lean 4 development (`leanprover/lean4:v4.29.1`) studies one object, trust
owed, across four ranks:

- `Core.lean`, `Core/` (Ranks 0–2, Mathlib-free): the model, characterization,
  exact eight-setting representation, Boolean rank three, cohesion and
  Incompressibility, deployed commitments and collision extraction, Erasure,
  exits/Refutation, designs/Least Owed, and reindexing/Conservation.
- `Log.lean`, `Log/` (Rank 3, Mathlib-free): the append-only log, two-view
  equivocation, gossip, down-linearity necessity, and follow-up calculus/window
  modules.
- `Evidence.lean`, `Evidence/` (Rank 3, Mathlib-free): provenance closures and
  defeasible admission (for follow-up work).
- `Effective.lean`, `Effective/` (Rank 3, imports Mathlib): the computable
  stratum ($\Delta^0_1$), eight-corner completeness on one log, Kleene $\Sigma^0_1$
  coincidence, and the Alexandroff upper-set topology coincidence.
- `Checks.lean`, `Checks/`: build-enforced audit gates pinning flagship
  statements, zero custom axioms, zero trust escapes, Mathlib-free boundaries,
  rank ordering, and the core import closure (`Core/Foundation/`).
- `factoring-trust.pdf`: latest compiled PDF render of Paper 1.
- `docs/paper-1/`: LaTeX source (`lmcs.cls`), TikZ figures, bibliography, and
  `Makefile` for Paper 1.

*(The earlier anonymized CSF 2027 submission snapshot is preserved on the
`csf-2027-submission` git tag.)*

## Building and verifying

### Lean 4 mechanization

Build and run all audit gates with `lake build`, or inside the pinned Nix shell:

```sh
nix-shell lean.nix --run "lake build"
```

The build completes with zero warnings and fails automatically if any project
declaration introduces a custom axiom (beyond Lean's `propext`,
`Classical.choice`, and `Quot.sound`), uses a trust escape (`opaque`, `unsafe`,
`@[extern]`, `@[implemented_by]`), violates rank ordering, or pulls Mathlib
into `Core`, `Log`, or `Evidence`.

### Paper 1 (LaTeX / LMCS)

Build `docs/paper-1/main.pdf` or a self-contained arXiv upload tarball
(`docs/paper-1/arxiv-bundle.tar.gz`):

```sh
nix-shell --run "make -C docs/paper-1"
nix-shell --run "make -C docs/paper-1 arxiv-bundle"
```
