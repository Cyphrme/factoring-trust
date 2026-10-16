# Factoring Trust

**An Exact Representation of Verification**

Trust is the complement of verifiability, and given the two grants the model
stands on, a commitment map cohesive along the reach, and a verifier that is
the one specified, that complement *factors*. Verification fails for exactly three reasons: the
fact is not determined by the record, it is not certifiable given the context
at the verifier's power, or it does not stay true as the record grows. Each
failure names the trust owed, whom you must trust and what the repair costs,
and the "exactly" is a machine-checked biconditional, the characterization,
not a taxonomy.

This repository is the canonical, self-contained home of that result: the Lean
artifact and the paper, built to be reviewed as one small whole.

`factoring-trust.pdf` is the paper as submitted to CSF 2027, anonymized for
double-blind review and rendered from commit c05eca7.

## Reading and building

The development is one object studied at four ranks. `Checks.lean` opens with the
reading order, the names the paper uses with the Lean each one names, and the
laws, and pins every flagship theorem by its statement and its axiom
footprint. Build with `lake build`, or from the Lean shell with
`nix-shell lean.nix --run "lake build"`. The build is clean with zero
warnings, and it fails if any project declaration depends on an axiom beyond
Lean's own three.

> Status: the paper (`docs/paper/`) is part of the repository; its reviewer's
> guide and the paper's self-grading (`Evidence/SelfInstance.lean`) are
> generated from the paper's claim markers and the Lean, and checked against
> them (`python3 docs/paper/tools/make_appendices.py --check`). See
> `AGENTS.md` for the project boundary.
