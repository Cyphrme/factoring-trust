# Factoring Trust

**An Exact, Mechanized Characterization of Enduring Claims**

Trust is the complement of verifiability, and given the two grants the model
stands on, a commitment whose extension check is sound and a verifier that is
the one specified, that complement *factors*. Verification fails for exactly three reasons: the
fact is not determined by the record, it is not certifiable from the record
at the verifier's power, or it does not stay true as the record grows. Each
failure names the trust owed, whom you must trust and what the repair costs,
and the "exactly" is a machine-checked biconditional, the characterization,
not a taxonomy.

This repository is the canonical, self-contained home of that result: the Lean
artifact and the paper, built to be reviewed as one small whole.

## Reading and building

The development is one argument in eight parts. `Checks.lean` opens with the
reading order, the names the paper uses with the Lean each one names, and the
laws, and pins every flagship theorem by its statement and its axiom
footprint. Build with `lake build`, or from the Lean shell with
`nix-shell lean.nix --run "lake build"`. The build is clean with zero
warnings, and it fails if any project declaration depends on an axiom beyond
Lean's own three.

> Status: the `rc3` tag marks the release candidate of the Lean model; the
> earlier `rc1` and `rc2` tags remain as history. `docs/paper/` is a
> work-in-progress draft, not part of the release. See `AGENTS.md` for the
> project boundary.
