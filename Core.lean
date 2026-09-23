import Core.Model
import Core.Axes
import Core.Commitment
import Core.Schemes
import Core.Snapshot
import Core.Endurance
import Core.Stratum
import Core.CollisionExtraction
import Core.Corollaries
import Core.Factorization
import Core.Growth

/-!
# Core — the trichotomy's logical model, Mathlib-free

`Entry` (the abstract entry alphabet) and `Context` (the ambient-context type)
are parameters, not axioms: every declaration that needs them takes them as a
type argument — `{Entry Context : Type}` implicitly on most, explicitly where
inference cannot recover them from the rest of the signature
(`Core/Model.lean`'s `Record`/`World`/`Claim`, for instance) — so `Core` adds
no axiom of its own beyond Lean's built-ins (`propext`, `Classical.choice`,
`Quot.sound`). Where a declaration needs a witness context, it takes
`[Nonempty Context]`, which `Classical.ofNonempty` consumes to produce the
witness (`Core.Axes.determinedProj`). Where a declaration needs two distinct
contexts, it takes an explicit hypothesis
`hnt : ∃ ξ ξ' : Context, ξ ≠ ξ'`, consumed by
`Core.Axes.exists_undetermined_claim`, which witnesses that `Determined` is a
genuine restriction rather than vacuous truth, and — by design — by the cell
table's two `¬D` rows (`Witness.Cells.exists_undetermined_monotone`,
`Witness.Cells.authoredAbsentClaim_not_determined`), which are that same
witness shape carried into the table. The same separating-pair shape recurs
wherever a construction needs a genuinely distinguishing context pair rather
than being unique to these three sites — `Witness.Composition`'s
non-degenerate contamination witnesses, `Witness.Grammar`'s row 2/5/nominative
witnesses, and `Ceiling.Junction.ceiling_nonvacuous` among them. Kernel-checked
instances (`Context := Bool` and others) discharge these hypotheses concretely.

## Module map
* `Core.Model` — records, the extension order `⊑`, worlds, claims.
* `Core.Axes` — record-determined, monotone, and the non-vacuity of `Determined`.
* `Core.Commitment` — the abstract commitment scheme, its non-vacuity witnesses, and
  its incompressibility (`no_commitment_over_bool`).
* `Core.Schemes` — the verification scheme, snapshot/enduring soundness.
* `Core.Snapshot` — the snapshot characterization (`snapshot_characterization`).
* `Core.Endurance` — EALM (`endurance_iff_monotone`).
* `Core.Stratum` — the trichotomy at any stratum closed under reindexing, `∧`,
  composition, projections, and pairing (`trichotomy_at`), with the oracle stratum as
  an instance; determination and monotonicity are necessary with no closure at all
  (`determined_monotone_of_enduringAt`).
* `Core.CollisionExtraction` — the collision-extraction reduction, which
  `Core.Snapshot` proves snapshot soundness through, the commitment it constructs from
  a collision-resistance hypothesis, and the compressing digest that shows what the
  reduction reaches and `Commitment` cannot.
* `Core.Corollaries` — the determination gate, oracle-stratum packagings, and the EON
  trilemma (`eon_trilemma_impossibility`).
* `Core.Factorization` — the record-side forms `determined_iff_factors` and
  `monotone_iff_projUpClosed` the factorization display assembles.
* `Core.Growth` — the endurance biconditional over an arbitrary *reflexive* relation
  (`endurance_iff_monotone_over`), with list-prefix and element-inclusion as two
  instances. Append-onlyness is not load-bearing in the central result: transitivity
  and antisymmetry of `⊑` are never reached for, because `Monotone` is applied twice
  rather than the order composed once.
-/
