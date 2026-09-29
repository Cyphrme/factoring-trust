import Core.Factoring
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
import Core.Design
import Core.Admission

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
* `Core.Factoring` — the model stated once: records with a reflexive growth relation,
  a commitment whose extension proof is sound and complete for it, a stratum; the
  gate (`Certifiable.determined`), the trichotomy (`trichotomy`) and its snapshot leg
  (`snapshot`) proved once over them, and the uniqueness of the factoring
  (`unique_fibred`). Namespace `Factoring`, beside `EonEalm.Stratum`.
* `Core.Model` — records, the extension order `⊑`, the prefix growth, worlds, claims.
* `Core.Axes` — record-determined, monotone, and the non-vacuity of `Determined`.
* `Core.Commitment` — the abstract commitment scheme, its reading as a commitment to
  the prefix growth, its non-vacuity witnesses, and its incompressibility
  (`no_commitment_over_bool`).
* `Core.Schemes` — the verification scheme, snapshot/enduring soundness.
* `Core.Stratum` — the list model at any closed stratum: `trichotomy_at` and
  `snapshot_at` as instances of `Core.Factoring`, record-only certifiability as
  certifiability of the determined projection (`certifiable_iff_proj`), and the
  oracle stratum's packaging (`trichotomy_ALL_iff`); determination and monotonicity
  are necessary with no closure at all (`determined_monotone_of_enduringAt`).
* `Core.Snapshot` — the snapshot characterization (`snapshot_characterization`).
* `Core.Endurance` — EALM (`endurance_iff_monotone`).
* `Core.CollisionExtraction` — the collision-extraction reduction, the commitment it
  constructs from a collision-resistance hypothesis, and the compressing digest that
  shows what the reduction reaches and `Commitment` cannot.
* `Core.Corollaries` — the determination gate, oracle-stratum packagings, and the EON
  trilemma (`eon_trilemma_impossibility`).
* `Core.Factorization` — the record-side forms `determined_iff_factors` and
  `monotone_iff_projUpClosed` the factorization display assembles.
* `Core.Growth` — the list model over an arbitrary reflexive growth relation
  (`endurance_iff_monotone_over`), with element inclusion as a second instance, and
  the erasure lemma (`presence_endures_iff_erases_nothing`).
* `Core.Design` — what the record carries: determination and certifiability under a
  design, the trust a claim owes (`Owes`), and the least design over a domain's
  recordable facts (`record_all_least_owed`).
* `Core.Admission` — the law of unenforced invariants: left unchecked, a claim
  that holds is kept exactly when it is monotone; checked once at admission by
  a certifier — an exact admission check, the same data as a certifiable claim
  (`enforceable_iff_certifiable`) — it is kept exactly when it is also
  certifiable (`writeOnce_iff`). Namespace `Factoring`, beside `Core.Factoring`.
-/
