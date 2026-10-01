import Core.Factoring
import Core.Growth
import Core.Model
import Core.Commitment
import Core.Schemes
import Core.CollisionExtraction
import Core.Corollaries
import Core.Design
import Core.Admission

/-!
# Core — the trichotomy's logical model, Mathlib-free

`Entry` (the abstract entry alphabet) and `Context` (the ambient-context type)
are parameters, not axioms: every declaration that needs them takes them as a
type argument — `{Entry Context : Type}` implicitly on most, explicitly where
inference cannot recover them from the rest of the signature
(`Core/Growth.lean`'s `Record`/`Claim`, for instance) — so `Core` adds
no axiom of its own beyond Lean's built-ins (`propext`, `Classical.choice`,
`Quot.sound`). Where a declaration needs a witness context, it takes
`[Nonempty Context]`, which `Classical.ofNonempty` consumes to produce the
witness (`Factoring.determinedProj`). Where a declaration needs two distinct
contexts, it takes an explicit hypothesis
`hnt : ∃ ξ ξ' : Context, ξ ≠ ξ'`, consumed by
`Factoring.exists_undetermined_claim`, which witnesses that `Determined` is a
genuine restriction rather than vacuous truth, and — by design — by the cell
table's two `¬D` rows (`Monimic.Cells.exists_undetermined_monotone`,
`Monimic.Cells.authoredAbsentClaim_not_determined`), which are that same
witness shape carried into the table. The same separating-pair shape recurs
wherever a construction needs a genuinely distinguishing context pair rather
than being unique to these three sites — `Monimic.Composition`'s
non-degenerate contamination witnesses and `Monimic.Grammar`'s row
2/5/nominative witnesses among them. Kernel-checked
instances (`Context := Bool` and others) discharge these hypotheses concretely.

## Module map, in reading order
* `Core.Factoring` — the model stated once: records with a reflexive growth
  relation, a commitment whose extension proof is sound and complete for it, a
  stratum, and the scheme (`Scheme`), with soundness along a relation a
  predicate on it; the gate (`Certifiable.determined`), the characterization (`characterization`) and
  its snapshot leg (`snapshot`) proved once over them, certifiability at the
  oracle (`oracle_certifiable_iff`), and the uniqueness of the factoring
  (`unique_fibred`).
* `Core.Growth` — the monimograph class: records as lists of entries, growth
  that erases nothing (`ErasesNothing`), characterized by Erasure
  (`presence_endures_iff_erases_nothing`), with inclusion as an instance.
* `Core.Model` — the list model under prefix growth: `⊑`, `prefixGrowth`, the
  determined projection, and the record-side forms of determination and
  monotonicity, `determined_iff_factors` and `monotone_iff_projUpClosed`.
* `Core.Commitment` — binding forced at prefix growth
  (`prefix_commitment_binds`), the identity commitment as non-vacuity witness,
  and incompressibility (`commitment_codomain_embeds_record`).
* `Core.Schemes` — the snapshot and enduring constructions as schemes at the
  oracle, over any growth, and the existence of a sound scheme read as
  `Verifiable` (`enduringSound_iff_verifiable`, `snapshotSound_iff_verifiable`).
* `Core.CollisionExtraction` — the collision-extraction reduction, the commitment it
  constructs from a collision-resistance hypothesis, and the compressing digest that
  shows what the reduction reaches and `Commitment` cannot.
* `Core.Corollaries` — the oracle forms (`characterization_oracle`,
  `snapshot_oracle`), EALM (`endurance_iff_monotone`), the determination gate, the
  EON trilemma, the cures (`existsEntry_monotone`, `asOf_enduring`), and the order
  of failure (`failureMode`).
* `Core.Design` — what the record carries: determination and certifiability under a
  design, the trust a claim owes (`Owes`), and the least design over a domain's
  recordable facts (`record_all_least_owed`).
* `Core.Admission` — the law of unenforced invariants: left unchecked, a claim
  that holds is kept exactly when it is monotone; checked once at admission by
  a certifier — an exact admission check, the same data as a certifiable claim
  (`enforceable_iff_certifiable`) — it is kept exactly when it is also
  certifiable (`writeOnce_iff`).
-/
