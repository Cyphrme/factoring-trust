import Instance.Identity
import Instance.SuretyLite
import Instance.QueryProof
import Instance.Trace
import Instance.Window
import Instance.PositionalWindow
import Instance.Consistency
import Instance.OffImage
import Instance.Grades
import Instance.SelfInstance

/-!
# Instance — the three generality witnesses over Core (two, over the neutral ceiling)

Mathlib-free (imports `Core`/`Ceiling`/`Transport` only, transitively — a
TCB line the paper states): `Instance.Identity` and `Instance.SuretyLite`
instantiate `Ceiling`'s domain-neutral verification ceiling over two
genuinely disjoint domains, chosen to exercise complementary cells of the
trichotomy rather than the same one twice. Identity inhabits the
determination failure (binding) and the monotonicity failure (freshness,
split view); surety-lite inhabits the determination failure (genuineness).
Neither inhabits the certifiability failure: its mechanized witnesses are
`Effective.NonCertifiable`'s divergence claims, and generator degeneracy,
cited and not modelled, is its cited one. `Witness.Cells`' cell table is the
map. `Instance.QueryProof` sits beside
them, over `Core` alone (no `Ceiling`): the query-proof scheme class
(prefix-range folds) rather than a claim about authorship or
well-formedness, plus its own Row-3 (currency) witness.

## Module map

* `Instance.Identity` — the hash-chain identity instance: `KeyEvent`, the
  chain and its dependency-closure/trust-bound theorems, the identity
  ceiling, and the split-view (equivocation) exhibit.
* `Instance.SuretyLite` — the light source-establishment instance: the
  three-field `LitePayload` guard and the surety ceiling.
* `Instance.QueryProof` — the prefix-range fold instance: the
  list-homomorphic fold, its dyadic block-summary scheme (sound under an
  explicit opening hypothesis `H`, certificate length `≤ Nat.log2 b + 1`),
  and the `isTip` currency witness.
* `Instance.Trace` — one concrete eight-member closure over `Ceiling`,
  traced admission by admission: the computed source of the paper's
  interval figure, with the floor and ceiling snapshots kernel-checked.
* `Instance.OffImage` — the bounded window scheme is not image-sound: an
  opener meeting its soundness and completeness hypotheses accepts at a
  digest no record produces.
* `Instance.Grades` — the reviewer's guide's grades read as the standing
  calculus judging the paper: the paper one derived node over its claims,
  each claim's node and evidence fixed by its grade, and two admission
  policies, machine-only and reader-admitting.
* `Instance.SelfInstance` — generated from the paper's claim markers by
  `docs/paper/tools/make_appendices.py`: every claim's grade is
  `Ceiling.classify`'s verdict on it, under both policies, by kernel
  evaluation.
-/
