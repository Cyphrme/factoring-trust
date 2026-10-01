import Core.Verification.Model
import Core.Verification.Characterization
import Core.Verification.AtTheLog
import Core.Parameters.Signature
import Core.Parameters.Commitment
import Core.Parameters.Erasure
import Core.Parameters.AtTheLog
import Core.Growth
import Core.Design

/-!
# Core — the model and its general results, Mathlib-free

`Core` states the problem once, over any record type, context type, growth
relation and stratum, and proves what holds there. Each part closes with its
running example, the log, in a module of its own named `AtTheLog`; nothing
else in `Core` mentions the log's growth. The development declares no axiom:
the record and context types are parameters, and a declaration that needs a
witness context takes `[Nonempty Context]`, one that needs two distinct
contexts an explicit separating pair `hnt : ∃ ξ ξ' : Context, ξ ≠ ξ'`.

## Module map, in reading order

Part 1, when a claim can be verified for good:
* `Core.Verification.Model` — the model: records with a reflexive growth
  relation, a commitment to it, a stratum, a claim; the three conditions
  (`Determined`, `Certifiable`, `Monotone`) and certifiability given the
  context; the scheme (`Scheme`), its soundness along a relation, and
  `Verifiable`; the index of the three conditions (`Factor`) and the cube of
  profiles (`Profile`).
* `Core.Verification.Characterization` — the gate (`Certifiable.determined`),
  the collapse (`Verifiable.collapse`) and its three readings, Admission
  (`writeOnce_iff`), the characterization (`characterization`) and its
  snapshot leg (`snapshot`), certifiability at the oracle
  (`oracle_certifiable_iff`), the uniqueness of the factoring
  (`unique_fibred`), and the order of failure (`failureMode`).
* `Core.Verification.AtTheLog` — the log, and the running examples under the
  names the development cites (`present`, `contextClaim`, `absenceClaim`,
  `isTip`, `happened`).

Part 2, why the model is what it is:
* `Core.Parameters.Signature` — the component table: each component of the
  model forced, absorbed, a setting, a clause of the problem, or one of the
  three regularity hypotheses, named there once.
* `Core.Parameters.Commitment` — the commitment's kernel (`ker_nbhd`,
  `Commitment.ker'`), binding where growth is antisymmetric and from uniform
  soundness (`binding_forced_of_uniform_soundness`), what erasing growth costs
  (`snapshot_needs_binding`), and collision extraction.
* `Core.Parameters.Erasure` — growth that erases nothing (`ErasesNothing`),
  characterized by Erasure (`presence_endures_iff_erases_nothing`), with
  inclusion and overwriting as its two sides.
* `Core.Parameters.AtTheLog` — binding at the log (`prefix_commitment_binds`)
  and incompressibility.

The modules not yet reorganized into parts:
* `Core.Growth` — Refutation over any growth that erases nothing.
* `Core.Design` — what the record carries: determination and certifiability
  under a design, the trust a claim owes (`Owes`), and the least design over a
  domain's recordable facts (`record_all_least_owed`).

The log's results at the oracle stratum are in the `Log` library
(`Log.ListModel`).
-/
