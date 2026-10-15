import Effective.Computable
import Effective.NonCertifiable
import Effective.Necessity
import Effective.Lifting
import Effective.Conservation
import Effective.Connectives
import Effective.Profiles
import Effective.Language
import Effective.NormalForm
import Effective.Pins
import Effective.NoBestRepair
import Effective.Adequacy
import Effective.Release

/-!
# Effective — the computable stratum

**Rank: structures (3).** The foundation states the model at any stratum, a
class of verifier predicates closed under the operations the proofs use; the
given asks what the commitment function and the growth must be; the maps
transport the three conditions along the formers, the design, reindexing
and the lift. This library reads all three at Turing computability, the one
Mathlib-dependent library, and contributes only what no lower rank gives.
`Effective.Computable` instantiates `Factoring.Stratum` with
`Mathlib.Computability.Halting`'s `Computable`, `ComputablePred` and
`Primcodable` vocabulary, so the foundation's biconditionals hold there as
instances (`Effective.characterization`, over a commitment).

**What this library takes as given, forces and absorbs.** It forces no
component and absorbs none. It takes as given one value of a parameter,
the power, the stratum: the computable one, over alphabets with a computable
coding.
Everything else is the lower ranks, read there.

At this stratum certifiability is a real restriction, and its failure is
the voucher's. The modules, by what each contributes:

* **The stratum and its instances** (`Effective.Computable`): the stratum,
  its closure, the characterization and the certifiability trilemma read
  there, and the identity commitment's functions and checks.
* **The image of the representation, realized** (`Effective.Profiles`):
  all eight profiles occur, so the verdict vectors are exactly the local
  vectors, completeness as the image of the representation (`completeness`);
  the profile is a minimal sufficient statistic of verification, the lines
  of the representation theorem are the complete theory of a claim's
  verdicts (`verdicts_complete`), each parameter moves a verdict
  (`each_parameter_moves`), and the formers' laws are exact as their images
  (`and_realized_iff`, `or_realized_iff`, `once_realized_iff`,
  `not_realized_iff`) while no rule from the parts' profiles is exact
  (`no_exact_profile_rule`).
* **The maps' premises, discharged** (`Effective.Connectives`): checkers
  combine under `∨`, the premise of the connective rule beyond a closed
  stratum.
* **The maps' laws, realized** (`Effective.Conservation`,
  `Effective.Lifting`): Conservation's certifiability clause under the
  erasure pullback, and Image under computable lifts, which preserve and
  reflect certifiability, with the necessity half that a claim no checker
  certifies stays so under every computable injective lift.
* **Witnesses on which the conditions part** (`Effective.NonCertifiable`):
  determined claims, one monotone and one not, whose non-certifiability is
  the halting problem, with the Gödel-shaped limit of any computable proof
  system (`no_sound_complete_prover`).
* **No structural part can be dropped** (`Effective.Necessity`): dropping
  the growth, the verifier's bound or the context makes some claim read as
  verified that the full model leaves to a watcher, a voucher or a witness,
  at any nonempty context or any context with two values.
* **The calculus's image** (`Effective.Language`): a deep-embedded language
  of folds and tests, whose atoms earn certifiability given the context by
  form, and a complete language, whose tests are programs run for as many
  steps as a certificate gives, at which every claim has an exactly typed
  presentation, so the terms typed full are exactly the claims certifiable
  from the record and monotone, and at a computed, decided commitment the
  enduring ones (`class_equation`, `class_equation_verifiable`); the typing
  is forced (`typing_least`, `atom_form_best`), and a sound closing check on
  the calculated type passes only full (`owesNothing_forced`).
* **Readings at the stratum** (`Effective.NormalForm`, `Effective.Adequacy`):
  a claim is certifiable from the record and monotone exactly when it is ◆
  of a claim certifiable from the record, at the log and at the evidence
  record; and an enduring determined claim is one whose context slices are
  open in the upper-set topology.
* **The voucher's repair** (`Effective.Pins`, `Effective.NoBestRepair`): the
  record pin repairs certifiability anchor by anchor and not uniformly, and
  certifiability has no best repair from either side, as a theorem
  about the stratum. Certifiable claims are not closed under countable
  intersection (`Effective.NoBestRepair.iInter_member_not_certifiable`), as
  monotone claims are under every intersection.
* **The release instance** (`Effective.Release`): a closure whose payloads
  are terms of the calculus; Lemma L, typed full, stands on its seeds and
  is enduring, and a release whose test run reads the context stands
  on its seeds at no evidence record.
-/
