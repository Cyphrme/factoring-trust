import Effective.Computable
import Effective.NonCertifiable
import Effective.Lifting
import Effective.Conservation
import Effective.Connectives
import Effective.Profiles
import Effective.Language
import Effective.Necessity
import Effective.NormalForm
import Effective.Pins
import Effective.NoBestRepair
import Effective.Adequacy
import Effective.Release

/-!
# Part 8: the computable stratum

The parts before this one state the model at any stratum, a class of
verifier predicates closed under the operations the proofs use. This part
reads it at Turing computability, the one Mathlib-dependent library:
`Effective.Computable` instantiates `Factoring.Stratum` with
`Mathlib.Computability.Halting`'s `Computable`, `ComputablePred` and
`Primcodable` vocabulary, so `Core`'s snapshot and enduring biconditionals
hold there as instances (`Effective.characterization`, over a commitment).

**What this part takes as given, forces and absorbs.** It forces no
component and absorbs none. It takes as given one value of a free setting,
the stratum: the computable one, over alphabets with a computable coding.
Everything else is parts 1 to 7, read there.

At this stratum certifiability is a real restriction, and its failure is
the voucher's:

* **Claims no checker certifies** (`Effective.NonCertifiable`): determined
  claims, one monotone and one not, whose non-certifiability is the halting
  problem.
* **Certifiability survives a change of record** (`Effective.Lifting`,
  `Effective.Conservation`): computable lifts and the neutral erasure
  pullback preserve and reflect it.
* **The cube** (`Effective.Connectives`, `Effective.Profiles`): all eight
  profiles occur, so the verdict vectors are exactly the local vectors,
  completeness as the image of the representation (`completeness`); the
  profile is a minimal sufficient statistic of verification, the lines of
  the representation theorem are the complete theory of a claim's verdicts
  (`verdicts_complete`), each parameter moves a verdict
  (`each_parameter_moves`), and the connective rule over profiles is optimal
  with no rule exact.
* **A language of the stratum** (`Effective.Language`): a deep-embedded
  language of folds and tests, whose atoms earn certifiability by form, and
  the running examples written in it with their calculated types; and a
  complete language, whose tests are programs run for as many steps as a
  certificate gives, at which every claim has an exactly typed presentation,
  so the terms typed full are exactly the monotone claims certifiable from
  the record, and at a computed, decided commitment the enduring ones
  (`class_equation`, `class_equation_verifiable`), and a sound closing check
  on the calculated type passes only full (`owesNothing_forced`).
* **Necessity** (`Effective.Necessity`): growth order, the verifier's bound
  and the context are jointly necessary parts of the model.
* **The normal form** (`Effective.NormalForm`): a claim is certifiable from
  the record and monotone exactly when it is a union of anchors certifiable
  from the record, at the log and at the evidence record.
* **The voucher's repair** (`Effective.Pins`): the record pin repairs
  certifiability anchor by anchor and not uniformly, and certifiability has
  no best repair from either side (`Effective.NoBestRepair`).
* **Certifiable claims are not closed under countable intersection**
  (`Effective.NoBestRepair.iInter_member_not_certifiable`), as monotone
  claims are under every intersection.
* **The release instance** (`Effective.Release`): a closure whose payloads
  are terms of the calculus; Lemma L, typed full, stands on its seeds and
  is enduring, and a release whose test run reads the context stands
  on its seeds at no evidence record.
-/
