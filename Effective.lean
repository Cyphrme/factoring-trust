import Effective.Computable
import Effective.Cells
import Effective.NonCertifiable
import Effective.Lifting
import Effective.Conservation
import Effective.HonestGrammar
import Effective.PositionalHonest
import Effective.Composition
import Effective.Connectives
import Effective.Necessity
import Effective.Profiles

/-!
# Effective — the computable stratum

The one Mathlib-dependent package: `Effective.Computable` instantiates `Factoring.Stratum`
at Turing-computability, using `Mathlib.Computability.Halting`'s
`Computable`/`ComputablePred`/`Primcodable` vocabulary in place of Lean-internal
`Decidable`, so `Core`'s snapshot and enduring biconditionals hold there as
instances. `Effective.Cells` annotates the
cell table's (`Monimic.Cells`) fibered rows with `ComputablePred` witnesses and
proves the table as one theorem, eight bit triples of which exactly the six
rows are realized (`cells_realized`), and
`Effective.NonCertifiable` inhabits the two certifiability-failure rows with
`Claim`-typed witnesses whose non-certifiability is proved from the halting problem.
`Effective.Lifting` shows computable certifiability is preserved and reflected by
`Core.Carrying.Image`'s lift, so `NonCertifiable`'s witnesses stay uncertifiable
under every computable injective lift. `Effective.Conservation` shows the
neutral erasure pullback of `Core.Carrying.AtTheLog` preserves and reflects
computable certifiability, the third condition beside determination and
monotonicity. `Effective.HonestGrammar` and
`Effective.PositionalHonest` show a checked term (`HonestTerm`,
`HonestPositionalTerm`) carries a computable certifiability proof, and
exhibit checked tags over checker-less claims that no such term carries,
over the flat and the positional term grammars. `Effective.Connectives`
extends that honesty to every compound built by `∧`, `∨` and `¬`, each tagged
by the rule from its parts' cells, and proves the rule optimal at this
stratum. `Effective.Necessity` shows the model's
three structural parts — growth order, verifier's bound, and context — are
jointly necessary: none can be dropped, and for each of the first two plus one
context shape, dropping it lets some claim the full model leaves to trust read
as fully verified.
-/
