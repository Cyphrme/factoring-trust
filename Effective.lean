import Effective.Computable
import Effective.NonCertifiable
import Effective.Lifting
import Effective.Conservation
import Effective.Connectives
import Effective.Profiles
import Effective.PositionalHonest
import Effective.Necessity
import Effective.NormalForm
import Effective.Pins
import Effective.NoBestRepair
import Effective.Clocks

/-!
# Effective — the computable stratum

The one Mathlib-dependent package: `Effective.Computable` instantiates `Factoring.Stratum`
at Turing-computability, using `Mathlib.Computability.Halting`'s
`Computable`/`ComputablePred`/`Primcodable` vocabulary in place of Lean-internal
`Decidable`, so `Core`'s snapshot and enduring biconditionals hold there as
instances. `Effective.NonCertifiable` exhibits determined claims, one monotone
and one not, whose non-certifiability is proved from the halting problem.
`Effective.Lifting` shows computable certifiability is preserved and reflected by
`Core.Carrying.Image`'s lift, so `NonCertifiable`'s witnesses stay uncertifiable
under every computable injective lift. `Effective.Conservation` shows the
neutral erasure pullback of `Core.Carrying.AtTheLog` preserves and reflects
computable certifiability, the third condition beside determination and
monotonicity. `Effective.Connectives` closes certifiability under `∨` at this
stratum and puts claims on independent halves of a sum alphabet.
`Effective.Profiles` realizes all eight profiles over determination,
certifiability given the context and monotonicity, makes the profile a
minimal sufficient statistic of verification, and proves the connective rule
over profiles optimal and no rule exact. `Effective.PositionalHonest` shows
an honest term's profile never over-claims, for atoms and for every compound
built by `∧`, `∨` and `¬`, and exhibits checked terms no honest term carries.
`Effective.Necessity` shows the model's
three structural parts — growth order, verifier's bound, and context — are
jointly necessary: none can be dropped, and for each of the first two plus one
context shape, dropping it lets some claim the full model leaves to trust read
as fully verified.
-/
