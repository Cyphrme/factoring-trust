import Effective.Trichotomy
import Effective.Cells
import Effective.NonCertifiable
import Effective.Lifting
import Effective.HonestGrammar
import Effective.Composition
import Effective.Necessity

/-!
# Effective — the computable stratum

The one Mathlib-dependent package: `Effective.Trichotomy` mirrors `Core`'s snapshot
and endurance characterizations at Turing-computability, using
`Mathlib.Computability.Halting`'s `Computable`/`ComputablePred`/`Primcodable`
vocabulary in place of Lean-internal `Decidable`. `Effective.Cells` annotates the
cell table's (`Witness.Cells`) fibered rows with `ComputablePred` witnesses, and
`Effective.NonCertifiable` inhabits the two certifiability-failure rows with
`Claim`-typed witnesses whose non-certifiability is proved from the halting problem.
`Effective.Lifting` shows computable certifiability is preserved and reflected by
`Transport.Lifting`'s lift, so `NonCertifiable`'s witnesses stay uncertifiable
under every computable injective lift. `Effective.Necessity` shows the model's
three structural parts — growth order, verifier's bound, and context — are each
jointly necessary: dropping any one lets some claim the full model leaves to
trust read as fully verified.
-/
