import Monimic.Cells
import Monimic.Grammar
import Monimic.Composition
import Monimic.Connectives
import Monimic.Positional
import Monimic.PositionalBoundary
import Monimic.PositionalGrammar

/-!
# Monimic — the cell table and the query grammar

Mathlib-free. See `Monimic.Cells` for the corrected
cell table: the six inhabited cells' witnesses and the two empty-by-theorem
displays. See `Monimic.Grammar` for the query term language `Term`, its
denotation `⟦·⟧` into `Claim`, Row 1's soundness (a `checkedFixed` term's
declared modes are honest), and the `Term`-tag ↔ `Cell` bijection over the same
six rows `Monimic.Cells` witnesses. See `Monimic.Composition` for Row 1's
closure under `∧`/`∨` at the oracle; the connectives themselves, their
positive closure and contamination are in `Core.Operations`. See
`Monimic.Connectives` for the cell of a compound claim: one rule from the
parts' cells (the meet for `∧`/`∨`, determination alone for `¬`) that never
over-claims at every stratum closed under the connective (`∧` under `Stratum.Closed`,
`∨` under the added `Factoring.CertifiableOr`; `¬` needs nothing), and the proof that no rule from the parts' cells is exact. See
`Monimic.PositionalGrammar.coverage_flat` for adequacy's backward generative leg
stated against an independently-specified target class (list homomorphisms,
`Monimic.Positional.IsListHom`) rather than `Term`'s own constructor shape.
-/
