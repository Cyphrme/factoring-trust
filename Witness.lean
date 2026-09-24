import Witness.Generator
import Witness.Cells
import Witness.Grammar
import Witness.Composition
import Witness.Connectives
import Witness.Coverage
import Witness.Positional
import Witness.PositionalBoundary
import Witness.PositionalGrammar

/-!
# Witness — the domain-neutral generator, the cell table, and the query grammar

Mathlib-free. See `Witness.Generator` for the denotation/degeneracy model, the
underdetermination witness, and the byte-input non-vacuity transfer: generator
degeneracy is the cited certifiability failure of `Witness.Cells` rows 4 and 6,
and `genuineness_underdetermined` shows the output alone does not settle whether
a generator is genuine. See `Witness.Cells` for the corrected
cell table: the six inhabited cells' witnesses and the two empty-by-theorem
displays. See `Witness.Grammar` for the query term language `Term`, its
denotation `⟦·⟧` into `Claim`, Row 1's soundness (a `checkedFixed` term's
declared modes are honest), and the `Term`-tag ↔ `Cell` bijection over the same
six rows `Witness.Cells` witnesses. See `Witness.Composition` for whether the
three axes survive `∧`/`∨` composition of claims — closed positively and
unconditionally, contaminated only conditionally at the boundary. See
`Witness.Connectives` for the cell of a compound claim: one rule from the
parts' cells (the meet for `∧`/`∨`, determination alone for `¬`) that never
over-claims at every stratum closed under the connective (`∧` under `Stratum.Closed`,
`∨` under the added `CertifiableOr`; `¬` needs nothing), and the proof that no rule from the parts' cells is exact. See
`Witness.Coverage` for adequacy's backward generative leg stated against an
independently-specified target class (list homomorphisms, by the `++` equation)
rather than `Term`'s own constructor shape, with a genuine (non-definitional)
reconstruction proof.
-/
