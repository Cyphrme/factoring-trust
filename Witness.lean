import Witness.Generator
import Witness.Cells
import Witness.Grammar
import Witness.Composition

/-!
# Witness — the domain-neutral generator, the cell table, and the query grammar

Mathlib-free. See `Witness.Generator` for the denotation/degeneracy model, the
underdetermination witness, and the byte-input non-vacuity transfer — the T2
(genuineness) cell's witness machinery, reused unchanged across every instance the
verification ceiling is demonstrated over. See `Witness.Cells` for the corrected
cell table: the six inhabited cells' witnesses and the two empty-by-theorem
displays. See `Witness.Grammar` for the query term language `Term`, its
denotation `⟦·⟧` into `Claim`, Row 1's soundness (a `checkedFixed` term's
declared modes are honest), and the `Term`-tag ↔ `Cell` bijection over the same
six rows `Witness.Cells` witnesses. See `Witness.Composition` for whether the
three axes survive `∧`/`∨` composition of claims — closed positively and
unconditionally, contaminated only conditionally at the boundary.
-/
