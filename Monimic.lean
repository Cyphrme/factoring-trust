import Monimic.Cells
import Monimic.Grammar
import Monimic.Positional
import Monimic.PositionalBoundary
import Monimic.PositionalGrammar

/-!
# Monimic — the query grammar over the log

Mathlib-free. `Monimic.Grammar` folds a fixed window of the record
(`rangeFold`), and `Monimic.Positional` widens the fold to summaries typed by
their window's endpoints, with the boundary theorem in
`Monimic.PositionalBoundary`. `Monimic.PositionalGrammar` is the query term
language over positional summaries: each term's kind declares a profile over
determination, certifiability given the context and monotonicity
(`PositionalTerm.profile`), and the terms cover every local positional
homomorphism's window claim. `Monimic.Cells` holds witness claims at the log:
an undetermined monotone claim, and one neither determined nor monotone.
-/
