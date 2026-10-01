import Log.ListModel
import Log.Fold
import Log.Witnesses
import Log.QueryProof
import Log.Window
import Log.Positional
import Log.PositionalBoundary
import Log.PositionalWindow
import Log.Consistency
import Log.PositionalGrammar
import Log.Width
import Log.OffImage

/-!
# Log — the log as an instance of the model

The log is a record of entries growing by appending. `Core` defines it as
the running example of part 1 (`Core.Verification.AtTheLog`); this library
reads the general results there, and holds the monimic calculus: the query
terms over folds of the record, their typing over the cube of profiles, and
the boundary theorem.

## Module map
* `Log.ListModel` — the characterization and its snapshot leg at the oracle,
  the impossibility corners and the cures at the log, the identity
  commitment and the decision procedure for the prefix order.
* `Log.Fold` — the fold monoid, the fold over the record and over a window.
* `Log.Witnesses` — witness claims for the undetermined profiles.
* `Log.QueryProof` — the prefix-range query and its refutation and currency
  instances.
* `Log.Window` — the bounded window scheme over block summaries.
* `Log.Positional` — summaries typed by their window's endpoints.
* `Log.PositionalBoundary` — the boundary theorem.
* `Log.PositionalWindow` — the bounded positional window scheme.
* `Log.Consistency` — the Certificate-Transparency-style consistency claim.
* `Log.PositionalGrammar` — the query terms.
* `Log.Width` — opening certificates, and the width of a claim.
* `Log.OffImage` — the bounded window scheme is not image-sound.
-/
