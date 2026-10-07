import Log.ListModel
import Log.Fold
import Log.Witnesses
import Log.QueryProof
import Log.Window
import Log.Positional
import Log.CompactRange
import Log.PositionalBoundary
import Log.PositionalWindow
import Log.BoundaryIff
import Log.Consistency
import Log.Calculus
import Log.Width
import Log.OffImage

/-!
# Part 6: the log, and the claims with small certificates

The log is a record of entries growing by appending. `Core` defines it as
the running example of part 1 (`Core.Verification.AtTheLog`); this part reads
the general results there, and asks which claims about a log a verifier can
check from a certificate that stays small as the log grows.

**What this part takes as given, forces and absorbs.** It chooses one value
of the record and growth settings: the record is a list of entries and grows
by appending (`Factoring.prefixGrowth`). At that value it forces binding
(`Factoring.prefix_commitment_binds`), erasing nothing
(`Factoring.prefix_erases_nothing`), and, by Boundary, the shape of any
sound, complete, non-over-revealing window scheme's summaries
(`Log.PositionalBoundary.representation`). Its schemes take hypotheses of
their own: the opener's soundness (`OpeningSound`) and the finalizer's
non-over-revealing conditions (`NonOverRevealing`, `UnitNonOverRevealing`,
`RootInjective`), with `PeakBinding` and `RootBinding`, are binding read
locally, at the root or at the summary, which the artifact assumes and does
not construct; the opener's completeness on aligned blocks
(`OpeningCompleteOn`) is what a hashed tree opens, and `Size` a choice of
unit, both scope. Everything else is parts 1 to 5, read there.

## The monimic calculus

The monimic calculus is the calculated typing of `Core.Owed.Calculus` at
the log's fold host (`Log.Calculus`). An atom folds a window of the record
through a monoid and tests the summary, and its profile is read off its
form: determination from the test's signature, certifiability given the
context from being written in the stratum's language, monotonicity from a
fixed window. A term is built from atoms by ∧, ∨ and ◆, and typed by the
meet and by ◆'s rule. The typing is sound with no premise on the term
(`Factoring.Term.sound`), ◆'s rule is the best sound rule
(`Factoring.once_rule_best`), and it is incomplete, since no rule over
profiles is exact (`Factoring.no_exact_rule`): a compound may be typed below
its claim's profile. No claim is lost: given a language complete for the
stratum, every claim has a presentation typed exactly
(`Log.Calculus.exact_presentation`), and a full type is verification for
good (`Log.Calculus.full_endures`). At a closed stratum whose growth
closure is certifiable, a claim that holds for good is ◆ of a certifiable
claim (`Factoring.cert_mono_eq_once`), so presence anywhere in
the record is typed to hold for good by being written as ◆ of the last
entry (`Log.Calculus.exists_is_once_last`). The calculus is bounded by the
boundary theorem: any sound, complete, non-over-revealing window scheme's
query is a finalized positional fold
(`Log.PositionalBoundary.representation`).

## Small certificates: a genus

The claims with small certificates are a genus with two known
constructions, which overlap:

* positional folds (`Log.Positional`), whose summaries are typed by their
  window's endpoints, with flat folds as their position-blind case
  (`Log.PositionalBoundary.representation_flat`); peak count separates the
  two (`Log.PositionalBoundary.peak_count_not_flat`);
* bounded-width certificates (`Log.Width`), which open at most `k`
  positions.

Neither contains the other: two-point equality has width 2
(`Log.Width.twoPointEq_width`) and is not a fold, and the count over a window
is a fold of unbounded width. Those last two facts are cited, not mechanized
(`Log.Width`'s module doc).

## Module map
* `Log.ListModel` — the characterization and its snapshot leg at the oracle,
  the pick-two impossibilities and the repairs at the log, the identity
  commitment and the decision procedure for the prefix order.
* `Log.Fold` — the fold monoid, the fold over the record and over a window.
* `Log.Witnesses` — witness claims for the undetermined profiles.
* `Log.QueryProof` — the prefix-range query and its refutation and currency
  instances.
* `Log.Window` — the bounded window scheme's block arithmetic: blocks,
  covers, and the binary cover.
* `Log.Positional` — summaries typed by their window's endpoints.
* `Log.CompactRange` — the compact range, a positional monoid whose summary
  is logarithmic in its window.
* `Log.PositionalBoundary` — the boundary theorem.
* `Log.PositionalWindow` — the bounded positional window scheme.
* `Log.BoundaryIff` — the boundary, as a characterization: a window query's
  answers compose exactly when it has a sound, complete, non-over-revealing
  recombining scheme.
* `Log.Consistency` — the Certificate-Transparency-style consistency claim.
* `Log.Calculus` — the log's fold host: atoms, the language of the stratum,
  and what the form earns.
* `Log.Width` — opening certificates, and the width of a claim.
* `Log.OffImage` — the bounded window scheme is not image-sound.
-/
