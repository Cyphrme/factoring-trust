import Log.ListModel
import Log.Fold
import Log.Witnesses
import Log.QueryProof
import Log.Window
import Log.Positional
import Log.CompactRange
import Log.PositionalBoundary
import Log.PositionalWindow
import Log.Consistency
import Log.PositionalGrammar
import Log.Width
import Log.OffImage

/-!
# Part 6: the log, and the claims with small certificates

The log is a record of entries growing by appending. `Core` defines it as
the running example of part 1 (`Core.Verification.AtTheLog`); this part reads
the general results there, and asks which claims about a log a verifier can
check from a certificate that stays small as the log grows.

**What this part takes as given, forces and absorbs.** It forces no
component and absorbs none. It takes as given one value of a free setting,
the growth: the record is a list of entries and grows by appending
(`Factoring.prefixGrowth`). Everything else is parts 1 to 5, read there.

## The monimic calculus

The monimic calculus is the fold calculus: query terms that fold a window of
the record through a monoid, finalize the summary and compare it with a
value (`Log.PositionalGrammar`). A term's kind is three choices, a record or
a world read, checked or not, a fixed or a moving window, and each choice
declares one coordinate of the cube of profiles, so the eight kinds declare
the eight profiles; every profile is realized by a term
(`Log.PositionalGrammar.adequacy_nominative`), and at the computable stratum
exactly, by an honest one (`Effective.PositionalHonest.terms_realize_profiles`).
Its theorem is the boundary theorem: any sound, complete, non-over-revealing
window scheme's query is a finalized positional fold
(`Log.PositionalBoundary.representation`).

The terms typed to hold for good, the fixed windows, lie inside the geometric
fragment and do not generate it: presence anywhere in the record is a union
no finite combination of fixed windows writes (an observation, not
mechanized). The fragment is the geometric
normal form, the images of certifiable sets of anchors
(`Factoring.normal_form`), whose unions are recursively enumerable and so
infinitary; the terms are a finitary language. So nothing here equates the
claims that hold for good with a finitary negation-free query language. The
calculus is a sublanguage chosen for small certificates, with a typing
discipline the fragment does not have.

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
  the impossibility corners and the cures at the log, the identity
  commitment and the decision procedure for the prefix order.
* `Log.Fold` — the fold monoid, the fold over the record and over a window.
* `Log.Witnesses` — witness claims for the undetermined profiles.
* `Log.QueryProof` — the prefix-range query and its refutation and currency
  instances.
* `Log.Window` — the bounded window scheme over block summaries.
* `Log.Positional` — summaries typed by their window's endpoints.
* `Log.CompactRange` — the compact range, a positional monoid whose summary
  is logarithmic in its window.
* `Log.PositionalBoundary` — strictness, and the boundary theorem.
* `Log.PositionalWindow` — the bounded positional window scheme.
* `Log.Consistency` — the Certificate-Transparency-style consistency claim.
* `Log.PositionalGrammar` — the query terms.
* `Log.Width` — opening certificates, and the width of a claim.
* `Log.OffImage` — the bounded window scheme is not image-sound.
-/
