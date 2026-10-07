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
import Log.PositionalGrammar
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

The monimic calculus is a typing calculus for queries over a log: its atoms
are positional fold queries of eight kinds, each declaring a trust profile;
its rules type a compound by the meet of its parts' profiles under ∧ and ∨
and by the negation rule under ¬; its typing is sound (no derivable profile
over-claims), complete over profiles (every profile is the exact type of an
honest term), and adequate for its atoms (they denote the finalized local
positional homomorphisms, and by Boundary no sound window scheme reaches
beyond them). A term folds a window of the record through a monoid,
finalizes the summary and compares it with a value
(`Log.PositionalGrammar`). A term's kind is three choices, a record or
a world read, checked or not, a fixed or a moving window, and each choice
declares one coordinate of the cube of profiles, so the eight kinds declare
the eight profiles; every profile is realized by a term
(`Log.PositionalGrammar.adequacy_nominative`), and at the computable stratum
exactly, by an honest one (`Effective.PositionalHonest.terms_realize_profiles`).
Its theorems are soundness (`Effective.PositionalHonest.TaggedG.no_overclaim`),
completeness over profiles, adequacy, and the boundary theorem: any sound,
complete, non-over-revealing window scheme's query is a finalized positional
fold (`Log.PositionalBoundary.representation`).

The terms typed to hold for good, the fixed windows, lie inside the geometric
fragment and do not generate it: presence anywhere in the record is a union
no finite combination of fixed windows writes (an observation, not
mechanized). The fragment is the geometric
normal form, ◆ of certifiable sets of anchors
(`Factoring.cert_mono_eq_once`), whose unions are recursively enumerable and so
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
* `Log.PositionalGrammar` — the query terms.
* `Log.Width` — opening certificates, and the width of a claim.
* `Log.OffImage` — the bounded window scheme is not image-sound.
-/
