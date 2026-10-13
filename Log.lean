import Log.ListModel
import Log.Equivocation
import Log.Fold
import Log.Witnesses
import Log.QueryProof
import Log.Window
import Log.Indexed
import Log.CompactRange
import Log.Boundary
import Log.WindowScheme
import Log.WindowInstance
import Log.BoundaryIff
import Log.Consistency
import Log.Calculus
import Log.Width
import Log.OffImage

/-!
# Part 6: the log, and the claims with small certificates

The log is a record of entries growing by appending. `Core` defines it as
the running example of part 1 (`Core.Foundation.AtTheLog`); this part reads
the general results there, and asks which claims about a log a verifier can
check from a certificate that stays small as the log grows.

**What this part takes as given, forces and absorbs.** It chooses one value
of the record and growth settings: the record is a list of entries and grows
by appending (`Factoring.prefixGrowth`). At that value it forces binding
(`Factoring.prefix_commitment_binds`), erasing nothing
(`Factoring.prefix_erases_nothing`), and, by Boundary, the shape of any
sound, complete, non-over-revealing window scheme's summaries
(`Log.Boundary.representation`). Its schemes take hypotheses of
their own: the opener's soundness (`OpeningSound`) and the finalizer's
non-over-revealing conditions (`NonOverRevealing`, `UnitNonOverRevealing`,
`RootInjective`), with `PeakBinding` and `RootBinding`, are binding read
at one point, the root or the summary, which the artifact assumes and does
not construct; the opener's completeness on aligned blocks
(`OpeningCompleteOn`) and its opening compact ranges of the blocks it names
(`OpensRanges`) are what a hashed tree opens, and a size (`FoldBounded`) a
choice of unit, all scope. Everything else is parts 1 to 5, read there.

## The monimic calculus

The monimic calculus is the calculated typing of `Core.Maps.Calculus` at the
log's fold host (`Log.Calculus`). An atom folds a window of the record
through a monoid and tests the summary, and its calculated type is read off
its form: determination from the test's signature, certifiability given the
context from being written in the stratum's language, monotonicity from a
fixed window. A term is built from atoms by ∧, ∨ and ◆, and typed by the
meet and by ◆'s rule. The typing is sound with no premise on the term
(`Factoring.Term.sound`), ◆'s rule is the best sound rule
(`Factoring.once_rule_best`), and it is incomplete, since no rule over
profiles is exact (`Log.Calculus.no_exact_profile_rule`): a compound may be
typed below its claim's profile. No claim is lost: given a language complete
for the stratum, every claim has a presentation typed exactly
(`Log.Calculus.exact_presentation`; at the computable stratum such a
language exists, `Effective.Language.codeLang_complete`), and a full type
denotes an enduring claim (`Log.Calculus.full_endures`). At a closed stratum
whose growth closure is certifiable, a claim that holds for good is ◆ of a
certifiable claim (`Factoring.cert_mono_eq_once`), so presence anywhere in
the record is typed to hold for good by being written as ◆ of the last entry
(`Log.Calculus.exists_is_once_last`). The boundary theorem characterizes the
window queries checkable by recombination (`Log.BoundaryIff.boundary_iff`),
and these are exactly the summaries of the calculus's fold atoms
(`Log.BoundaryIff.foldQuery_scheme` with `Log.BoundaryIff.necessity`).

## Small certificates: a genus

The claims with small certificates are a genus with two known
constructions, which overlap:

* folds over indexed entries (`Log.Indexed`), each entry paired with its
  index, with folds over raw entries as their index-blind case
  (`Log.Boundary.representation_flat`); peak count separates the two
  (`Log.CompactRange.peak_count_not_flat`);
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
* `Log.Indexed` — folds over indexed entries, and the window-local
  homomorphisms they are exactly.
* `Log.CompactRange` — the compact range, a monoid over indexed entries
  whose summary is logarithmic in its window.
* `Log.Boundary` — the boundary theorem.
* `Log.WindowScheme` — the bounded window scheme.
* `Log.WindowInstance` — one run of it: key expiry over thirteen entries,
  decided from the three block summaries of the binary cover.
* `Log.BoundaryIff` — the boundary, as a characterization: a window query's
  answers compose exactly when it has a sound, complete, non-over-revealing
  recombining scheme.
* `Log.Consistency` — the Certificate-Transparency-style consistency claim.
* `Log.Calculus` — the log's fold host: atoms, the language of the stratum,
  and what the form earns.
* `Log.Width` — opening certificates, and the width of a claim.
* `Log.OffImage` — the bounded window scheme is not image-sound.
-/
