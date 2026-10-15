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
# Log — the log, and the claims with small certificates

**Rank: structures (3).** The log is a record of entries growing by
appending (`Factoring.prefixGrowth`): one value of the record and growth
settings, with the running examples of `Core.Foundation.AtTheLog`. This
library reads the three ranks below it and contributes only what they do
not give.

* From the foundation it reads the characterization and its collapse
  (`Factoring.characterization_cohesive`, `Factoring.verifiable_iff_pullback`),
  the representation at the oracle (`Factoring.non_crossing_hidden_oracle_G`,
  `Factoring.non_crossing_hidden_oracle_eq`) and the faces
  (`Factoring.determination_face`, `Factoring.growth_face`).
* From the frame it reads that, at the prefix growth, cohesion of a
  commitment function is binding (`Factoring.prefix_cohesive_iff_binding`,
  `Factoring.prefix_commitment_binds`) and that appending erases nothing
  (`Factoring.prefix_erases_nothing`, Erasure).
* From the maps it reads the formers and the calculus (`Core.Maps.Calculus`)
  and Image (`Core.Maps.Image`).

## The verdict side: readings of lower ranks

On the three bits the log adds no law of its own. Its results here are the
ranks below read at the prefix growth, or realized there: the
characterization and the impossibilities at the faces, at the oracle
(`Log.ListModel`); the witness claims that realize the undetermined profiles
(`Log.Witnesses`); two views of one history, where the faces and the
characterization are read at agreement and divergence (`Log.Equivocation`);
the prefix-range query and key expiry (`Log.QueryProof`); and the fold host
of the calculus (`Log.Calculus`), where an atom folds a window, its type is
read off its form, and the calculus's theorems are proved of concrete atoms.
`Log.OffImage` is a necessity witness: the premise of Image that a scheme
be image-sound cannot be dropped.

## The certificate side: a second measure

The other results measure something the three bits do not record, the size
of a certificate. They are independent theorems at this rank, and the seed
of the polynomial stratum, which the model leaves as future work: the fold
monoid and indexed folds (`Log.Fold`, `Log.Indexed`), the block arithmetic and
the bounded window scheme (`Log.Window`, `Log.WindowScheme`,
`Log.WindowInstance`), the boundary theorem and its characterization
(`Log.Boundary`, `Log.BoundaryIff`), the compact range and the consistency
claim (`Log.CompactRange`, `Log.Consistency`), and bounded width
(`Log.Width`).

**What this rank takes as given.** The window schemes take hypotheses of
their own: the opener's soundness (`OpeningSound`) and the finalizer's
non-over-revealing conditions (`NonOverRevealing`, `UnitNonOverRevealing`,
`RootInjective`), with `PeakBinding` and `RootBinding`, are binding read
at one point, the root or the summary, which the artifact assumes and does
not construct; the opener's completeness on aligned blocks
(`OpeningCompleteOn`) and its opening compact ranges of the blocks it names
(`OpensRanges`) are what a hashed tree opens, and a size (`FoldBounded`) a
choice of unit, all scope. Everything else is the ranks below, read there.

## The monimic calculus

The monimic calculus is the calculated typing of `Core.Maps.Calculus` at the
log's fold host (`Log.Calculus`). An atom folds a window of the record
through a monoid and tests the summary, and its calculated type is read off
its form: determination from the test's signature, certifiability given the
context from being written in the stratum's language, monotonicity from a
fixed window. A term is built from atoms by ∧, ∨, ¬ and ◆, and typed by the
meet, by `Profile.neg` at ¬ and by ◆'s rule. The typing is sound with no
premise on the term (`Factoring.Term.sound`), ◆'s rule is the best sound
rule (`Factoring.once_rule_best`), and it is incomplete, since no rule over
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
(`Log.Width.twoPointEq_width`) yet is not eusynoptic, since a fold deciding
it takes exponentially many summaries; and the count over a window is a
eusynoptic fold of unbounded width. Those last two facts are cited, not
mechanized (`Log.Width`'s module doc).

## Module map, in reading order

The verdict side:
* `Log.Equivocation` — two views of one history: consistency, the lone
  view's undetermined agreement, disagreement monotone and permanent, and
  the tag-split claim at the log.
* `Log.ListModel` — the characterization at the oracle, the
  impossibilities at the faces and the exits at the log, the identity
  commitment and the decision procedures for the prefix order.
* `Log.Witnesses` — witness claims for the undetermined profiles.
* `Log.Fold` — the fold monoid, the fold over the record and over a window.
* `Log.QueryProof` — the prefix-range query and its refutation and currency
  instances.
* `Log.Calculus` — the log's fold host: atoms, the language of the stratum,
  and what the form earns.

The certificate side:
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
* `Log.Width` — opening certificates, and the width of a claim.

The necessity witness:
* `Log.OffImage` — the bounded window scheme is not image-sound.
-/
