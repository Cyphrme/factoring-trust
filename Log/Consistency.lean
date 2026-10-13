import Log.WindowScheme
import Log.CompactRange

/-!
# Log.Consistency — the consistency-style claim, exhibited as a member

**Rank: structures (3), the log; a domain reading.** It reads the bounded
window scheme (`Log.WindowScheme`), the compact range
(`Log.CompactRange`) and, from the given, binding at the log
(`Factoring.prefix_cohesive_iff_binding`), the first grant read at the
combinator. It contributes the Certificate-Transparency-style consistency
claim as a claim of the model: the window scheme at the compact range's
monoid, its bounds, and the boundary theorem at it
(`compactWindow_representation`).

`Log.CompactRange.compactMonoid` folds every window of the record to its
compact range (`compactFold_valid`), and `ValidCompact.prefix_length_le`
bounds its prefix form. This module states, as a claim with a scheme, that a
consistency-style assertion is a claim of the model, twice, at two
finalizers: the peak list (`compactPrefixClaim`), which is what the
algebra computes, and the single root digest (`compactRootClaim`), which is
what a Certificate Transparency verifier holds. The second is the first with
the peaks bagged (`compactRootClaim_iff_bag`), and the last section prices the
bagging exactly. Both are put under the boundary theorem
(`compactWindow_representation`, `compactRootWindow_representation`).

## The claim

`compactPrefixClaim … n v`: **the first `n` entries of the record commit to
the compact summary `v`** — the fold of `[0, n)` over indexed entries under
`compactMonoid`, finalized to its own peak list (`compactFinalize`), equals
`v`. It is `Log.Window.windowClaim` at `a := 0`, the prefix specialization
of the window claim. `compactPrefixClaim_iff` reads it back in the shape
`Log.QueryProof.queryClaim` takes.

## The scheme, and two bounds that are not one

`compactPrefixScheme` is `Log.Window.windowScheme` over `binaryCover` at
`compactMonoid`/`compactMeasure`, complete on `Aligned` blocks;
`compactPrefixScheme_snapshotSound` and `_enduringSound` discharge its
soundness from `OpeningSound` alone.

The prefix form `Nat.log2 n + 1` appears three times, as an upper bound in
three theorems about three different quantities, proved from different
facts:

* `compactPrefixScheme_certLen` — the certificate holds at most
  `Nat.log2 n + 1` **block openings**. This is a fact about the
  decomposition, `binaryCover_prefix_bound`, and mentions no monoid: it is
  `Log.Window.prefixScheme_certLen` at this monoid.
* `compactPrefixScheme_summaryLen` — the **summary** an accepted
  certificate recombines to holds at most `Nat.log2 n + 1` peaks. This is a
  fact about the carrier, `ValidCompact.prefix_length_le`. It needs neither
  opening hypothesis, only that the opener opens, at each block, a compact
  range of that block (`OpensRanges`): then whatever the certificate
  opened, its recombination *is* a compact range of `[0, n)`
  (`recombine_valid`), so the peak list it finalizes to is bounded before
  soundness is consulted.
* `compactPrefixScheme_certCost` — the **openings' total size**: every
  opened value is one peak at most, so the certificate carries at most
  `Nat.log2 n + 1` peaks. This one does consult soundness: under
  `OpeningSound` each opened value is the true compact fold of an aligned
  block, and an aligned block folds to a single peak
  (`compactFold_aligned_length_le_one`). The general form is
  `Log.Window.windowScheme_certCost` at `compact_foldBounded`, which gives
  only `O(log² n)`.

A scheme over an arbitrary monoid has only the first bound, because its
summary is a value whose size the model does not see. The compact range's
summary is a list, and the second bound is what makes "the summary is short"
a theorem rather than a description.

## The size of a consistency certificate

The summary and opening-size bounds above count **digests** (peaks), each as
one unit; `compactPrefixScheme_certLen` counts openings, each of which holds at
most one peak. That count is structural: it follows from the decomposition and
the carrier alone, with no assumption about `comb`. The count bounds the
certificate in bits only when a digest is a fixed-size string of λ bits, and
the model cannot say that. Binding here is an idealization, injectivity
(`Factoring.prefix_commitment_binds`, and `PeakBinding`/`RootBinding` below), and no
map from records into a finite digest type is injective once `Entry` is
inhabited, since there are infinitely many records. The carrier of
`entriesComb_peakBinding` shows what the count alone admits: its "digests" are whole lists of entries, it satisfies
`PeakBinding`, and it meets every peak-count bound in this file. So the
certificate is at most `Nat.log2 n + 1` digests. Reading each as λ bits is the
first grant read at this combinator, binding at the log
(`prefix_cohesive_iff_binding`); this model does not prove it.
That a digest is both small and binding is collision resistance, which is a
hardness assumption, not structure.

## The extension question, reduced — and what the reduction is not

Certificate Transparency's consistency proof answers "does the record
committing to `h₀` extend to the record committing to `h`" — in this
development's own vocabulary, `Factoring.Commitment.VC h₀ h π`. The reduction
to the claim above is `extends_of_accepted`: a verifier who retained the
compact summary of an earlier record `w₀` asks the `[0, w₀.length)` claim
at that summary against the *current* commitment `Γ.C w`, and an accepted
certificate gives `w₀ ⊑ w`. Its proof is two steps, and only the first is
this module's. `compactPrefixScheme_snapshotSound` gives that the current
record's own `[0, n)` summary *is* the retained one. The step from there to
"the current record's first `n` entries *are* `w₀`" is the hypothesis
`PeakBinding` the theorem carries explicitly: two records with the same
`[0, n)` compact summary agree on their first `n` entries —
`Factoring.NoCollision`, in `Core.Given.Deployed`'s sense, of the prefix
summary. That is a property of the digest, not of any scheme, and it is the
same step by which a root hash is a commitment at all. The model proves
the claim; the digest carries it to the record. A sentence saying the class
contains CT's consistency *proof* must say this much, or it says more than
the theorem.

One further honesty. A verifier who also wants the current record's own
summary — the value it will retain for the next round — asks a second
prefix claim, `[0, w.length)`, whose certificate shares no openings with the
first; RFC 6962's single node list, from which both roots are recomputed,
is an optimisation of the certificate, not of the claim.

## The root: one digest, and what it costs

A CT verifier retains one root hash, not a peak list. `bagPeaks` folds the
peaks to one digest with the domain's own `comb`, right-nested, and
`compactRoot` is that fold as a finalizer over the peaks. The scheme
already took `finalize` as a parameter, so the root claim
(`compactRootClaim`), its scheme, both soundness theorems and the opening
bound are the peak versions at the other finalizer, unchanged in proof; the
summary is one digest, bagged from the peak list (`compactRootClaim_iff_bag`)
that `compactPrefixScheme_summaryLen` bounds by `log₂ n + 1`. The extension
question restates verbatim (`extends_of_accepted_root`) under
`RootBinding`, the root's own prefix-injectivity, which `rootBinding_of_peakBinding` factors as
`PeakBinding` plus injectivity of the bagging — collision resistance of
`comb` read through the fold. The theorems above take `RootBinding` as a
hypothesis; a carrier discharges it by instantiation, as
`entriesComb_rootBinding` does below.

What the root costs is one clause of the boundary theorem. At the peak
list, `NonOverRevealing` held outright: the finalizer was `Subtype.val`,
injective. The bagging is not injective without a hash assumption, and the
`Realized` restriction does not rescue it: `compactRoot_not_nonOverRevealing`
exhibits, over a *binding* commitment with an opener that is `OpeningSound`
(`Log.Window.honestOpener`), two honest `[0, 3)` folds with the same root
and different peaks — a constant `comb`, so a collision at the bagging's
single `comb` step. So under the root the clause is a hypothesis
(`RootInjective`, which `compactRoot_nonOverRevealing_of_injective` turns
into the clause for an opener that opens compact ranges), and
`compactRootWindow_representation` carries it. The claim's *membership* —
scheme, soundness, bounds — never needed the clause; only its place under
the representation theorem does.

## The hypotheses are satisfiable, and by what

A hypothesis nobody has instantiated leaves the theorems carrying it open
to the worst reading: that they are vacuous, true because nothing meets
their antecedent. The sections at the end of this file close that reading
for all three hypotheses. `entriesComb_peakBinding` satisfies `PeakBinding`
at the carrier of the entries themselves, where a compact range's peaks
concatenate back to the window they summarise, and `entriesComb_rootBinding`
satisfies `RootBinding` at that *same* carrier, directly — without going
through `RootInjective`. `rootBinding_of_peakBinding` is a sufficient route
to `RootBinding`, not a necessary one, and this carrier is the
demonstration: `entriesComb_not_rootInjective` records that it does *not*
satisfy `RootInjective`, yet it satisfies `RootBinding` anyway, because
`RootBinding` quantifies only over honest folds of records while
`RootInjective` quantifies over every compact range, honest or not.
Separately, `freeDigest_rootInjective` satisfies `RootInjective` itself,
over a free binary tree of digests, which works because
`Log.CompactRange.ValidCompact.blocks_unique` shows two compact
ranges of the same window always share a block list, so bagging only ever
has to tell digests apart at matching positions.

Both witness carriers are incompressible. All three witnesses are
satisfiability checks and none is a scheme to deploy; a real carrier buys
compression and pays in collision resistance. What they settle is only that
each hypothesis can be met on its own, which is the question its absence
would otherwise leave hanging over every theorem above.
-/

namespace Log.Consistency

open Factoring Log
open Log.QueryProof
open Log.Indexed
open Log.Window (Block Aligned Consecutive Decomposition binaryCover binaryCover_aligned
  binaryCover_prefix_bound BlockOpener blockFold OpeningSound OpeningCompleteOn honestOpener
  windowClaim windowScheme windowScheme_snapshotSound windowScheme_enduringSound
  prefixScheme_certLen cover_filter certCost certCost_le FoldBounded windowQuery
  windowScheme_representation)
open Log.Boundary (Cert sumLen recombine recombine_cons Realized NonOverRevealing
  nonOverRevealing_of_injective)
open Log.CompactRange (Peaks ValidCompact compactMonoid compactMeasure compactFold_valid
  Sibling insertMerge insertMerge_nil insertMerge_sibling insertMerge_not_sibling merge)

variable {Entry Comm Dg : Type}

/-! ## The claim -/

/-- The compact range's own finalizer: the peak list itself. The summary is
    what the verifier compares, so nothing is hidden. -/
def compactFinalize (_a _b : Nat) (m : Peaks Dg) : List (Block × Dg) := m.1

/-- **The first `n` entries of the record commit to the compact summary
    `v`.** The fold of `[0, n)` over indexed entries under `compactMonoid`,
    finalized to its peak list, equals `v` — `windowClaim` at `a := 0`. -/
def compactPrefixClaim (Context : Type) (comb : Dg → Dg → Dg) (leafOf : Entry → Dg) (n : Nat)
    (v : List (Block × Dg)) : Claim Entry Context :=
  windowClaim (compactMonoid comb) Context (compactMeasure leafOf) compactFinalize 0 n v

/-- The claim in `queryClaim`'s shape: `n` is available, and the prefix
    fold's peak list is `v`. -/
theorem compactPrefixClaim_iff (Context : Type) (comb : Dg → Dg → Dg) (leafOf : Entry → Dg)
    (n : Nat) (v : List (Block × Dg)) (w : Record Entry) (ξ : Context) :
    compactPrefixClaim Context comb leafOf n v w ξ ↔
      n ≤ w.length ∧ (indexedFold (compactMonoid comb) (compactMeasure leafOf) w 0 n).1 = v :=
  ⟨fun ⟨_, hn, h⟩ => ⟨hn, h⟩, fun ⟨hn, h⟩ => ⟨Nat.zero_le n, hn, h⟩⟩

/-! ## The scheme -/

variable (Γ : Factoring.Commitment (prefixGrowth Entry) Comm) (Op : BlockOpener Comm (Peaks Dg))

/-- The claim's bounded scheme: `windowScheme` over `binaryCover` at the
    compact-range monoid and measure, complete on `Aligned` blocks
    (`binaryCover`'s own blocks are aligned, `binaryCover_aligned`, so a
    Merkle-tree opener need only open those). -/
def compactPrefixScheme (Context : Type) (comb : Dg → Dg → Dg) (leafOf : Entry → Dg) (n : Nat)
    (v : List (Block × Dg))
    (hc : OpeningCompleteOn (compactMonoid comb) Γ Op (compactMeasure leafOf) Aligned) :
    Scheme oracle () Γ.C (compactPrefixClaim Context comb leafOf n v) :=
  windowScheme (compactMonoid comb) Γ Op binaryCover Context (compactMeasure leafOf)
    compactFinalize 0 n v Aligned hc binaryCover_aligned

theorem compactPrefixScheme_snapshotSound (Context : Type) (comb : Dg → Dg → Dg)
    (leafOf : Entry → Dg) (n : Nat) (v : List (Block × Dg))
    (hc : OpeningCompleteOn (compactMonoid comb) Γ Op (compactMeasure leafOf) Aligned)
    (H : OpeningSound (compactMonoid comb) Γ Op (compactMeasure leafOf)) :
    SnapshotSound (compactPrefixScheme Γ Op Context comb leafOf n v hc) :=
  windowScheme_snapshotSound (compactMonoid comb) Γ Op binaryCover Context
    (compactMeasure leafOf) compactFinalize 0 n v Aligned hc binaryCover_aligned H

theorem compactPrefixScheme_enduringSound (Context : Type) (comb : Dg → Dg → Dg)
    (leafOf : Entry → Dg) (n : Nat) (v : List (Block × Dg))
    (hc : OpeningCompleteOn (compactMonoid comb) Γ Op (compactMeasure leafOf) Aligned)
    (H : OpeningSound (compactMonoid comb) Γ Op (compactMeasure leafOf)) :
    EnduringSound (prefixGrowth Entry) (compactPrefixScheme Γ Op Context comb leafOf n v hc) :=
  windowScheme_enduringSound (compactMonoid comb) Γ Op binaryCover Context
    (compactMeasure leafOf) compactFinalize 0 n v Aligned hc binaryCover_aligned H

/-! ## The two bounds -/

/-- **`Nat.log2 n + 1` block openings.** An accepted certificate's blocks are
    `binaryCover.cover 0 n`, and `binaryCover_prefix_bound` counts them:
    structural, needing neither `H` nor `hc`, and the same count
    `prefixScheme_certLen` publishes at every monoid. The number of openings
    is a fact about the decomposition, not the monoid. -/
theorem compactPrefixScheme_certLen (Context : Type) (comb : Dg → Dg → Dg) (leafOf : Entry → Dg)
    (n : Nat) (v : List (Block × Dg))
    (hc : OpeningCompleteOn (compactMonoid comb) Γ Op (compactMeasure leafOf) Aligned)
    (h : Comm) (c : Cert (Peaks Dg))
    (hacc : (compactPrefixScheme Γ Op Context comb leafOf n v hc).V h c) :
    c.length ≤ Nat.log2 n + 1 :=
  prefixScheme_certLen (compactMonoid comb) Γ Op Context _ _ n v hc h c hacc

/-- The opener opens, at each block, a compact range of that block: what a
    summary typed by its block's endpoints carries by its type. The honest
    opener does (`honestOpener_opensRanges`). It is not implied by
    `OpeningSound`, which speaks only at commitments of the form `Γ.C w`;
    at those it holds, every opened summary being a true fold
    (`compactFold_valid`). -/
def OpensRanges (Op : BlockOpener Comm (Peaks Dg)) : Prop :=
  ∀ h blk m, Op.openBlock h blk m → ValidCompact m.1 blk.1 (blk.1 + blk.2)

/-- The honest opener opens compact ranges: a present block folds to its
    compact range (`compactFold_valid`). -/
theorem honestOpener_opensRanges (comb : Dg → Dg → Dg) (leafOf : Entry → Dg) :
    OpensRanges (honestOpener (compactMonoid comb) Γ (compactMeasure leafOf)) := by
  rintro h blk m ⟨w, hp, _, rfl⟩
  exact compactFold_valid comb leafOf w (Nat.le_add_right _ _) hp

/-- A tiling laid out consecutively from `a`, each of whose summaries is a
    compact range of its block, recombines to a compact range of the span. -/
theorem recombine_valid (comb : Dg → Dg → Dg) :
    ∀ (c : Cert (Peaks Dg)) (a : Nat), Consecutive (c.map Prod.fst) a →
      (∀ p ∈ c, ValidCompact p.2.1 p.1.1 (p.1.1 + p.1.2)) →
      ValidCompact (recombine (compactMonoid comb) c).1 a (a + sumLen c)
  | [], a, _, _ => ValidCompact.nil a
  | (blk, m) :: rest, a, hcons, hv => by
      have hoff : blk.1 = a := hcons.1
      have hm : ValidCompact m.1 a (a + blk.2) := by
        have := hv (blk, m) List.mem_cons_self
        rwa [hoff] at this
      have ih := recombine_valid comb rest (a + blk.2) hcons.2
        (fun p hp => hv p (List.mem_cons_of_mem _ hp))
      rw [recombine_cons, show a + sumLen ((blk, m) :: rest) = a + blk.2 + sumLen rest by
        show a + (blk.2 + sumLen rest) = _; omega]
      exact ValidCompact.merge comb hm ih

/-- A summary an opener of compact ranges realizes at `[a, b)` is a compact
    range of `[a, b)`. -/
theorem realized_valid (comb : Dg → Dg → Dg) (hty : OpensRanges Op) {a b : Nat} {m : Peaks Dg}
    (hm : Realized (compactMonoid comb) Γ Op.openBlock a b m) : ValidCompact m.1 a b := by
  obtain ⟨w, c, hcons, heq, hopen, rfl⟩ := hm
  have := recombine_valid comb c a hcons (fun p hp => hty _ p.1 p.2 (hopen p hp))
  rwa [heq] at this

/-- **`Nat.log2 n + 1` peaks in the summary.** The value an accepted
    certificate recombines to is a compact range of `[0, n)` when the opener
    opens compact ranges (`recombine_valid`), and
    `ValidCompact.prefix_length_le` bounds every such range; the claimed `v`
    is its peak list. No soundness consulted, and about the carrier rather
    than the decomposition, which is why a scheme over an arbitrary monoid
    has no counterpart. -/
theorem compactPrefixScheme_summaryLen (Context : Type) (comb : Dg → Dg → Dg)
    (leafOf : Entry → Dg) (n : Nat) (v : List (Block × Dg))
    (hc : OpeningCompleteOn (compactMonoid comb) Γ Op (compactMeasure leafOf) Aligned)
    (hty : OpensRanges Op) (h : Comm) (c : Cert (Peaks Dg))
    (hacc : (compactPrefixScheme Γ Op Context comb leafOf n v hc).V h c) :
    v.length ≤ Nat.log2 n + 1 := by
  obtain ⟨hmap, _, hopen, hfin⟩ := hacc
  obtain ⟨hcons, hsum⟩ := cover_filter binaryCover (Nat.zero_le n) c hmap
  have hv := recombine_valid comb _ 0 hcons
    (fun p hp => hty h p.1 p.2 (hopen p (List.mem_filter.mp hp).1))
  rw [hsum, Nat.sub_zero, Nat.zero_add] at hv
  rw [← hfin]
  exact hv.prefix_length_le

/-! ## The size of the openings

The module doc's "The size of a consistency certificate" states the unit;
these are the statements. -/

/-- **`compact_foldBounded`**: the compact range is a bounded member, at
    peak count: every window's fold holds at most `2 · log₂ (b − a) + 1`
    peaks, since every window folds to its compact range
    (`compactFold_valid`) and `ValidCompact.length_le` bounds those. -/
theorem compact_foldBounded (comb : Dg → Dg → Dg) (leafOf : Entry → Dg) :
    FoldBounded (compactMonoid comb) (fun x => x.1.length) (compactMeasure leafOf)
      (fun k => 2 * Nat.log2 k + 1) :=
  fun w _ _ hab hb => (compactFold_valid comb leafOf w hab hb).length_le

/-- **`compactFold_aligned_length_le_one`**: an aligned block folds to at
    most one peak: exactly one when the block is nonempty (the whole block
    merges into a single perfect subtree), none when it is empty. For a
    nonempty aligned `blk`, `[(blk, d)]` is a compact range of
    `[blk.1, blk.1 + blk.2)` for any `d`, and `ValidCompact.blocks_unique`
    forces the fold's peak blocks to be `[blk]`. -/
theorem compactFold_aligned_length_le_one (comb : Dg → Dg → Dg) (leafOf : Entry → Dg)
    (w : Record Entry) (blk : Block) (halign : Aligned blk) (hp : blk.1 + blk.2 ≤ w.length) :
    (blockFold (compactMonoid comb) (compactMeasure leafOf) w blk).1.length ≤ 1 := by
  have hv : ValidCompact (blockFold (compactMonoid comb) (compactMeasure leafOf) w blk).1
      blk.1 (blk.1 + blk.2) :=
    compactFold_valid comb leafOf w (Nat.le_add_right _ _) hp
  generalize (blockFold (compactMonoid comb) (compactMeasure leafOf) w blk).1 = l at hv ⊢
  rcases halign with h0 | ⟨j, k, heq⟩
  · have hnil : ValidCompact ([] : List (Block × Dg)) blk.1 (blk.1 + blk.2) := by
      rw [show blk.1 + blk.2 = blk.1 by omega]; exact ValidCompact.nil blk.1
    have hlen := congrArg List.length (ValidCompact.blocks_unique hv hnil)
    simp only [List.length_map, List.length_nil] at hlen
    omega
  · have hpos : blk.2 > 0 := by
      rw [congrArg Prod.snd heq]; exact Nat.two_pow_pos j
    have hne : l ≠ [] := by
      intro hnil
      obtain ⟨_, _, hsum, _, _, _⟩ := hv
      rw [hnil] at hsum
      simp only [List.map_nil, List.sum_nil] at hsum
      omega
    obtain ⟨p, _rest, _hml⟩ := List.exists_cons_of_ne_nil hne
    have hone : ValidCompact [(blk, p.2)] blk.1 (blk.1 + blk.2) :=
      Log.CompactRange.ValidCompact_extend (ValidCompact.nil blk.1) hpos
        (Or.inr ⟨j, k, heq⟩) rfl (by simp)
    have hlen := congrArg List.length (ValidCompact.blocks_unique hv hone)
    simp only [List.length_map, List.length_singleton] at hlen
    omega

/-- **`compactPrefixScheme_certCost`**: an accepted prefix certificate at
    `Γ.C w` opens at most `Nat.log2 n + 1` peaks in total, counting one per
    digest. `OpeningSound` makes each opened value the true compact fold of
    its block (`H`). Every block of `binaryCover.cover 0 n` is aligned
    (`binaryCover_aligned`), so each opened value is at most one peak
    (`compactFold_aligned_length_le_one`). There are at most
    `Nat.log2 n + 1` openings (`compactPrefixScheme_certLen`). The unit is
    the digest; the module doc's "The size of a consistency certificate"
    says what that means in bits. -/
theorem compactPrefixScheme_certCost (Context : Type) (comb : Dg → Dg → Dg)
    (leafOf : Entry → Dg) (n : Nat) (v : List (Block × Dg))
    (hc : OpeningCompleteOn (compactMonoid comb) Γ Op (compactMeasure leafOf) Aligned)
    (H : OpeningSound (compactMonoid comb) Γ Op (compactMeasure leafOf))
    (w : Record Entry) (c : Cert (Peaks Dg))
    (hacc : (compactPrefixScheme Γ Op Context comb leafOf n v hc).V (Γ.C w) c) :
    certCost (fun x => x.1.length) c ≤ Nat.log2 n + 1 := by
  have hclen := compactPrefixScheme_certLen Γ Op Context comb leafOf n v hc (Γ.C w) c hacc
  obtain ⟨hmap, _, hopen, _⟩ := hacc
  have hterm : ∀ p ∈ c, p.2.1.length ≤ 1 := by
    intro p hp
    obtain ⟨hp', hmeq⟩ := H w p.1 p.2 (hopen p hp)
    have hmem : p.1 ∈ c.map Prod.fst := List.mem_map_of_mem hp
    rw [hmap] at hmem
    rw [hmeq]
    exact compactFold_aligned_length_le_one comb leafOf w p.1 (binaryCover_aligned 0 n p.1 hmem) hp'
  have hle := certCost_le (fun x : Peaks Dg => x.1.length) c 1 hterm
  rw [Nat.mul_one] at hle
  omega

/-! ## The extension question, reduced -/

/-- **The peak summary binds the prefix.** Two records with the same
    `[0, n)` compact summary agree on their first `n` entries — the digest's
    `NoCollision` read at a prefix. A property of `comb` and `leafOf`, not of
    any scheme; used by `extends_of_accepted` and factored into `RootBinding`
    by `rootBinding_of_peakBinding`. `entriesComb_peakBinding` below witnesses
    it satisfiable, at a carrier with nothing to compress; no deployed hash
    discharges it here, since it is the first grant read at this combinator,
    binding at the log (`prefix_cohesive_iff_binding`): collision
    resistance, not a theorem. -/
def PeakBinding (comb : Dg → Dg → Dg) (leafOf : Entry → Dg) : Prop :=
  ∀ (w₀ w₁ : Record Entry) (n : Nat), n ≤ w₀.length → n ≤ w₁.length →
    (indexedFold (compactMonoid comb) (compactMeasure leafOf) w₀ 0 n).1
      = (indexedFold (compactMonoid comb) (compactMeasure leafOf) w₁ 0 n).1
      → w₀.take n = w₁.take n

/-- **An accepted prefix certificate at `w₀`'s own summary gives `w₀ ⊑ w`.**
    Soundness (`H`, through `compactPrefixScheme_snapshotSound`) supplies
    that `w`'s `[0, w₀.length)` summary is `w₀`'s; `PeakBinding` carries
    that equality to the entries. `Nonempty Context` only instantiates the
    `Determined` claim once. -/
theorem extends_of_accepted (Context : Type) [Nonempty Context] (comb : Dg → Dg → Dg)
    (leafOf : Entry → Dg)
    (hc : OpeningCompleteOn (compactMonoid comb) Γ Op (compactMeasure leafOf) Aligned)
    (H : OpeningSound (compactMonoid comb) Γ Op (compactMeasure leafOf))
    (hinj : PeakBinding comb leafOf)
    (w₀ w : Record Entry) (c : Cert (Peaks Dg))
    (hacc : (compactPrefixScheme Γ Op Context comb leafOf w₀.length
      (indexedFold (compactMonoid comb) (compactMeasure leafOf) w₀ 0 w₀.length).1 hc).V (Γ.C w) c) :
    w₀ ⊑ w := by
  obtain ⟨ξ⟩ := (inferInstance : Nonempty Context)
  obtain ⟨hn, heq⟩ := (compactPrefixClaim_iff Context comb leafOf _ _ w ξ).mp
    (compactPrefixScheme_snapshotSound Γ Op Context comb leafOf _ _ hc H w c hacc w ξ rfl)
  have htake : w.take w₀.length = w₀ := by
    rw [hinj w w₀ w₀.length hn (Nat.le_refl _) heq, List.take_length]
  refine ⟨w.drop w₀.length, ?_⟩
  have hsplit := List.take_append_drop w₀.length w
  rw [htake] at hsplit
  exact hsplit.symm

/-! ## The construction under the boundary theorem, at the peak list -/

/-- The peak-list finalizer is non-over-revealing for every opener: it is
    injective. -/
theorem compact_nonOverRevealing (comb : Dg → Dg → Dg) (Op' : BlockOpener Comm (Peaks Dg)) :
    NonOverRevealing (compactMonoid comb) Γ Op'.openBlock compactFinalize :=
  nonOverRevealing_of_injective _ _ _ _ (fun _ _ _ _ h => Subtype.ext h)

/-- **An exhibited construction under the boundary theorem.** The window
    scheme over `compactMonoid`, with any opener sound and complete for a
    decomposition's blocks, meets all four of `representation`'s
    hypotheses; its summary is the compact range, bounded by
    `ValidCompact.length_le`. -/
theorem compactWindow_representation (comb : Dg → Dg → Dg) (leafOf : Entry → Dg)
    (Op' : BlockOpener Comm (Peaks Dg)) (D : Decomposition) (P : Block → Prop)
    (hc : OpeningCompleteOn (compactMonoid comb) Γ Op' (compactMeasure leafOf) P)
    (hP : ∀ a b, ∀ blk ∈ D.cover a b, P blk)
    (H : OpeningSound (compactMonoid comb) Γ Op' (compactMeasure leafOf)) :
    ∃ hh : Summary (Peaks Dg) Entry, IsLocalHom (compactMonoid comb) hh ∧
      ∀ (w : Record Entry) (a b : Nat) (hab : a ≤ b) (hb : b ≤ w.length),
        windowQuery (compactMonoid comb) (compactMeasure leafOf) compactFinalize a b w hab hb
          = compactFinalize a b (hh a b w hab hb) :=
  windowScheme_representation _ Γ Op' D _ compactFinalize P hc hP H
    (compact_nonOverRevealing Γ comb Op')

/-! ## The root: one digest -/

/-- **Bag a peak list into one digest, right-nested**: `comb p₁ (comb p₂ (…
    (comb pₖ₋₁ pₖ)))`, the last peak the base, `emptyRoot` the value of no
    peaks at all. The order is part of the protocol, and this one is chosen
    to be RFC 6962 §2.1's `MTH` read on a prefix's peak list: that
    definition splits `D[0:n]` at `k`, the largest power of two below `n`,
    into `MTH(D[0:k])` and `MTH(D[k:n])`. When `n` is not a power of two,
    `[0, k)` is the prefix range's first peak (a prefix's peaks descend from
    its head — the argument inside `ValidCompact.prefix_length_le`), so the
    recursion peels one peak from the left per step and nests to the right;
    when it is, the range is a single peak, whose digest the carry already
    built by that same split (`insertMerge` combs the left sibling first).
    Merkle Mountain Range implementations "bag the peaks" by the same fold,
    read from the right end. The identity with `MTH` is the rationale for
    the order, not a theorem here: no `MTH` exists in this tree to state it
    against. `emptyRoot` is `MTH({})`, the same definition's first clause, as
    `leafOf` is its second and `comb` its third. -/
def bagPeaks (comb : Dg → Dg → Dg) (emptyRoot : Dg) : List (Block × Dg) → Dg
  | [] => emptyRoot
  | [(_, d)] => d
  | (_, d) :: p :: rest => comb d (bagPeaks comb emptyRoot (p :: rest))

/-- The compact range's root finalizer: its peaks, bagged. The socket
    `windowClaim`'s `finalize` parameter left open, filled with what a
    Certificate Transparency verifier holds. -/
def compactRoot (comb : Dg → Dg → Dg) (emptyRoot : Dg) (_a _b : Nat) (m : Peaks Dg) : Dg :=
  bagPeaks comb emptyRoot m.1

/-- **The first `n` entries of the record commit to the root `r`.**
    `windowClaim` at `a := 0` under `compactMonoid`, finalized by
    `compactRoot` — `compactPrefixClaim` at the other finalizer. -/
def compactRootClaim (Context : Type) (comb : Dg → Dg → Dg) (emptyRoot : Dg) (leafOf : Entry → Dg)
    (n : Nat) (r : Dg) : Claim Entry Context :=
  windowClaim (compactMonoid comb) Context (compactMeasure leafOf) (compactRoot comb emptyRoot) 0 n r

/-- The root claim in `queryClaim`'s shape. -/
theorem compactRootClaim_iff (Context : Type) (comb : Dg → Dg → Dg) (emptyRoot : Dg)
    (leafOf : Entry → Dg) (n : Nat) (r : Dg) (w : Record Entry) (ξ : Context) :
    compactRootClaim Context comb emptyRoot leafOf n r w ξ ↔
      n ≤ w.length ∧ compactRoot comb emptyRoot 0 n
        (indexedFold (compactMonoid comb) (compactMeasure leafOf) w 0 n) = r :=
  ⟨fun ⟨_, hn, h⟩ => ⟨hn, h⟩, fun ⟨hn, h⟩ => ⟨Nat.zero_le n, hn, h⟩⟩

/-- **The root claim is the peak claim, bagged.** The one equation relating
    the two claims: the root holds exactly when some peak list both is the
    prefix's compact summary and bags to it. -/
theorem compactRootClaim_iff_bag (Context : Type) (comb : Dg → Dg → Dg) (emptyRoot : Dg)
    (leafOf : Entry → Dg) (n : Nat) (r : Dg) (w : Record Entry) (ξ : Context) :
    compactRootClaim Context comb emptyRoot leafOf n r w ξ ↔
      ∃ v : List (Block × Dg), compactPrefixClaim Context comb leafOf n v w ξ ∧
        bagPeaks comb emptyRoot v = r := by
  constructor
  · rintro ⟨hab, hn, h⟩
    exact ⟨(indexedFold (compactMonoid comb) (compactMeasure leafOf) w 0 n).1, ⟨hab, hn, rfl⟩, h⟩
  · rintro ⟨v, ⟨hab, hn, hv⟩, hr⟩
    refine ⟨hab, hn, ?_⟩
    show bagPeaks comb emptyRoot (indexedFold (compactMonoid comb) (compactMeasure leafOf) w 0 n).1 = r
    rw [show (indexedFold (compactMonoid comb) (compactMeasure leafOf) w 0 n).1 = v from hv]
    exact hr

/-! ## The root scheme -/

/-- The root claim's bounded scheme: `compactPrefixScheme`'s own
    certificates — opened compact ranges over `binaryCover` — at the other
    finalizer. Only the answer changes shape; the openings do not. -/
def compactRootScheme (Context : Type) (comb : Dg → Dg → Dg) (emptyRoot : Dg) (leafOf : Entry → Dg)
    (n : Nat) (r : Dg)
    (hc : OpeningCompleteOn (compactMonoid comb) Γ Op (compactMeasure leafOf) Aligned) :
    Scheme oracle () Γ.C (compactRootClaim Context comb emptyRoot leafOf n r) :=
  windowScheme (compactMonoid comb) Γ Op binaryCover Context (compactMeasure leafOf)
    (compactRoot comb emptyRoot) 0 n r Aligned hc binaryCover_aligned

theorem compactRootScheme_snapshotSound (Context : Type) (comb : Dg → Dg → Dg) (emptyRoot : Dg)
    (leafOf : Entry → Dg) (n : Nat) (r : Dg)
    (hc : OpeningCompleteOn (compactMonoid comb) Γ Op (compactMeasure leafOf) Aligned)
    (H : OpeningSound (compactMonoid comb) Γ Op (compactMeasure leafOf)) :
    SnapshotSound (compactRootScheme Γ Op Context comb emptyRoot leafOf n r hc) :=
  windowScheme_snapshotSound (compactMonoid comb) Γ Op binaryCover Context
    (compactMeasure leafOf) (compactRoot comb emptyRoot) 0 n r Aligned hc binaryCover_aligned H

/-! ## The extension question, at the root -/

/-- **The root binds the prefix.** Two records with the same `[0, n)` root
    agree on their first `n` entries — `PeakBinding`'s statement through the
    bagging, and the hypothesis a verifier's single retained hash rests on:
    collision resistance of `comb` read through `bagPeaks` as well as
    through the peaks themselves. `entriesComb_rootBinding` below witnesses
    it satisfiable. `rootBinding_of_peakBinding` factors it into `PeakBinding`
    and `RootInjective`, but that factoring is sufficient, not necessary: the
    entries carrier satisfies `RootBinding` while failing `RootInjective`
    (`entriesComb_not_rootInjective`), because `RootBinding` quantifies only
    over honest folds of records where `RootInjective` quantifies over every
    compact range, honest or not. -/
def RootBinding (comb : Dg → Dg → Dg) (emptyRoot : Dg) (leafOf : Entry → Dg) : Prop :=
  ∀ (w₀ w₁ : Record Entry) (n : Nat), n ≤ w₀.length → n ≤ w₁.length →
    compactRoot comb emptyRoot 0 n (indexedFold (compactMonoid comb) (compactMeasure leafOf) w₀ 0 n)
      = compactRoot comb emptyRoot 0 n
        (indexedFold (compactMonoid comb) (compactMeasure leafOf) w₁ 0 n)
      → w₀.take n = w₁.take n

/-- **The root determines the peaks**: two compact ranges of the same
    window with the same root are the same range. The hash assumption in
    the shape the boundary theorem consumes — false for a `comb` with a
    collision (`compactRoot_not_nonOverRevealing`), refuted at the
    entries-concatenation carrier (`entriesComb_not_rootInjective`) and
    witnessed satisfiable at a free digest tree (`freeDigest_rootInjective`
    below); no deployed hash discharges it here, since it is the first
    grant read at this combinator, binding at the log
    (`prefix_cohesive_iff_binding`): root-collision resistance, not a
    theorem. -/
def RootInjective (comb : Dg → Dg → Dg) (emptyRoot : Dg) : Prop :=
  ∀ (a b : Nat) (l l' : List (Block × Dg)), ValidCompact l a b → ValidCompact l' a b →
    bagPeaks comb emptyRoot l = bagPeaks comb emptyRoot l' → l = l'

/-- `RootBinding` factors: the peaks bind the prefix, and the root
    determines the peaks of every window's fold (`compactFold_valid`). -/
theorem rootBinding_of_peakBinding (comb : Dg → Dg → Dg) (emptyRoot : Dg) (leafOf : Entry → Dg)
    (hpeak : PeakBinding comb leafOf) (hroot : RootInjective comb emptyRoot) :
    RootBinding comb emptyRoot leafOf :=
  fun w₀ w₁ n h₀ h₁ hr => hpeak w₀ w₁ n h₀ h₁ (hroot 0 n _ _
    (compactFold_valid comb leafOf w₀ (Nat.zero_le n) h₀)
    (compactFold_valid comb leafOf w₁ (Nat.zero_le n) h₁) hr)

/-- **An accepted root certificate at `w₀`'s own root gives `w₀ ⊑ w`** —
    `extends_of_accepted` at the root finalizer, under `RootBinding` in
    place of `PeakBinding`; the proof is the same two steps. -/
theorem extends_of_accepted_root (Context : Type) [Nonempty Context] (comb : Dg → Dg → Dg)
    (emptyRoot : Dg) (leafOf : Entry → Dg)
    (hc : OpeningCompleteOn (compactMonoid comb) Γ Op (compactMeasure leafOf) Aligned)
    (H : OpeningSound (compactMonoid comb) Γ Op (compactMeasure leafOf))
    (hinj : RootBinding comb emptyRoot leafOf)
    (w₀ w : Record Entry) (c : Cert (Peaks Dg))
    (hacc : (compactRootScheme Γ Op Context comb emptyRoot leafOf w₀.length
      (compactRoot comb emptyRoot 0 w₀.length
        (indexedFold (compactMonoid comb) (compactMeasure leafOf) w₀ 0 w₀.length)) hc).V (Γ.C w) c) :
    w₀ ⊑ w := by
  obtain ⟨ξ⟩ := (inferInstance : Nonempty Context)
  obtain ⟨hn, heq⟩ := (compactRootClaim_iff Context comb emptyRoot leafOf _ _ w ξ).mp
    (compactRootScheme_snapshotSound Γ Op Context comb emptyRoot leafOf _ _ hc H w c hacc w ξ rfl)
  have htake : w.take w₀.length = w₀ := by
    rw [hinj w w₀ w₀.length hn (Nat.le_refl _) heq, List.take_length]
  refine ⟨w.drop w₀.length, ?_⟩
  have hsplit := List.take_append_drop w₀.length w
  rw [htake] at hsplit
  exact hsplit.symm

/-! ## What the root costs: non-over-revealing becomes a hypothesis

`compact_nonOverRevealing` proved the clause outright at the peak list, from
injectivity of `Subtype.val`. At the root the same route needs
`RootInjective`, for an opener that opens compact ranges (`OpensRanges`), so
that every realized summary is a compact range of its window
(`realized_valid`). Nothing weaker is available: the counterexample below
keeps everything else honest — a binding commitment, an `OpeningSound`
opener, summaries that are genuine folds — and still refutes the clause for
a `comb` with a collision. So the `Realized` restriction, which confines the
clause to summaries some accepted certificate recombines to, does not cover
it: under a sound opener those are exactly the folds, and two folds
collide. -/

theorem compactRoot_nonOverRevealing_of_injective (comb : Dg → Dg → Dg) (emptyRoot : Dg)
    (hty : OpensRanges Op) (hroot : RootInjective comb emptyRoot) :
    NonOverRevealing (compactMonoid comb) Γ Op.openBlock (compactRoot comb emptyRoot) :=
  fun a b _ _ hm hm' h => Subtype.ext (hroot a b _ _ (realized_valid Γ Op comb hty hm)
    (realized_valid Γ Op comb hty hm') h)

/-- **The construction under the boundary theorem, at the root.**
    `compactWindow_representation` with the finalizer swapped and the one
    clause that does not come for free at the root stated as its
    hypothesis. -/
theorem compactRootWindow_representation (comb : Dg → Dg → Dg) (emptyRoot : Dg)
    (leafOf : Entry → Dg) (D : Decomposition) (P : Block → Prop)
    (hc : OpeningCompleteOn (compactMonoid comb) Γ Op (compactMeasure leafOf) P)
    (hP : ∀ a b, ∀ blk ∈ D.cover a b, P blk)
    (H : OpeningSound (compactMonoid comb) Γ Op (compactMeasure leafOf))
    (hfaithful : NonOverRevealing (compactMonoid comb) Γ Op.openBlock (compactRoot comb emptyRoot)) :
    ∃ hh : Summary (Peaks Dg) Entry, IsLocalHom (compactMonoid comb) hh ∧
      ∀ (w : Record Entry) (a b : Nat) (hab : a ≤ b) (hb : b ≤ w.length),
        windowQuery (compactMonoid comb) (compactMeasure leafOf) (compactRoot comb emptyRoot)
          a b w hab hb = compactRoot comb emptyRoot a b (hh a b w hab hb) :=
  windowScheme_representation _ Γ Op D _ (compactRoot comb emptyRoot) P hc hP H hfaithful

section HonestOpener

variable {M : Type}

/-- Under the honest opener (`Log.Window.honestOpener`) every window's fold
    is `Realized`: the single-block certificate opens and recombines to it.
    This is what makes the refutation below bite. -/
theorem honestOpener_realized (Γm : FoldMonoid M) (Γ : Factoring.Commitment (prefixGrowth Entry) Comm)
    (μ : Entry × Nat → M) (w : Record Entry) (a b : Nat) (hab : a ≤ b) (hb : b ≤ w.length) :
    Realized Γm Γ (honestOpener Γm Γ μ).openBlock a b (indexedFold Γm μ w a b) := by
  have hp : (a, b - a).1 + (a, b - a).2 ≤ w.length := by
    show a + (b - a) ≤ w.length; omega
  refine ⟨w, [((a, b - a), blockFold Γm μ w (a, b - a))], ⟨rfl, trivial⟩,
    by show a + ((b - a) + 0) = b; omega, ?_, ?_⟩
  · intro p hp'
    rw [List.mem_singleton.mp hp']
    exact ⟨w, hp, rfl, rfl⟩
  · show foldAll Γm Prod.snd [((a, b - a), blockFold Γm μ w (a, b - a))] = _
    rw [foldAll_singleton]
    show indexedFold Γm μ w a (a + (b - a)) = _
    rw [show a + (b - a) = b by omega]

end HonestOpener

/-- **`NonOverRevealing` fails at the root without a hash assumption, and
    `Realized` does not rescue it.** Over `Bool` digests with the constant
    `comb`, the honest opener, and the identity commitment, the `[0, 3)`
    folds of `[true, true, true]` and `[true, true, false]` are both
    `Realized`, both bag to `true`, and differ in their size-one peak. The
    collision is at the bagging's single `comb` step; the peaks themselves
    are honest. -/
theorem compactRoot_not_nonOverRevealing :
    ¬ NonOverRevealing (compactMonoid (fun _ _ : Bool => true)) (idCommitment (Entry := Bool))
        (honestOpener (compactMonoid (fun _ _ : Bool => true)) idCommitment
          (compactMeasure id)).openBlock
        (compactRoot (fun _ _ => true) true) := by
  intro H
  have hv1 : (indexedFold (compactMonoid (fun _ _ : Bool => true)) (compactMeasure id)
      [true, true, true] 0 3).1 = [((0, 2), true), ((2, 1), true)] := by decide +kernel
  have hv2 : (indexedFold (compactMonoid (fun _ _ : Bool => true)) (compactMeasure id)
      [true, true, false] 0 3).1 = [((0, 2), true), ((2, 1), false)] := by decide +kernel
  have h1 := honestOpener_realized (compactMonoid (fun _ _ : Bool => true)) idCommitment
    (compactMeasure id) [true, true, true] 0 3 (Nat.zero_le 3) (by decide)
  have h2 := honestOpener_realized (compactMonoid (fun _ _ : Bool => true)) idCommitment
    (compactMeasure id) [true, true, false] 0 3 (Nat.zero_le 3) (by decide)
  have hroot : compactRoot (fun _ _ => true) true 0 3
      (indexedFold (compactMonoid (fun _ _ : Bool => true)) (compactMeasure id) [true, true, true] 0 3)
      = compactRoot (fun _ _ => true) true 0 3
      (indexedFold (compactMonoid (fun _ _ : Bool => true)) (compactMeasure id) [true, true, false] 0 3) := by
    unfold compactRoot
    rw [hv1, hv2]
    rfl
  have hval := congrArg Subtype.val (H 0 3 _ _ h1 h2 hroot)
  rw [hv1, hv2] at hval
  exact absurd hval (by decide)

/-! ## A non-vacuity witness for `PeakBinding`

`PeakBinding` has a witness here, as the opener's hypotheses have
`honestOpener` (`Log.Window`). This section exhibits one, over the
plainest carrier available: the digest of a window
simply **is** the window's own entries. `leafOf e := [e]` places one entry
as its own singleton digest; `comb := (· ++ ·)` recombines two digests by
concatenation, so `compactMonoid`'s merge cascade — which reshuffles peaks
under `insertMerge`, never their order — still reads off the record's own
entries when it is done. `peakEntries` concatenates a compact range's peak
digests in list order; `compactPrefix_peakEntries_eq_slice` is the theorem
that this concatenation *is* the window it summarizes, for every fold this
carrier produces. The witness (`entriesComb_peakBinding`) is then
immediate: two records whose `[0, n)` peak lists agree concatenate to the
same entries, and that concatenation is each record's own prefix.

**What this does not show.** The witness is a satisfiability check, not a
deployable scheme: its summary is exactly as large as the window it
summarizes (`peakEntries` reproduces every entry, none compressed away),
so it carries none of the compression `compactMonoid`'s real instances buy.
Those instances pay for that compression with collision resistance of a
genuine hash `comb` — the trade the paper's strata describe. This carrier
has no such `comb` to collide, and proves nothing about any carrier that
does.

This section also carries the non-vacuity witness for `RootBinding`
(`entriesComb_rootBinding`), at the same carrier.
-/

section PeakBindingWitness

/-- Concatenate a compact range's own peak digests, in the list's own
    (ascending-offset) order — what the fold below reduces to when a
    digest already *is* the entries it covers. -/
def peakEntries : List (Block × List Entry) → List Entry
  | [] => []
  | (_, d) :: rest => d ++ peakEntries rest

theorem peakEntries_cons (p : Block × List Entry) (rest : List (Block × List Entry)) :
    peakEntries (p :: rest) = p.2 ++ peakEntries rest := rfl

theorem peakEntries_singleton (p : Block × List Entry) : peakEntries [p] = p.2 := by
  rw [peakEntries_cons]
  simp [peakEntries]

theorem peakEntries_append (l1 l2 : List (Block × List Entry)) :
    peakEntries (l1 ++ l2) = peakEntries l1 ++ peakEntries l2 := by
  induction l1 with
  | nil => simp [peakEntries]
  | cons p rest ih =>
      show p.2 ++ peakEntries (rest ++ l2) = p.2 ++ peakEntries rest ++ peakEntries l2
      rw [ih, List.append_assoc]

/-- **`insertMerge` extends the concatenation by the new item, whichever
    branch fires.** The sibling merge replaces the stack's top digest `d`
    by `comb d item.2 = d ++ item.2`, so the concatenation of the whole
    (reversed) stack is unchanged by the merge; the push branch simply
    appends `item.2` at the end. Neither branch needs `Sibling` itself in
    the equation — only to select which branch fired — which is why the
    two cases below prove the same shape of equality. -/
theorem insertMerge_reverse_append :
    ∀ (s : List (Block × List Entry)) (item : Block × List Entry),
      peakEntries (insertMerge (fun d1 d2 : List Entry => d1 ++ d2) s item).reverse
        = peakEntries s.reverse ++ item.2
  | [], item => by
      rw [insertMerge_nil]
      simp [peakEntries, peakEntries_singleton]
  | (blk, d) :: rest, item => by
      by_cases hsib : Sibling blk item.1
      · rw [insertMerge_sibling (fun d1 d2 : List Entry => d1 ++ d2) blk d rest item hsib,
          insertMerge_reverse_append rest ((blk.1, 2 * blk.2), d ++ item.2)]
        show peakEntries rest.reverse ++ (d ++ item.2)
          = peakEntries (((blk, d) :: rest).reverse) ++ item.2
        rw [List.reverse_cons, peakEntries_append, peakEntries_singleton, List.append_assoc]
      · rw [insertMerge_not_sibling (fun d1 d2 : List Entry => d1 ++ d2) blk d rest item hsib]
        show peakEntries (item :: (blk, d) :: rest).reverse
          = peakEntries ((blk, d) :: rest).reverse ++ item.2
        rw [List.reverse_cons, peakEntries_append, peakEntries_singleton]

theorem foldlInsertMerge_reverse_append :
    ∀ (l s : List (Block × List Entry)),
      peakEntries (l.foldl (insertMerge (fun d1 d2 : List Entry => d1 ++ d2)) s).reverse
        = peakEntries s.reverse ++ peakEntries l
  | [], s => by simp [peakEntries]
  | item :: tl, s => by
      rw [List.foldl_cons,
        foldlInsertMerge_reverse_append tl (insertMerge (fun d1 d2 : List Entry => d1 ++ d2) s item),
        insertMerge_reverse_append s item]
      show peakEntries s.reverse ++ item.2 ++ peakEntries tl
        = peakEntries s.reverse ++ peakEntries (item :: tl)
      rw [peakEntries_cons, List.append_assoc]

/-- **`merge` is concatenation, read through `peakEntries`.** The carry
    cascade `merge` runs never drops or reorders a digest — it only ever
    recombines two adjacent ones by `comb` — so at this `comb` the whole
    operation is exactly `List.append` of the two lists' own concatenated
    entries. -/
theorem merge_peakEntries (l l' : List (Block × List Entry)) :
    peakEntries (merge (fun d1 d2 : List Entry => d1 ++ d2) l l')
      = peakEntries l ++ peakEntries l' := by
  show peakEntries (l'.foldl (insertMerge (fun d1 d2 : List Entry => d1 ++ d2)) l.reverse).reverse
    = peakEntries l ++ peakEntries l'
  rw [foldlInsertMerge_reverse_append l' l.reverse, List.reverse_reverse]

/-- **The fold reconstructs the slice, in width form.** Induction on the
    width: the empty window concatenates to nothing, and one more entry
    concatenates one more entry — `slice_succ` read backwards. -/
theorem compactFold_peakEntries_aux (w : Record Entry) (a : Nat) :
    ∀ n, a + n ≤ w.length →
      peakEntries (indexedFold (compactMonoid (fun d1 d2 : List Entry => d1 ++ d2))
        (compactMeasure (fun e : Entry => [e])) w a (a + n)).1 = slice w a (a + n)
  | 0, _ => by
      show peakEntries (indexedFold (compactMonoid (fun d1 d2 : List Entry => d1 ++ d2))
        (compactMeasure (fun e : Entry => [e])) w a a).1 = slice w a a
      rw [indexedFold_self, slice_self]
      rfl
  | n + 1, hb => by
      show peakEntries (indexedFold (compactMonoid (fun d1 d2 : List Entry => d1 ++ d2))
        (compactMeasure (fun e : Entry => [e])) w a (a + n + 1)).1 = slice w a (a + n + 1)
      rw [indexedFold_succ _ _ w (Nat.le_add_right a n) (by omega)]
      show peakEntries (merge _ _ [((a + n, 1), [w[a + n]'(by omega)])]) = _
      rw [merge_peakEntries, compactFold_peakEntries_aux w a n (by omega), peakEntries_singleton,
        slice_succ w (Nat.le_add_right a n) (by omega)]

/-- **The prefix's compact summary determines the prefix.** Over this
    carrier, a window's peak list concatenates back to exactly the entries
    it covers. -/
theorem compactPrefix_peakEntries_eq_slice (w : Record Entry) (a b : Nat) (hab : a ≤ b)
    (hb : b ≤ w.length) :
    peakEntries (indexedFold (compactMonoid (fun d1 d2 : List Entry => d1 ++ d2))
        (compactMeasure (fun e : Entry => [e])) w a b).1 = slice w a b := by
  obtain ⟨n, rfl⟩ := Nat.le.dest hab
  exact compactFold_peakEntries_aux w a n hb

/-- **`PeakBinding` is satisfiable.** Two records whose `[0, n)` compact
    summaries agree, over the digest type `List Entry` with `leafOf e :=
    [e]` and `comb := (· ++ ·)`, agree on their first `n` entries: each
    summary's peaks concatenate to exactly that prefix
    (`compactPrefix_peakEntries_eq_slice`), so equal summaries give equal
    concatenations, i.e. equal prefixes. This is the non-vacuity witness
    the section doc above promises, and that doc states what it does *not*
    show: the carrier does not compress, so nothing here bears on any
    carrier that does. -/
theorem entriesComb_peakBinding :
    PeakBinding (Dg := List Entry) (fun d1 d2 : List Entry => d1 ++ d2) (fun e : Entry => [e]) := by
  intro w₀ w₁ n h₀ h₁ heq
  have h0 := compactPrefix_peakEntries_eq_slice w₀ 0 n (Nat.zero_le n) h₀
  have h1 := compactPrefix_peakEntries_eq_slice w₁ 0 n (Nat.zero_le n) h₁
  have hslice : slice w₀ 0 n = slice w₁ 0 n := by rw [← h0, ← h1, heq]
  simpa [slice] using hslice

/-- **Bagging this carrier's peaks is exactly `peakEntries`.** `bagPeaks`'s
    empty and singleton cases already return `emptyRoot`/the lone digest
    verbatim, matching `peakEntries`'s own base cases, and the cons-cons
    case bags by the same `comb := (· ++ ·)` that `peakEntries` folds by —
    so the two coincide on every peak list. -/
theorem bagPeaks_append_eq_peakEntries :
    ∀ l : List (Block × List Entry),
      bagPeaks (fun d1 d2 : List Entry => d1 ++ d2) [] l = peakEntries l
  | [] => rfl
  | [(_, d)] => by simp [bagPeaks, peakEntries]
  | p :: q :: rest => by
      show p.2 ++ bagPeaks (fun d1 d2 : List Entry => d1 ++ d2) [] (q :: rest)
        = p.2 ++ peakEntries (q :: rest)
      rw [bagPeaks_append_eq_peakEntries (q :: rest)]

/-- **`RootBinding` is satisfiable.** At this carrier the root is
    `peakEntries`'s own concatenation (`bagPeaks_append_eq_peakEntries`),
    so two `[0, n)` roots agreeing forces the peak lists' concatenations to
    agree, and `compactPrefix_peakEntries_eq_slice` reads that back as
    equal prefixes — `entriesComb_peakBinding`'s argument, one layer
    further up, through the bagging. This is the non-vacuity witness for
    `RootBinding` itself, and it makes `rootBinding_of_peakBinding` a
    sufficient route, not a necessary one: this carrier satisfies
    `RootBinding` directly while failing `RootInjective`
    (`entriesComb_not_rootInjective` below), because `RootBinding`
    quantifies only over honest folds of records and `RootInjective` over
    every compact range, honest or not. Like `entriesComb_peakBinding`,
    this is a satisfiability check at a carrier with nothing to compress,
    never a scheme to deploy. -/
theorem entriesComb_rootBinding :
    RootBinding (Dg := List Entry) (fun d1 d2 : List Entry => d1 ++ d2) []
      (fun e : Entry => [e]) := by
  intro w₀ w₁ n h₀ h₁ heq
  have h0 := compactPrefix_peakEntries_eq_slice w₀ 0 n (Nat.zero_le n) h₀
  have h1 := compactPrefix_peakEntries_eq_slice w₁ 0 n (Nat.zero_le n) h₁
  simp only [compactRoot, bagPeaks_append_eq_peakEntries] at heq
  have hslice : slice w₀ 0 n = slice w₁ 0 n := by rw [← h0, ← h1, heq]
  simpa [slice] using hslice

end PeakBindingWitness

/-! ## `RootInjective` does not transfer to this carrier

Bagging this carrier's peaks by `comb := (· ++ ·)` is *not* injective on
the compact ranges of a window, for a structural reason that has nothing
to do with any hash collision: `ValidCompact` constrains a compact range's
**block list** — offsets, lengths, alignment — but places no constraint
whatever on a peak's **digest**. The two peaks of a `[0, 3)` range (sizes
`2` and `1`, forced by the canonical decomposition, irrespective of any
digest) can carry *any* `List Entry` values at all, including ones whose
lengths do not match the blocks they sit under. So three entries can be
split across the two peaks two different ways that concatenate to the same
list — `[e], [e, e]` and `[e, e], [e]` both bag to `[e, e, e]` — giving two
distinct compact ranges with the same root. This is not the
`compactRoot_not_nonOverRevealing` failure mode (a genuine collision of
`comb` on honestly-folded digests): it fails even granting `comb` itself
injective, because the *dishonest* compact ranges — digests no
fold ever produces — are exactly what `RootInjective` is required to
distinguish and `PeakBinding` above was never asked to.

This refutes THIS CARRIER's bagging, never the hypothesis: the section
below exhibits `freeDigest_rootInjective`, a carrier that does satisfy it.
-/

section RootInjectiveNonWitness

/-- **`RootInjective` fails for the entries-concatenation carrier.** `Dg`
    here is `List Unit`, standing in for `List Entry` at any inhabited
    `Entry` — the argument needs only that *some* entry exists, not which
    one. Two compact ranges of `[0, 3)`, splitting the same three entries
    across the same two blocks (`(0, 2)` and `(2, 1)`) two different ways,
    bag to the same root and are not equal. -/
theorem entriesComb_not_rootInjective :
    ¬ RootInjective (Dg := List Unit) (fun d1 d2 : List Unit => d1 ++ d2) ([] : List Unit) := by
  have halignBlocks : ∀ blk ∈ ([(0, 2), (2, 1)] : List Block), Log.Window.Aligned blk := by
    intro blk hblk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hblk
    rcases hblk with rfl | rfl
    · exact Or.inr ⟨1, 0, by decide⟩
    · exact Or.inr ⟨0, 2, by decide⟩
  have hx : ValidCompact ([((0, 2), ([()] : List Unit)),
      ((2, 1), ([(), ()] : List Unit))] : List (Block × List Unit)) 0 3 :=
    ⟨by decide, ⟨rfl, rfl, trivial⟩, by decide, by decide, halignBlocks, ⟨by decide, trivial⟩⟩
  have hy : ValidCompact ([((0, 2), ([(), ()] : List Unit)),
      ((2, 1), ([()] : List Unit))] : List (Block × List Unit)) 0 3 :=
    ⟨by decide, ⟨rfl, rfl, trivial⟩, by decide, by decide, halignBlocks, ⟨by decide, trivial⟩⟩
  intro H
  exact absurd (H 0 3 _ _ hx hy rfl) (by decide)

end RootInjectiveNonWitness

/-! ## `RootInjective` is satisfiable

`entriesComb_not_rootInjective` refuted one carrier; it left the hypothesis
itself unexamined. `Log.CompactRange.ValidCompact.blocks_unique`
closes that question at the source: two compact ranges of the same
`[a, b)` always share a block list, so *any* combiner whose bagging can
recover the digests at that shared shape makes `RootInjective` hold. A
free binary tree does exactly that — `FreeDigest.node`'s own constructor
injectivity, nothing about hashes or collision resistance, peels one
digest at a time off two bags built from the same blocks.

**What this does not show**, exactly as the `PeakBinding` witness above
does not: `FreeDigest` is a satisfiability check, never a scheme anyone
would deploy. It carries no compression at all — a free syntax tree of
digests is isomorphic to the block structure it records, so its "root" is
as large as everything beneath it, and a commitment to it commits to
nothing smaller than the record. Its non-compression is less visible than
the entries-carrier's, which is transparently the entries themselves, and
so is worth stating rather than leaving to be noticed. What it settles is
the one question a hypothesis with no instance cannot answer: whether the
theorems carrying `RootInjective` say anything at all. They do. A
deployable carrier buys compression and pays for it in collision
resistance, which is the trade the strata describe and which no witness
here discharges. -/

section RootInjectiveWitness

/-- A free binary tree of digests, plus a distinguished empty tree: the
    plainest carrier whose `node` never collides except with itself, and
    whose `leaf`/`empty` constructors let it stand in for `compactMeasure`'s
    own leaf/empty shape (`leafOf := FreeDigest.leaf`,
    `emptyRoot := FreeDigest.empty`) — a genuine instantiation, not merely
    an abstract type with nothing to fold. -/
inductive FreeDigest (Entry : Type) where
  | leaf : Entry → FreeDigest Entry
  | node : FreeDigest Entry → FreeDigest Entry → FreeDigest Entry
  | empty : FreeDigest Entry

/-- **Bagging through `FreeDigest.node` recovers the digest list**, given
    the block list already agrees — so the two peak lists share the same
    `[]`/singleton/longer shape at every step, and `node`'s own constructor
    injectivity (`injection`) peels one digest at a time off the matching
    shapes. -/
theorem bagPeaks_freeDigest_inj {Entry : Type} :
    ∀ {l₁ l₂ : List (Block × FreeDigest Entry)}, l₁.map Prod.fst = l₂.map Prod.fst →
      bagPeaks FreeDigest.node FreeDigest.empty l₁ = bagPeaks FreeDigest.node FreeDigest.empty l₂ →
      l₁ = l₂ := by
  intro l₁
  induction l₁ with
  | nil =>
      intro l₂ hmap _
      cases l₂ with
      | nil => rfl
      | cons p rest => simp at hmap
  | cons p t ih =>
      intro l₂ hmap hbag
      cases t with
      | nil =>
          cases l₂ with
          | nil => simp at hmap
          | cons p' rest' =>
              cases rest' with
              | nil =>
                  have hfst : p.1 = p'.1 := by simpa using hmap
                  have hsnd : p.2 = p'.2 := hbag
                  have hpeq : p = p' := by
                    obtain ⟨b1, d1⟩ := p
                    obtain ⟨b2, d2⟩ := p'
                    simp only [Prod.mk.injEq]
                    exact ⟨hfst, hsnd⟩
                  rw [hpeq]
              | cons p2' rest'' => simp at hmap
      | cons p2 rest =>
          cases l₂ with
          | nil => simp at hmap
          | cons p' rest' =>
              cases rest' with
              | nil => simp at hmap
              | cons p2' rest'' =>
                  simp only [List.map_cons, List.cons.injEq] at hmap
                  obtain ⟨hfst, hfst2, htailraw⟩ := hmap
                  have htail : (p2 :: rest).map Prod.fst = (p2' :: rest'').map Prod.fst := by
                    simp only [List.map_cons, List.cons.injEq]
                    exact ⟨hfst2, htailraw⟩
                  injection hbag with hsnd htailbag
                  have htaileq := ih htail htailbag
                  have hpeq : p = p' := by
                    obtain ⟨b1, d1⟩ := p
                    obtain ⟨b2, d2⟩ := p'
                    simp only [Prod.mk.injEq]
                    exact ⟨hfst, hsnd⟩
                  rw [hpeq, htaileq]

/-- **`RootInjective` is satisfiable.** Two compact ranges of the same
    `[a, b)` share a block list (`ValidCompact.blocks_unique`), and bagging
    that shared shape through `FreeDigest.node` recovers the digests at
    each peak (`bagPeaks_freeDigest_inj`) — together, the compact range
    itself. So the hypothesis `rootBinding_of_peakBinding` and
    `compactRoot_nonOverRevealing_of_injective` carry is not satisfiable by
    *nothing*; `entriesComb_not_rootInjective` above only ruled out one
    particular (non-injective) combiner. -/
theorem freeDigest_rootInjective (Entry : Type) :
    RootInjective (Dg := FreeDigest Entry) FreeDigest.node FreeDigest.empty :=
  fun _ _ _ _ hl hl' hroot => bagPeaks_freeDigest_inj (ValidCompact.blocks_unique hl hl') hroot

end RootInjectiveWitness

end Log.Consistency

open Factoring

/-! ## An instance of the count's cost -/

/-- The cost bound's hypotheses are met by the honest opener over the
    identity commitment and the binary cover: an accepted count certificate
    costs at most the cover's openings times `log₂ (b − a) + 1` bits. -/
example (p : Nat → Bool) (a b : Nat) (w : Record Nat) (c : Log.Boundary.Cert Nat)
    (hacc : (Log.Window.windowScheme Log.countMonoid Log.idCommitment
      (Log.Window.honestOpener _ Log.idCommitment (Log.Window.countMeasure p))
      Log.Window.binaryCover Bool (Log.Window.countMeasure p) (fun _ _ n => n)
      a b 3 (fun _ => True) (fun w _ _ hp => ⟨w, hp, rfl, rfl⟩) (fun _ _ _ _ => trivial)).V
      (Log.idCommitment.C w) c) :
    Log.Window.certCost (fun n => Nat.log2 n + 1) c ≤
      Log.Window.binaryCover.bound a b * (Nat.log2 (b - a) + 1) :=
  Log.Window.count_certCost Log.idCommitment _ p _ Bool (fun _ _ n => n) a b 3 _ _
    (fun _ _ _ _ => trivial) (Log.Window.honestOpener_sound _ _ _) w c hacc
