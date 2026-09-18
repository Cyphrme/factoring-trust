import Instance.PositionalWindow

/-!
# Instance.Consistency — the consistency-style claim, exhibited as a member

`Witness.PositionalBoundary.compactMonoid` proved the compact range a
positional monoid, `compactRange_prefix_le` bounded its prefix form, and
`Instance.PositionalWindow.compactWindow_representation` put the
construction under the boundary theorem — but nothing in the tree yet
*stated*, as a claim with a scheme, that a consistency-style assertion is
one of the calculus's claims. This module states it twice, at two
finalizers: the peak list (`compactPrefixClaim`), which is what the algebra
computes, and the single root digest (`compactRootClaim`), which is what a
Certificate Transparency verifier holds. The second is the first with the
peaks bagged, and the last section prices the bagging exactly.

## The claim

`compactPrefixClaim … n v`: **the first `n` entries of the record commit to
the compact summary `v`** — the positional fold of `[0, n)` under
`compactMonoid`, finalized to its own peak list (`compactFinalize`), equals
`v`. It is `positionalWindowClaim` at `a := 0`, exactly as `Instance.Window.
prefixScheme` is `windowScheme` at `a := 0` — the prefix specialization of
the window claim, positionally. `compactPrefixClaim_iff` reads it back in
the one-witness shape `Instance.QueryProof.queryClaim` takes.

## The scheme, and two bounds that are not one

`compactPrefixScheme` is `positionalWindowScheme` over `binaryCover` at
`compactMonoid`/`compactMeasure`, complete on `Aligned` blocks exactly as
`prefixScheme` is; `compactPrefixScheme_snapshotSound` and
`_enduringSound` discharge its soundness from `OpeningSound` alone, the
same hypothesis `prefixScheme` carries.

The prefix form `Nat.log2 n + 1` is attained twice, by two different
theorems about two different lists, proved from different facts; nothing
here relates the values a certificate opens to the peaks its summary holds:

* `compactPrefixScheme_certLen` — the certificate holds at most
  `Nat.log2 n + 1` **block openings**. This is a fact about the
  decomposition, `binaryCover_prefix_bound`, and mentions no monoid: the
  same count `prefixScheme_certLen` publishes for the flat scheme.
* `compactPrefixScheme_summaryLen` — the **summary** an accepted
  certificate recombines to holds at most `Nat.log2 n + 1` peaks. This is a
  fact about the carrier, `compactRange_prefix_le`, read off the
  recombined value's own type `CompactRange Dg 0 n`. It needs neither
  opening hypothesis: whatever the certificate opened, its recombination
  *is* a compact range of `[0, n)`, so the peak list it finalizes to is
  bounded before soundness is consulted. `compactPrefixClaim_summaryLen`
  is the same bound at the claim itself.

The flat scheme has only the first bound, because its summary is a single
`M` whose size the calculus does not see. The positional scheme's summary is
a list, and the second bound is what makes "the summary is short" a theorem
rather than a description.

## The extension question, reduced — and what the reduction is not

Certificate Transparency's consistency proof answers "does the record
committing to `h₀` extend to the record committing to `h`" — in this
development's own vocabulary, `EonEalm.Commitment.VC h₀ h π`. The reduction
to the claim above is `extends_of_accepted`: a verifier who retained the
compact summary of an earlier record `w₀` asks the `[0, w₀.length)` claim
at that summary against the *current* commitment `Γ.C w`, and an accepted
certificate gives `w₀ ⊑ w`. Its proof is two steps, and only the first is
this module's. `compactPrefixScheme_snapshotSound` gives that the current
record's own `[0, n)` summary *is* the retained one. The step from there to
"the current record's first `n` entries *are* `w₀`" is the hypothesis
`PeakBinding` the theorem carries explicitly: two records with the same
`[0, n)` compact summary agree on their first `n` entries —
`EonEalm.NoCollision`, in `Core.CollisionExtraction`'s sense, of the prefix
summary. That is a property of the digest, not of any scheme, and it is the
same step by which a root hash is a commitment at all. The calculus proves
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
`compactRoot` is that fold as a finalizer over `CompactRange`. The scheme
already took `finalize` as a parameter, so the root claim
(`compactRootClaim`), its scheme, both soundness theorems and the opening
bound are the peak versions at the other finalizer, unchanged in proof; the
summary bound collapses to "one digest, bagged from at most `log₂ n + 1`
peaks" (`compactRootClaim_summaryLen`). The extension question restates
verbatim (`extends_of_accepted_root`) under `RootBinding`, the root's own
prefix-injectivity, which `rootBinding_of_peakBinding` factors as
`PeakBinding` plus injectivity of the bagging — collision resistance of
`comb` read through the fold — and which nothing here discharges.

What the root costs is one clause of the boundary theorem. At the peak
list, `NonOverRevealing` held outright: the finalizer was `Subtype.val`,
injective. The bagging is not injective without a hash assumption, and the
`Realized` restriction does not rescue it: `compactRoot_not_nonOverRevealing`
exhibits, over a *binding* commitment with an opener that is `OpeningSound`
(`honestOpener`), two honest `[0, 3)` folds with the same root and different
peaks — a constant `comb`, so a collision at the bagging's single `comb`
step. So under the root the clause is a hypothesis (`RootInjective`, which
`compactRoot_nonOverRevealing_of_injective` turns into the clause), and
`compactRootWindow_representation` carries it. The claim's *membership* —
scheme, soundness, bounds — never needed the clause; only its place under
the representation theorem does.
-/

namespace Instance.Consistency

open EonEalm
open Instance.QueryProof
open Instance.Window (Block Aligned Consecutive Decomposition binaryCover binaryCover_aligned
  binaryCover_prefix_bound)
open Instance.PositionalWindow
open Witness.Positional
open Witness.PositionalBoundary (CompactRange compactMonoid compactMeasure compactRange_prefix_le
  Cert sumLen Realized NonOverRevealing nonOverRevealing_of_injective)

variable {Entry Comm Dg : Type}

/-! ## The claim -/

/-- **The first `n` entries of the record commit to the compact summary
    `v`.** The positional fold of `[0, n)` under `compactMonoid`, finalized
    to its peak list, equals `v` — `positionalWindowClaim` at `a := 0`, the
    positional counterpart of `Instance.Window.windowClaim … 0 b`, which
    `queryClaim_eq_windowClaim` identifies with `queryClaim`. -/
def compactPrefixClaim (Context : Type) (comb : Dg → Dg → Dg) (leafOf : Entry → Dg) (n : Nat)
    (v : List (Block × Dg)) : Claim Entry Context :=
  positionalWindowClaim (compactMonoid comb) Context (compactMeasure leafOf) compactFinalize 0 n v

/-- The claim in `queryClaim`'s one-witness shape: `n` is available, and the
    prefix fold's peak list is `v`. The window claim's `0 ≤ n` witness is
    a proof of a `Prop`, so the fold does not depend on which one is
    supplied. -/
theorem compactPrefixClaim_iff (Context : Type) (comb : Dg → Dg → Dg) (leafOf : Entry → Dg)
    (n : Nat) (v : List (Block × Dg)) (w : Record Entry) (ξ : Context) :
    compactPrefixClaim Context comb leafOf n v w ξ ↔
      ∃ hn : n ≤ w.length,
        (positionalFold (compactMonoid comb) (compactMeasure leafOf) w 0 n (Nat.zero_le n) hn).1
          = v := by
  constructor
  · rintro ⟨_, hn, h⟩
    exact ⟨hn, h⟩
  · rintro ⟨hn, h⟩
    exact ⟨Nat.zero_le n, hn, h⟩

/-- Whenever the claim holds, the summary it names is short: at most
    `Nat.log2 n + 1` peaks — `compactRange_prefix_le` at the fold's own
    value, the bound `compactRange_length_le` would put at `2 · log₂ n + 1`
    collapsing because the window is a prefix. -/
theorem compactPrefixClaim_summaryLen (Context : Type) (comb : Dg → Dg → Dg) (leafOf : Entry → Dg)
    (n : Nat) (v : List (Block × Dg)) (w : Record Entry) (ξ : Context)
    (hφ : compactPrefixClaim Context comb leafOf n v w ξ) :
    v.length ≤ Nat.log2 n + 1 := by
  obtain ⟨_, _, heq⟩ := hφ
  rw [← heq]
  exact compactRange_prefix_le _

/-! ## The scheme -/

variable (Γ : Commitment Entry Comm) (Op : Instance.PositionalWindow.BlockOpener Comm (CompactRange Dg))

/-- The claim's bounded scheme: `positionalWindowScheme` over `binaryCover`
    at the compact-range monoid and measure, complete on `Aligned` blocks
    exactly as `Instance.Window.prefixScheme` is (`binaryCover`'s own blocks
    are aligned, `binaryCover_aligned`, so a Merkle-tree opener need only
    open those). -/
def compactPrefixScheme (Context : Type) (comb : Dg → Dg → Dg) (leafOf : Entry → Dg) (n : Nat)
    (v : List (Block × Dg))
    (hc : Instance.PositionalWindow.OpeningCompleteOn (compactMonoid comb) Γ Op
      (compactMeasure leafOf) Aligned) :
    Scheme Γ (compactPrefixClaim Context comb leafOf n v) :=
  positionalWindowScheme (compactMonoid comb) Γ Op binaryCover Context (compactMeasure leafOf)
    compactFinalize 0 n v Aligned hc binaryCover_aligned

theorem compactPrefixScheme_snapshotSound (Context : Type) (comb : Dg → Dg → Dg)
    (leafOf : Entry → Dg) (n : Nat) (v : List (Block × Dg))
    (hc : Instance.PositionalWindow.OpeningCompleteOn (compactMonoid comb) Γ Op
      (compactMeasure leafOf) Aligned)
    (H : Instance.PositionalWindow.OpeningSound (compactMonoid comb) Γ Op (compactMeasure leafOf)) :
    SnapshotSound (compactPrefixScheme Γ Op Context comb leafOf n v hc) :=
  positionalWindowScheme_snapshotSound (compactMonoid comb) Γ Op binaryCover Context
    (compactMeasure leafOf) compactFinalize 0 n v Aligned hc binaryCover_aligned H

theorem compactPrefixScheme_enduringSound (Context : Type) (comb : Dg → Dg → Dg)
    (leafOf : Entry → Dg) (n : Nat) (v : List (Block × Dg))
    (hc : Instance.PositionalWindow.OpeningCompleteOn (compactMonoid comb) Γ Op
      (compactMeasure leafOf) Aligned)
    (H : Instance.PositionalWindow.OpeningSound (compactMonoid comb) Γ Op (compactMeasure leafOf)) :
    EnduringSound (compactPrefixScheme Γ Op Context comb leafOf n v hc) :=
  positionalWindowScheme_enduringSound (compactMonoid comb) Γ Op binaryCover Context
    (compactMeasure leafOf) compactFinalize 0 n v Aligned hc binaryCover_aligned H

/-! ## The two bounds -/

/-- **`Nat.log2 n + 1` block openings.** An accepted certificate's blocks are
    `binaryCover.cover 0 n` by `V`'s own first conjunct, and
    `binaryCover_prefix_bound` counts them — structural, needing neither
    `H` nor `hc`, and the same count `prefixScheme_certLen` publishes: the
    number of openings is a fact about the decomposition, not the monoid.
    Not routed through `positionalWindowScheme_certLen`, whose
    `binaryCover.bound 0 n` is the loose `2 · log₂ n + 2`; the tight prefix
    form needs the sharper route, exactly as `prefixScheme_certLen` does. -/
theorem compactPrefixScheme_certLen (Context : Type) (comb : Dg → Dg → Dg) (leafOf : Entry → Dg)
    (n : Nat) (v : List (Block × Dg))
    (hc : Instance.PositionalWindow.OpeningCompleteOn (compactMonoid comb) Γ Op
      (compactMeasure leafOf) Aligned)
    (h : Comm) (c : List (Σ blk : Block, CompactRange Dg blk.1 (blk.1 + blk.2)))
    (hacc : (compactPrefixScheme Γ Op Context comb leafOf n v hc).V h c) :
    c.length ≤ Nat.log2 n + 1 := by
  obtain ⟨hmap, _, _⟩ := hacc
  have hlen : c.length = (binaryCover.cover 0 n).length := by
    have := congrArg List.length hmap
    simpa using this
  rw [hlen]
  exact binaryCover_prefix_bound n

/-- **`Nat.log2 n + 1` peaks in the summary.** The value an accepted
    certificate recombines to has type `CompactRange Dg 0 n`, and
    `compactRange_prefix_le` bounds every inhabitant of that type; the
    claimed `v` is its peak list. Structural in the same sense as the
    openings bound — no soundness consulted — but about the carrier rather
    than the decomposition, which is why the flat scheme has no
    counterpart. -/
theorem compactPrefixScheme_summaryLen (Context : Type) (comb : Dg → Dg → Dg)
    (leafOf : Entry → Dg) (n : Nat) (v : List (Block × Dg))
    (hc : Instance.PositionalWindow.OpeningCompleteOn (compactMonoid comb) Γ Op
      (compactMeasure leafOf) Aligned)
    (h : Comm) (c : List (Σ blk : Block, CompactRange Dg blk.1 (blk.1 + blk.2)))
    (hacc : (compactPrefixScheme Γ Op Context comb leafOf n v hc).V h c) :
    v.length ≤ Nat.log2 n + 1 := by
  obtain ⟨_, _, _, _, hfin⟩ := hacc
  rw [← hfin]
  exact compactRange_prefix_le _

/-! ## The extension question, reduced -/

/-- **The peak summary binds the prefix.** Two records with the same
    `[0, n)` compact summary agree on their first `n` entries — the digest's
    `NoCollision` read at a prefix. A property of `comb` and `leafOf`, not of
    any scheme; the effective stratum's hypothesis, named where it is used
    and discharged nowhere in this module. -/
def PeakBinding (comb : Dg → Dg → Dg) (leafOf : Entry → Dg) : Prop :=
  ∀ (w₀ w₁ : Record Entry) (n : Nat) (h₀ : n ≤ w₀.length) (h₁ : n ≤ w₁.length),
    (positionalFold (compactMonoid comb) (compactMeasure leafOf) w₀ 0 n (Nat.zero_le n) h₀).1
      = (positionalFold (compactMonoid comb) (compactMeasure leafOf) w₁ 0 n (Nat.zero_le n) h₁).1
      → w₀.take n = w₁.take n

/-- **An accepted prefix certificate at `w₀`'s own summary gives `w₀ ⊑ w`.**
    Soundness (`H`, through `compactPrefixScheme_snapshotSound`) supplies
    that `w`'s `[0, w₀.length)` summary is `w₀`'s; `PeakBinding` carries
    that equality to the entries. `Nonempty Context` only instantiates the
    `Determined` claim once, as `queryClaim_hnp` does. -/
theorem extends_of_accepted (Context : Type) [Nonempty Context] (comb : Dg → Dg → Dg)
    (leafOf : Entry → Dg)
    (hc : Instance.PositionalWindow.OpeningCompleteOn (compactMonoid comb) Γ Op
      (compactMeasure leafOf) Aligned)
    (H : Instance.PositionalWindow.OpeningSound (compactMonoid comb) Γ Op (compactMeasure leafOf))
    (hinj : PeakBinding comb leafOf)
    (w₀ w : Record Entry) (c : List (Σ blk : Block, CompactRange Dg blk.1 (blk.1 + blk.2)))
    (hacc : (compactPrefixScheme Γ Op Context comb leafOf w₀.length
      (positionalFold (compactMonoid comb) (compactMeasure leafOf) w₀ 0 w₀.length
        (Nat.zero_le _) (Nat.le_refl _)).1 hc).V (Γ.C w) c) :
    w₀ ⊑ w := by
  obtain ⟨ξ⟩ := (inferInstance : Nonempty Context)
  obtain ⟨hn, heq⟩ := (compactPrefixClaim_iff Context comb leafOf _ _ w ξ).mp
    (compactPrefixScheme_snapshotSound Γ Op Context comb leafOf _ _ hc H w c hacc ξ)
  have htake : w.take w₀.length = w₀ := by
    rw [hinj w w₀ w₀.length hn (Nat.le_refl _) heq, List.take_length]
  refine ⟨w.drop w₀.length, ?_⟩
  have hsplit := List.take_append_drop w₀.length w
  rw [htake] at hsplit
  exact hsplit.symm

/-! ## The root: one digest -/

/-- **Bag a peak list into one digest, right-nested**: `comb p₁ (comb p₂ (…
    (comb pₖ₋₁ pₖ)))`, the last peak the base, `emptyRoot` the value of no
    peaks at all. The order is part of the protocol, and this one is chosen
    to be RFC 6962 §2.1's `MTH` read on a prefix's peak list: that
    definition splits `D[0:n]` at `k`, the largest power of two below `n`,
    into `MTH(D[0:k])` and `MTH(D[k:n])`. When `n` is not a power of two,
    `[0, k)` is the prefix range's first peak (a prefix's peaks descend from
    its head — the argument inside `compactRange_prefix_le`), so the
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
    `positionalWindowClaim`'s `finalize` parameter left open, filled with
    what a Certificate Transparency verifier holds. -/
def compactRoot (comb : Dg → Dg → Dg) (emptyRoot : Dg) {a b : Nat} (m : CompactRange Dg a b) :
    Dg :=
  bagPeaks comb emptyRoot m.1

/-- **The first `n` entries of the record commit to the root `r`.**
    `positionalWindowClaim` at `a := 0` under `compactMonoid`, finalized by
    `compactRoot` — `compactPrefixClaim` at the other finalizer. -/
def compactRootClaim (Context : Type) (comb : Dg → Dg → Dg) (emptyRoot : Dg) (leafOf : Entry → Dg)
    (n : Nat) (r : Dg) : Claim Entry Context :=
  positionalWindowClaim (compactMonoid comb) Context (compactMeasure leafOf)
    (compactRoot comb emptyRoot) 0 n r

/-- The root claim in `queryClaim`'s one-witness shape. -/
theorem compactRootClaim_iff (Context : Type) (comb : Dg → Dg → Dg) (emptyRoot : Dg)
    (leafOf : Entry → Dg) (n : Nat) (r : Dg) (w : Record Entry) (ξ : Context) :
    compactRootClaim Context comb emptyRoot leafOf n r w ξ ↔
      ∃ hn : n ≤ w.length,
        compactRoot comb emptyRoot
          (positionalFold (compactMonoid comb) (compactMeasure leafOf) w 0 n (Nat.zero_le n) hn)
          = r := by
  constructor
  · rintro ⟨_, hn, h⟩
    exact ⟨hn, h⟩
  · rintro ⟨hn, h⟩
    exact ⟨Nat.zero_le n, hn, h⟩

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
    exact ⟨(positionalFold (compactMonoid comb) (compactMeasure leafOf) w 0 n hab hn).1,
      ⟨hab, hn, rfl⟩, h⟩
  · rintro ⟨v, ⟨hab, hn, hv⟩, hr⟩
    refine ⟨hab, hn, ?_⟩
    show bagPeaks comb emptyRoot
      (positionalFold (compactMonoid comb) (compactMeasure leafOf) w 0 n hab hn).1 = r
    rw [show (positionalFold (compactMonoid comb) (compactMeasure leafOf) w 0 n hab hn).1 = v
      from hv]
    exact hr

/-- **One digest, bagged from at most `Nat.log2 n + 1` peaks.** The summary
    is a single `Dg` by type, so there is no length to bound; what
    `compactPrefixClaim_summaryLen` becomes is a bound on what the root is
    bagged *from* — the recomputation a verifier performs to check it. -/
theorem compactRootClaim_summaryLen (Context : Type) (comb : Dg → Dg → Dg) (emptyRoot : Dg)
    (leafOf : Entry → Dg) (n : Nat) (r : Dg) (w : Record Entry) (ξ : Context)
    (hφ : compactRootClaim Context comb emptyRoot leafOf n r w ξ) :
    ∃ v : List (Block × Dg), v.length ≤ Nat.log2 n + 1 ∧ bagPeaks comb emptyRoot v = r := by
  obtain ⟨v, hv, hr⟩ := (compactRootClaim_iff_bag Context comb emptyRoot leafOf n r w ξ).mp hφ
  exact ⟨v, compactPrefixClaim_summaryLen Context comb leafOf n v w ξ hv, hr⟩

/-! ## The root scheme -/

/-- The root claim's bounded scheme: `compactPrefixScheme`'s own
    certificates — opened compact ranges over `binaryCover` — at the other
    finalizer. Only the answer changes shape; the openings do not. -/
def compactRootScheme (Context : Type) (comb : Dg → Dg → Dg) (emptyRoot : Dg) (leafOf : Entry → Dg)
    (n : Nat) (r : Dg)
    (hc : Instance.PositionalWindow.OpeningCompleteOn (compactMonoid comb) Γ Op
      (compactMeasure leafOf) Aligned) :
    Scheme Γ (compactRootClaim Context comb emptyRoot leafOf n r) :=
  positionalWindowScheme (compactMonoid comb) Γ Op binaryCover Context (compactMeasure leafOf)
    (compactRoot comb emptyRoot) 0 n r Aligned hc binaryCover_aligned

theorem compactRootScheme_snapshotSound (Context : Type) (comb : Dg → Dg → Dg) (emptyRoot : Dg)
    (leafOf : Entry → Dg) (n : Nat) (r : Dg)
    (hc : Instance.PositionalWindow.OpeningCompleteOn (compactMonoid comb) Γ Op
      (compactMeasure leafOf) Aligned)
    (H : Instance.PositionalWindow.OpeningSound (compactMonoid comb) Γ Op (compactMeasure leafOf)) :
    SnapshotSound (compactRootScheme Γ Op Context comb emptyRoot leafOf n r hc) :=
  positionalWindowScheme_snapshotSound (compactMonoid comb) Γ Op binaryCover Context
    (compactMeasure leafOf) (compactRoot comb emptyRoot) 0 n r Aligned hc binaryCover_aligned H

theorem compactRootScheme_enduringSound (Context : Type) (comb : Dg → Dg → Dg) (emptyRoot : Dg)
    (leafOf : Entry → Dg) (n : Nat) (r : Dg)
    (hc : Instance.PositionalWindow.OpeningCompleteOn (compactMonoid comb) Γ Op
      (compactMeasure leafOf) Aligned)
    (H : Instance.PositionalWindow.OpeningSound (compactMonoid comb) Γ Op (compactMeasure leafOf)) :
    EnduringSound (compactRootScheme Γ Op Context comb emptyRoot leafOf n r hc) :=
  positionalWindowScheme_enduringSound (compactMonoid comb) Γ Op binaryCover Context
    (compactMeasure leafOf) (compactRoot comb emptyRoot) 0 n r Aligned hc binaryCover_aligned H

/-- **`Nat.log2 n + 1` block openings**, exactly `compactPrefixScheme_certLen`:
    the count is the decomposition's, and the finalizer never enters it. -/
theorem compactRootScheme_certLen (Context : Type) (comb : Dg → Dg → Dg) (emptyRoot : Dg)
    (leafOf : Entry → Dg) (n : Nat) (r : Dg)
    (hc : Instance.PositionalWindow.OpeningCompleteOn (compactMonoid comb) Γ Op
      (compactMeasure leafOf) Aligned)
    (h : Comm) (c : List (Σ blk : Block, CompactRange Dg blk.1 (blk.1 + blk.2)))
    (hacc : (compactRootScheme Γ Op Context comb emptyRoot leafOf n r hc).V h c) :
    c.length ≤ Nat.log2 n + 1 := by
  obtain ⟨hmap, _, _⟩ := hacc
  have hlen : c.length = (binaryCover.cover 0 n).length := by
    have := congrArg List.length hmap
    simpa using this
  rw [hlen]
  exact binaryCover_prefix_bound n

/-- **One digest, bagged from at most `Nat.log2 n + 1` peaks**, at the
    scheme: the accepted certificate's recombination is a `CompactRange Dg 0
    n`, and the claimed root is its bagging. -/
theorem compactRootScheme_summaryLen (Context : Type) (comb : Dg → Dg → Dg) (emptyRoot : Dg)
    (leafOf : Entry → Dg) (n : Nat) (r : Dg)
    (hc : Instance.PositionalWindow.OpeningCompleteOn (compactMonoid comb) Γ Op
      (compactMeasure leafOf) Aligned)
    (h : Comm) (c : List (Σ blk : Block, CompactRange Dg blk.1 (blk.1 + blk.2)))
    (hacc : (compactRootScheme Γ Op Context comb emptyRoot leafOf n r hc).V h c) :
    ∃ v : List (Block × Dg), v.length ≤ Nat.log2 n + 1 ∧ bagPeaks comb emptyRoot v = r := by
  obtain ⟨_, _, _, _, hfin⟩ := hacc
  exact ⟨_, compactRange_prefix_le _, hfin⟩

/-! ## The extension question, at the root -/

/-- **The root binds the prefix.** Two records with the same `[0, n)` root
    agree on their first `n` entries — `PeakBinding`'s statement through the
    bagging, and the hypothesis a verifier's single retained hash rests on:
    collision resistance of `comb` read through `bagPeaks` as well as
    through the peaks themselves. Discharged nowhere here. -/
def RootBinding (comb : Dg → Dg → Dg) (emptyRoot : Dg) (leafOf : Entry → Dg) : Prop :=
  ∀ (w₀ w₁ : Record Entry) (n : Nat) (h₀ : n ≤ w₀.length) (h₁ : n ≤ w₁.length),
    compactRoot comb emptyRoot
        (positionalFold (compactMonoid comb) (compactMeasure leafOf) w₀ 0 n (Nat.zero_le n) h₀)
      = compactRoot comb emptyRoot
        (positionalFold (compactMonoid comb) (compactMeasure leafOf) w₁ 0 n (Nat.zero_le n) h₁)
      → w₀.take n = w₁.take n

/-- **The root determines the peaks**: two compact ranges of the same
    window with the same root are the same range. The hash assumption in
    the shape the boundary theorem consumes — false for a `comb` with a
    collision (`compactRoot_not_nonOverRevealing`), discharged nowhere
    here. -/
def RootInjective (comb : Dg → Dg → Dg) (emptyRoot : Dg) : Prop :=
  ∀ {a b : Nat} (x y : CompactRange Dg a b),
    compactRoot comb emptyRoot x = compactRoot comb emptyRoot y → x = y

/-- `RootBinding` factors: the peaks bind the prefix, and the root
    determines the peaks. -/
theorem rootBinding_of_peakBinding (comb : Dg → Dg → Dg) (emptyRoot : Dg) (leafOf : Entry → Dg)
    (hpeak : PeakBinding comb leafOf) (hroot : RootInjective comb emptyRoot) :
    RootBinding comb emptyRoot leafOf :=
  fun w₀ w₁ n h₀ h₁ hr => hpeak w₀ w₁ n h₀ h₁ (congrArg Subtype.val (hroot _ _ hr))

/-- **An accepted root certificate at `w₀`'s own root gives `w₀ ⊑ w`** —
    `extends_of_accepted` at the root finalizer, under `RootBinding` in
    place of `PeakBinding`; the proof is the same two steps. -/
theorem extends_of_accepted_root (Context : Type) [Nonempty Context] (comb : Dg → Dg → Dg)
    (emptyRoot : Dg) (leafOf : Entry → Dg)
    (hc : Instance.PositionalWindow.OpeningCompleteOn (compactMonoid comb) Γ Op
      (compactMeasure leafOf) Aligned)
    (H : Instance.PositionalWindow.OpeningSound (compactMonoid comb) Γ Op (compactMeasure leafOf))
    (hinj : RootBinding comb emptyRoot leafOf)
    (w₀ w : Record Entry) (c : List (Σ blk : Block, CompactRange Dg blk.1 (blk.1 + blk.2)))
    (hacc : (compactRootScheme Γ Op Context comb emptyRoot leafOf w₀.length
      (compactRoot comb emptyRoot
        (positionalFold (compactMonoid comb) (compactMeasure leafOf) w₀ 0 w₀.length
          (Nat.zero_le _) (Nat.le_refl _))) hc).V (Γ.C w) c) :
    w₀ ⊑ w := by
  obtain ⟨ξ⟩ := (inferInstance : Nonempty Context)
  obtain ⟨hn, heq⟩ := (compactRootClaim_iff Context comb emptyRoot leafOf _ _ w ξ).mp
    (compactRootScheme_snapshotSound Γ Op Context comb emptyRoot leafOf _ _ hc H w c hacc ξ)
  have htake : w.take w₀.length = w₀ := by
    rw [hinj w w₀ w₀.length hn (Nat.le_refl _) heq, List.take_length]
  refine ⟨w.drop w₀.length, ?_⟩
  have hsplit := List.take_append_drop w₀.length w
  rw [htake] at hsplit
  exact hsplit.symm

/-! ## What the root costs: non-over-revealing becomes a hypothesis

`Instance.PositionalWindow.compact_nonOverRevealing` proved the clause
outright at the peak list, from injectivity of `Subtype.val`. At the root
the same route needs `RootInjective`, and nothing weaker is available: the
counterexample below keeps everything else honest — a binding commitment,
an `OpeningSound` opener, summaries that are genuine folds — and still
refutes the clause for a `comb` with a collision. So the `Realized`
restriction, which confines the clause to summaries some accepted
certificate recombines to, does not cover it: under a sound opener those
are exactly the folds, and two folds collide. -/

theorem compactRoot_nonOverRevealing_of_injective (comb : Dg → Dg → Dg) (emptyRoot : Dg)
    (hroot : RootInjective comb emptyRoot) :
    NonOverRevealing (compactMonoid comb) Γ Op.openBlock (compactRoot comb emptyRoot) :=
  nonOverRevealing_of_injective _ _ _ _ (fun x y h => hroot x y h)

/-- **The construction under the boundary theorem, at the root.**
    `Instance.PositionalWindow.compactWindow_representation` with the
    finalizer swapped and the one clause that no longer comes for free
    stated as its hypothesis. -/
theorem compactRootWindow_representation (comb : Dg → Dg → Dg) (emptyRoot : Dg)
    (leafOf : Entry → Dg) (D : Decomposition) (P : Block → Prop)
    (hc : Instance.PositionalWindow.OpeningCompleteOn (compactMonoid comb) Γ Op
      (compactMeasure leafOf) P)
    (hP : ∀ a b, ∀ blk ∈ D.cover a b, P blk)
    (H : Instance.PositionalWindow.OpeningSound (compactMonoid comb) Γ Op (compactMeasure leafOf))
    (hfaithful : NonOverRevealing (compactMonoid comb) Γ Op.openBlock (compactRoot comb emptyRoot)) :
    ∃ hh : Summary (CompactRange Dg) Entry, IsLocalPositionalHom (compactMonoid comb) hh ∧
      ∀ (w : Record Entry) (a b : Nat) (hab : a ≤ b) (hb : b ≤ w.length),
        windowQuery (compactMonoid comb) (compactMeasure leafOf) (compactRoot comb emptyRoot)
          a b w hab hb = compactRoot comb emptyRoot (hh a b w hab hb) :=
  positionalWindow_representation _ Γ Op D _ (compactRoot comb emptyRoot) P hc hP H hfaithful

section HonestOpener

variable {M : Nat → Nat → Type}

/-- The opener that opens exactly the true block folds of the committed
    record: `OpeningSound` (`honestOpener_sound`), and complete on every
    block at every commitment. Every accepted block is an honest fold, and
    every window's fold is `Realized` (`honestOpener_realized`) — which is
    what makes the refutation below bite. -/
def honestOpener (Γm : PositionalMonoid M) (Γ : Commitment Entry Comm)
    (μ : PositionalMeasure M Entry) : Instance.PositionalWindow.BlockOpener Comm M where
  openBlock h blk m := ∃ (w : Record Entry) (hp : blk.1 + blk.2 ≤ w.length),
    Γ.C w = h ∧ m = Instance.PositionalWindow.blockFold Γm μ w blk hp

theorem honestOpener_sound (Γm : PositionalMonoid M) (Γ : Commitment Entry Comm)
    (μ : PositionalMeasure M Entry) :
    Instance.PositionalWindow.OpeningSound Γm Γ (honestOpener Γm Γ μ) μ := by
  rintro w blk m ⟨w', hp, hC, hm⟩
  obtain rfl := Γ.binding w' w hC
  exact ⟨hp, hm⟩

/-- Under the honest opener every window's fold is `Realized`: the
    single-block certificate opens and recombines to it. -/
theorem honestOpener_realized (Γm : PositionalMonoid M) (Γ : Commitment Entry Comm)
    (μ : PositionalMeasure M Entry) (w : Record Entry) (a b : Nat) (hab : a ≤ b)
    (hb : b ≤ w.length) :
    Realized Γm Γ (honestOpener Γm Γ μ).openBlock (positionalFold Γm μ w a b hab hb) := by
  have hp : (a, b - a).1 + (a, b - a).2 ≤ w.length := by
    show a + (b - a) ≤ w.length; omega
  let c : Cert M := [⟨(a, b - a), Instance.PositionalWindow.blockFold Γm μ w (a, b - a) hp⟩]
  have hcons : Consecutive (c.map Sigma.fst) a := ⟨rfl, trivial⟩
  have heq : a + sumLen c = b := by
    show a + ((b - a) + 0) = b; omega
  have hmem : ∀ p ∈ c, p = ⟨(a, b - a), Instance.PositionalWindow.blockFold Γm μ w (a, b - a) hp⟩ :=
    fun p hp' => List.mem_singleton.mp hp'
  refine ⟨w, c, hcons, heq, ?_, ?_⟩
  · intro p hp'
    rw [hmem p hp']
    exact ⟨w, hp, rfl, rfl⟩
  · exact boundaryRecombine_honest Γm μ w c a b hcons heq
      (fun p hp' => by rw [hmem p hp']; exact ⟨hp, rfl⟩) hb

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
  have hw1 : 3 ≤ ([true, true, true] : Record Bool).length := by decide
  have hw2 : 3 ≤ ([true, true, false] : Record Bool).length := by decide
  have hv1 : (positionalFold (compactMonoid (fun _ _ : Bool => true)) (compactMeasure id)
      [true, true, true] 0 3 (Nat.zero_le 3) hw1).1 = [((0, 2), true), ((2, 1), true)] := by
    rw [positionalFold_eq_aux (n := 3)]; decide +revert
  have hv2 : (positionalFold (compactMonoid (fun _ _ : Bool => true)) (compactMeasure id)
      [true, true, false] 0 3 (Nat.zero_le 3) hw2).1 = [((0, 2), true), ((2, 1), false)] := by
    rw [positionalFold_eq_aux (n := 3)]; decide +revert
  have h1 := honestOpener_realized (compactMonoid (fun _ _ : Bool => true)) idCommitment
    (compactMeasure id) [true, true, true] 0 3 (Nat.zero_le 3) hw1
  have h2 := honestOpener_realized (compactMonoid (fun _ _ : Bool => true)) idCommitment
    (compactMeasure id) [true, true, false] 0 3 (Nat.zero_le 3) hw2
  have hroot : compactRoot (fun _ _ => true) true
      (positionalFold (compactMonoid (fun _ _ : Bool => true)) (compactMeasure id)
        [true, true, true] 0 3 (Nat.zero_le 3) hw1)
      = compactRoot (fun _ _ => true) true
      (positionalFold (compactMonoid (fun _ _ : Bool => true)) (compactMeasure id)
        [true, true, false] 0 3 (Nat.zero_le 3) hw2) := by
    unfold compactRoot
    rw [hv1, hv2]
    rfl
  have hval := congrArg Subtype.val (H 0 3 _ _ h1 h2 hroot)
  rw [hv1, hv2] at hval
  exact absurd hval (by decide)

end Instance.Consistency
