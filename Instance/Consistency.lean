import Instance.PositionalWindow

/-!
# Instance.Consistency — the consistency-style claim, exhibited as a member

The one declaration the positional line was missing. `Witness.
PositionalBoundary.compactMonoid` proved the compact range a positional
monoid, `compactRange_prefix_le` bounded its prefix form, and `Instance.
PositionalWindow.compactWindow_representation` put the construction under
the boundary theorem — but nothing in the tree yet *stated*, as a claim with
a scheme, that a consistency-style assertion is one of the calculus's
claims. This module states it.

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
`hinj` the theorem carries explicitly: two records with the same `[0, n)`
compact summary agree on their first `n` entries — `EonEalm.NoCollision`,
in `Core.CollisionExtraction`'s sense, of the prefix summary. That is a
property of the digest, not of any scheme, and it is the same step by which
a root hash is a commitment at all. The calculus proves the claim; the
digest carries it to the record. A sentence saying the class contains CT's
consistency *proof* must say this much, or it says more than the theorem.

Two further honesties. A CT verifier retains one root hash, not the peak
list; folding the peaks to a root is a further step the summary type here
does not take. And a verifier who also wants the current record's own
summary — the value it will retain for the next round — asks a second
prefix claim, `[0, w.length)`, whose certificate shares no openings with the
first; RFC 6962's single node list, from which both roots are recomputed,
is an optimisation of the certificate, not of the claim.
-/

namespace Instance.Consistency

open EonEalm
open Instance.QueryProof
open Instance.Window (Block Aligned binaryCover binaryCover_aligned binaryCover_prefix_bound)
open Instance.PositionalWindow
open Witness.Positional
open Witness.PositionalBoundary (CompactRange compactMonoid compactMeasure compactRange_prefix_le)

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

/-- **An accepted prefix certificate at `w₀`'s own summary gives `w₀ ⊑ w`.**
    Soundness (`H`, through `compactPrefixScheme_snapshotSound`) supplies
    that `w`'s `[0, w₀.length)` summary is `w₀`'s; `hinj` — two records with
    the same `[0, n)` compact summary agree on their first `n` entries, the
    digest's `NoCollision` read at a prefix — carries that equality to the
    entries. Nothing in this module discharges `hinj`; it is the
    effective-stratum hypothesis, stated where it is used. `Nonempty
    Context` only instantiates the `Determined` claim once, as
    `queryClaim_hnp` does. -/
theorem extends_of_accepted (Context : Type) [Nonempty Context] (comb : Dg → Dg → Dg)
    (leafOf : Entry → Dg)
    (hc : Instance.PositionalWindow.OpeningCompleteOn (compactMonoid comb) Γ Op
      (compactMeasure leafOf) Aligned)
    (H : Instance.PositionalWindow.OpeningSound (compactMonoid comb) Γ Op (compactMeasure leafOf))
    (hinj : ∀ (w₀ w₁ : Record Entry) (n : Nat) (h₀ : n ≤ w₀.length) (h₁ : n ≤ w₁.length),
      (positionalFold (compactMonoid comb) (compactMeasure leafOf) w₀ 0 n (Nat.zero_le n) h₀).1
        = (positionalFold (compactMonoid comb) (compactMeasure leafOf) w₁ 0 n (Nat.zero_le n) h₁).1
        → w₀.take n = w₁.take n)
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

end Instance.Consistency
