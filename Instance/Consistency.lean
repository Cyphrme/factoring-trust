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

The prefix form `Nat.log2 n + 1` is attained three times, by three
theorems about three different quantities, proved from different facts:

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
* `compactPrefixScheme_certCost` — the **openings' total size**: every
  opened value is one peak at most, so the certificate carries at most
  `Nat.log2 n + 1` peaks. This one does consult soundness: under
  `OpeningSound` each opened value is the true compact fold of an aligned
  block, and an aligned block folds to a single peak
  (`compactFold_aligned_length_le_one`). The general form is
  `Instance.PositionalWindow.positionalWindowScheme_certCost` at
  `compact_foldBounded`, which gives only `O(log² n)`.

The flat scheme has only the first bound, because its summary is a single
`M` whose size the calculus does not see. The positional scheme's summary is
a list, and the second bound is what makes "the summary is short" a theorem
rather than a description.

## The size of a consistency certificate

Every size above counts **digests** (peaks), each counted as one cell.
That count is structural: it follows from the decomposition and the
carrier alone, with no assumption about `comb`. The count bounds the
certificate in bits only when a digest is a fixed-size cell of λ bits, and
the model cannot say that. Binding here is an idealization, injectivity
(`EonEalm.Commitment.binding`, and `PeakBinding`/`RootBinding` below), and
an injective `comb` into a finite type is impossible. `entriesComb` shows
what the count alone admits: its "digests" are whole lists of entries, it
satisfies `PeakBinding`, and it meets every peak-count bound in this file.
So the certificate is `O(log n)` λ-bit digests under the same binding
idealization the commitment is granted. That a digest is both small and
binding is collision resistance, which is a hardness assumption, not
structure.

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
`comb` read through the fold. The theorems above take `RootBinding` as a
hypothesis; a carrier discharges it by instantiation, as
`entriesComb_rootBinding` does below.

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
`Witness.PositionalBoundary.ValidCompact.blocks_unique` shows two compact
ranges of the same window always share a block list, so bagging only ever
has to tell digests apart at matching positions.

Both witness carriers are incompressible. All three witnesses are
satisfiability checks and none is a scheme to deploy; a real carrier buys
compression and pays in collision resistance. What they settle is only that
each hypothesis can be met on its own, which is the question its absence
would otherwise leave hanging over every theorem above.
-/

namespace Instance.Consistency

open EonEalm
open Instance.QueryProof
open Instance.Window (Block Aligned Consecutive Decomposition binaryCover binaryCover_aligned
  binaryCover_prefix_bound)
open Instance.PositionalWindow
open Witness.Positional
open Witness.PositionalBoundary (CompactRange compactMonoid compactMeasure compactRange_prefix_le
  Cert sumLen Realized NonOverRevealing nonOverRevealing_of_injective ValidCompact Sibling compactOp
  compactE insertMerge insertMerge_nil insertMerge_sibling insertMerge_not_sibling)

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

/-! ## The size of the openings

The module doc's "The size of a consistency certificate" states the unit;
these are the statements. -/

/-- **`compact_foldBounded`**: the compact range is a bounded member, at
    peak count: every window's fold holds at most `2 · log₂ (b − a) + 1`
    peaks. Immediate from `compactRange_length_le`, which bounds every
    inhabitant of `CompactRange Dg a b`, not only folds. -/
theorem compact_foldBounded (comb : Dg → Dg → Dg) (leafOf : Entry → Dg) :
    FoldBounded (compactMonoid comb) (fun _ _ x => x.1.length) (compactMeasure leafOf)
      (fun k => 2 * Nat.log2 k + 1) :=
  fun _ _ _ _ _ => Witness.PositionalBoundary.compactRange_length_le _

/-- **`compactFold_aligned_length_le_one`**: an aligned block folds to at
    most one peak: exactly one when the block is nonempty (the whole block
    merges into a single perfect subtree), none when it is empty. Proof
    route: for a nonempty aligned `blk`, `[(blk, d)]` is a `ValidCompact` of
    `[blk.1, blk.1 + blk.2)` for any `d`, and `ValidCompact.blocks_unique`
    forces the fold's peak blocks to be `[blk]`. -/
theorem compactFold_aligned_length_le_one (comb : Dg → Dg → Dg) (leafOf : Entry → Dg)
    (w : Record Entry) (blk : Block) (halign : Aligned blk) (hp : blk.1 + blk.2 ≤ w.length) :
    (Instance.PositionalWindow.blockFold (compactMonoid comb) (compactMeasure leafOf) w blk hp).1.length
      ≤ 1 := by
  generalize Instance.PositionalWindow.blockFold (compactMonoid comb) (compactMeasure leafOf) w blk hp
    = m
  rcases halign with h0 | ⟨j, k, heq⟩
  · have hend : blk.1 + blk.2 = blk.1 := by omega
    have hnil : ValidCompact ([] : List (Block × Dg)) blk.1 (blk.1 + blk.2) := by
      rw [hend]; exact ValidCompact.nil blk.1
    have hmap := ValidCompact.blocks_unique m.2 hnil
    have hlen : m.1.length = 0 := by
      have := congrArg List.length hmap
      simpa using this
    omega
  · have hpos : blk.2 > 0 := by
      have hsnd : blk.2 = 2 ^ j := congrArg Prod.snd heq
      rw [hsnd]; exact Nat.two_pow_pos j
    have hne : m.1 ≠ [] := by
      intro hnil
      obtain ⟨_, _, hsum, _, _, _⟩ := m.2
      rw [hnil] at hsum
      simp only [List.map_nil, List.sum_nil] at hsum
      omega
    obtain ⟨p, _rest, _hml⟩ := List.exists_cons_of_ne_nil hne
    have hone : ValidCompact [(blk, p.2)] blk.1 (blk.1 + blk.2) :=
      Witness.PositionalBoundary.ValidCompact_extend (ValidCompact.nil blk.1) hpos
        (Or.inr ⟨j, k, heq⟩) rfl (by simp)
    have hmap := ValidCompact.blocks_unique m.2 hone
    have hlen : m.1.length = 1 := by
      have := congrArg List.length hmap
      simpa using this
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
    (hc : Instance.PositionalWindow.OpeningCompleteOn (compactMonoid comb) Γ Op
      (compactMeasure leafOf) Aligned)
    (H : Instance.PositionalWindow.OpeningSound (compactMonoid comb) Γ Op (compactMeasure leafOf))
    (w : Record Entry) (c : List (Σ blk : Block, CompactRange Dg blk.1 (blk.1 + blk.2)))
    (hacc : (compactPrefixScheme Γ Op Context comb leafOf n v hc).V (Γ.C w) c) :
    certCost (fun _ _ x => x.1.length) c ≤ Nat.log2 n + 1 := by
  have hclen : c.length ≤ Nat.log2 n + 1 :=
    compactPrefixScheme_certLen Γ Op Context comb leafOf n v hc (Γ.C w) c hacc
  obtain ⟨hmap, hopen, _, _, _⟩ := hacc
  have hterm : ∀ p ∈ c, p.2.1.length ≤ 1 := by
    intro p hp
    obtain ⟨hp', hmeq⟩ := H w p.1 p.2 (hopen p hp)
    have hmem : p.1 ∈ c.map Sigma.fst := List.mem_map_of_mem hp
    rw [hmap] at hmem
    have halign : Aligned p.1 := binaryCover_aligned 0 n p.1 hmem
    rw [hmeq]
    exact compactFold_aligned_length_le_one comb leafOf w p.1 halign hp'
  have hsum_le_len : ∀ (l : List Nat), (∀ x ∈ l, x ≤ 1) → l.sum ≤ l.length := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons y ys ih =>
        intro hk
        rw [List.sum_cons, List.length_cons]
        have hy : y ≤ 1 := hk y List.mem_cons_self
        have hys : ys.sum ≤ ys.length := ih (fun x hx => hk x (List.mem_cons_of_mem y hx))
        omega
  have hsum : certCost (fun _ _ x => x.1.length) c ≤ c.length := by
    show (c.map fun p => p.2.1.length).sum ≤ c.length
    have hle := hsum_le_len (c.map fun p => p.2.1.length) (by
      intro x hx
      obtain ⟨p, hp, hxeq⟩ := List.mem_map.mp hx
      subst hxeq
      exact hterm p hp)
    have hmaplen : (c.map fun p => p.2.1.length).length = c.length := by simp
    rwa [hmaplen] at hle
  omega

/-! ## The extension question, reduced -/

/-- **The peak summary binds the prefix.** Two records with the same
    `[0, n)` compact summary agree on their first `n` entries — the digest's
    `NoCollision` read at a prefix. A property of `comb` and `leafOf`, not of
    any scheme; used by `extends_of_accepted` and factored into `RootBinding`
    by `rootBinding_of_peakBinding`. `entriesComb_peakBinding` below witnesses
    it satisfiable, at a carrier with nothing to compress; no deployed hash
    discharges it here, since it is the cryptography's own binding read at
    this combinator — a grant of the floor, not a theorem. -/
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
    through the peaks themselves. `entriesComb_rootBinding` below witnesses
    it satisfiable. `rootBinding_of_peakBinding` factors it into `PeakBinding`
    and `RootInjective`, but that factoring is sufficient, not necessary: the
    entries carrier satisfies `RootBinding` while failing `RootInjective`
    (`entriesComb_not_rootInjective`), because `RootBinding` quantifies only
    over honest folds of records where `RootInjective` quantifies over every
    compact range, honest or not. -/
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
    collision (`compactRoot_not_nonOverRevealing`), refuted at the
    entries-concatenation carrier (`entriesComb_not_rootInjective`) and
    witnessed satisfiable at a free digest tree (`freeDigest_rootInjective`
    below); no deployed hash discharges it here, since it is the
    cryptography's own root-collision resistance — a grant of the floor,
    not a theorem. -/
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

/-! ## A non-vacuity witness for `PeakBinding`

Every other hypothesis this development states has a witness somewhere in
the tree — the opener's hypotheses have `canonicalOpener` (`Instance.
Window`) and `honestOpener` (above); `PeakBinding` had none. This section
exhibits one, over the plainest carrier available: the digest of a window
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

/-- **`compactOp` is concatenation, read through `peakEntries`.** The merge
    cascade `compactOp` runs never drops or reorders a digest — it only
    ever recombines two adjacent ones by `comb` — so at this `comb` the
    whole operation is exactly `List.append` of the two ranges' own
    concatenated entries. -/
theorem compactOp_peakEntries {a b c : Nat}
    (x : CompactRange (List Entry) a b) (y : CompactRange (List Entry) b c) :
    peakEntries (compactOp (fun d1 d2 : List Entry => d1 ++ d2) x y).1
      = peakEntries x.1 ++ peakEntries y.1 := by
  show peakEntries (y.1.foldl (insertMerge (fun d1 d2 : List Entry => d1 ++ d2)) x.1.reverse).reverse
    = peakEntries x.1 ++ peakEntries y.1
  rw [foldlInsertMerge_reverse_append y.1 x.1.reverse, List.reverse_reverse]

/-- **The fold reconstructs the slice, in width form.** Induction on the
    width, mirroring `positionalFoldAux`'s own recursion: the empty window
    concatenates to nothing, and one more entry concatenates one more
    entry — `slice_succ` read backwards. -/
theorem compactFoldAux_peakEntries (w : Record Entry) (a n : Nat) (hb : a + n ≤ w.length) :
    peakEntries (positionalFoldAux (compactMonoid (fun d1 d2 : List Entry => d1 ++ d2))
        (compactMeasure (fun e : Entry => [e])) w a n hb).1
      = slice w a (a + n) := by
  induction n with
  | zero =>
      show peakEntries (compactE (List Entry) a).1 = slice w a a
      rw [slice_self]
      rfl
  | succ n ih =>
      have hY : peakEntries (compactMeasure (fun e : Entry => [e]) (a + n)
          (w[a + n]'(by omega))).1 = [w[a + n]'(by omega)] :=
        peakEntries_singleton _
      show peakEntries (compactOp (fun d1 d2 : List Entry => d1 ++ d2)
          (positionalFoldAux (compactMonoid (fun d1 d2 : List Entry => d1 ++ d2))
            (compactMeasure (fun e : Entry => [e])) w a n (by omega))
          (compactMeasure (fun e : Entry => [e]) (a + n) (w[a + n]'(by omega)))).1
        = slice w a (a + n + 1)
      rw [compactOp_peakEntries, ih (by omega), hY, slice_succ w (Nat.le_add_right a n) (by omega)]

/-- **The prefix's compact summary determines the prefix.** Over this
    carrier, a window's peak list concatenates back to exactly the entries
    it covers — `compactFoldAux_peakEntries` at the `[a, b)` shape. -/
theorem compactPrefix_peakEntries_eq_slice (w : Record Entry) (a b : Nat) (hab : a ≤ b)
    (hb : b ≤ w.length) :
    peakEntries (positionalFold (compactMonoid (fun d1 d2 : List Entry => d1 ++ d2))
        (compactMeasure (fun e : Entry => [e])) w a b hab hb).1 = slice w a b := by
  obtain ⟨n, rfl⟩ := Nat.le.dest hab
  rw [positionalFold_eq_aux]
  exact compactFoldAux_peakEntries w a n hb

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
`CompactRange (List Entry) a b`, for a structural reason that has nothing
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
injective, because the *dishonest* elements of `CompactRange` — digests no
fold ever produces — are exactly what `RootInjective` is required to
distinguish and `PeakBinding` above was never asked to. Left alone, as
asked: no witness for `RootInjective` is exhibited here, and the
definition is untouched.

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
  have halignBlocks : ∀ blk ∈ ([(0, 2), (2, 1)] : List Block), Instance.Window.Aligned blk := by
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
  have heq := H (⟨_, hx⟩ : CompactRange (List Unit) 0 3) ⟨_, hy⟩ rfl
  have hval : ([((0, 2), ([()] : List Unit)), ((2, 1), [(), ()])] : List (Block × List Unit))
      = [((0, 2), [(), ()]), ((2, 1), [()])] := congrArg Subtype.val heq
  exact absurd hval (by decide)

end RootInjectiveNonWitness

/-! ## `RootInjective` is satisfiable

`entriesComb_not_rootInjective` refuted one carrier; it left the hypothesis
itself unexamined. `Witness.PositionalBoundary.ValidCompact.blocks_unique`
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
    RootInjective (Dg := FreeDigest Entry) FreeDigest.node FreeDigest.empty := by
  intro a b x y hroot
  exact Subtype.ext (bagPeaks_freeDigest_inj (ValidCompact.blocks_unique x.2 y.2) hroot)

end RootInjectiveWitness

end Instance.Consistency
