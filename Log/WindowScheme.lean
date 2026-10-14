import Log.Boundary

/-!
# Log.WindowScheme — the bounded window scheme

**Rank: structures (3), the log; the certificate side.** It reads the
model's `Scheme`, `Verifiable` and enduring soundness, and the
representation under the boundary theorem (`Log.Boundary`). It contributes
the bounded window scheme and its certificate bounds, independent theorems
on the second measure. `windowScheme_pinsEnd_needed` is a necessity witness
for the cover's reach, and `honestOpener` realizes the two opening
hypotheses together.

The block-opening scheme for a window claim, generic in `Log.Window`'s
`Decomposition`: a certificate opens the blocks of the decomposition's
cover, each block's summary is checked against the commitment, and the
summaries of its positive-length blocks are recombined through the monoid
and finalized. The claim (`windowClaim`) is the fold of `[a, b)` over
indexed entries (`Log.Indexed.indexedFold`), finalized, for a window the
record has; a measure blind to the index gives `Log.rangeClaim` back
(`windowClaim_raw_iff`). The declarations live in the namespace
`Log.Window`, beside the block arithmetic they count.

The construction is not new in form. Opening the blocks of a tree over a
log and combining their summaries through a monoid, each entry measured into
it, is Merkle aggregation (S. A. Crosby and D. S. Wallach, *Efficient data
structures for tamper-evident logging*, USENIX Security 2009, §4);
answering a window aggregate from authenticated blocks is F. Li, K. Yi, M.
Hadjieleftheriou and G. Kollios's (*Proof-infused streams*, VLDB 2007); and
the generic form of an authenticated data structure is A. Miller, M. Hicks,
J. Katz and E. Shi's (*Authenticated data structures, generically*, POPL
2014). What is this development's is the reading under the boundary
theorem, below. The verifier
(`windowAccepts`) leans on the decomposition's reach: without a block
ending at `b`, it accepts an empty window at a record too short for it
(`windowScheme_pinsEnd_needed`).

## The opening interface

An opener relates a commitment, a block and a summary (`BlockOpener`), and
nothing else: soundness (`OpeningSound`) and completeness
(`OpeningCompleteOn`) are hypotheses on the theorems that consume them,
never fields. No concrete opener is built for a hashed tree: a Merkle
tree's openings stand on `OpeningSound`, which the artifact assumes and does
not construct. The honest opener (`honestOpener`) shows the two hypotheses
jointly satisfiable. Completeness is scoped to a predicate
`P` on blocks because a Merkle tree opens only aligned blocks
(`Log.Window.Aligned`); the binary cover asks completeness only for the
blocks it supplies.

## The size of a certificate, and which members it is bounded for

`windowScheme_certLen` bounds how many blocks a certificate opens. It says
nothing about how large each opening is, and on its own it does not make a
verifier bounded: over the free list monoid every fixed-window predicate,
however holistic, is a fold (the summary is the window's whole list of
entries, and the finalizer reads the predicate off it). The representation
`Log.Indexed.isLocalHom_iff_fold` is exact and carries no bound; the bound is
a property of the carrier, stated separately here.

A size `M → Nat` assigns every summary a cost in the carrier's own units, and
a measure is `FoldBounded` by `s` when every window's fold costs at most `s`
of the window's width. Under `OpeningSound` every accepted opening is the
true fold of its block, so an accepted certificate costs at most the number
of openings times `s` of the window's width (`windowScheme_certCost`):
polylogarithmic whenever both `D.bound` and `s` are, as for `binaryCover`.
This is an upper bound only. `s` constant corresponds to the distributive or
algebraic aggregate of Gray et al.'s data-cube classification; `s`
logarithmic is the compact range (`Log.Consistency.compact_foldBounded`),
and so is a count at the size that charges its bits (`count_foldBounded`,
`count_certCost`). The free collapse is outside every sublinear bound at the
size that counts its entries (`list_not_foldBounded`). A bound is only as
meaningful as its unit, which is why the free collapse is stated at entry
count, and why a digest carrier's bound means something only when one digest
has one fixed size (`Log.Consistency`, "The size of a consistency
certificate").

## Under the boundary theorem

The closing section puts this construction under
`Log.Boundary.representation`: `Sound` from `OpeningSound` alone,
`Complete` from `OpeningCompleteOn` on the decomposition's blocks, and
window-locality of the query from `Log.Indexed.indexedFold_local`;
`NonOverRevealing` is a property of the finalizer, taken as given
(`windowScheme_representation`).
-/

namespace Log.Window

open Factoring Log
open Log.Indexed
open Log.Boundary (Cert sumLen sumLen_eq recombine recombine_cons Verify QueryLocal Sound Complete
  NonOverRevealing representation)

variable {Entry Context : Type}

/-! ## The window claim -/

variable {M : Type} (Γm : FoldMonoid M) {V : Type}

/-- The window-query claim: `[a, b)` is a window of the record, and its fold
    over indexed entries, finalized, equals `v`. It ignores the context. -/
def windowClaim (Context : Type) (μ : Entry × Nat → M) (finalize : Nat → Nat → M → V)
    (a b : Nat) (v : V) : Claim Entry Context :=
  fun w _ => a ≤ b ∧ b ≤ w.length ∧ finalize a b (indexedFold Γm μ w a b) = v

theorem windowClaim_determined (Context : Type) (μ : Entry × Nat → M)
    (finalize : Nat → Nat → M → V) (a b : Nat) (v : V) :
    Factoring.Determined (windowClaim Γm Context μ finalize a b v) :=
  fun _ _ _ => Iff.rfl

/-- `Monotone`: extending the record cannot touch entries below `b`
    (`Log.Indexed.indexedFold_local`). -/
theorem windowClaim_monotone (Context : Type) (μ : Entry × Nat → M)
    (finalize : Nat → Nat → M → V) (a b : Nat) (v : V) :
    Factoring.Monotone (prefixGrowth Entry) (windowClaim Γm Context μ finalize a b v) := by
  intro w w' ξ hφ hext
  obtain ⟨u, hu⟩ := hext
  subst hu
  obtain ⟨hab, hb, heq⟩ := hφ
  have hslice : slice (w ++ u) a b = slice w a b := by
    unfold slice
    rw [List.take_append_of_le_length hb]
  refine ⟨hab, by rw [List.length_append]; omega, ?_⟩
  rw [indexedFold_local Γm μ (w ++ u) w hslice]
  exact heq

/-- **The claim at a measure blind to the index is `Log.rangeClaim`**, on
    every window that is a window, `a ≤ b`. `rangeClaim` also answers
    `a > b`, where the window claim declines to have an opinion. -/
theorem windowClaim_raw_iff (μ : Entry → M) (finalize : M → V) {a b : Nat} (hab : a ≤ b) (v : V)
    (w : Record Entry) (ξ : Context) :
    windowClaim Γm Context (fun p => μ p.1) (fun _ _ x => finalize x) a b v w ξ
      ↔ rangeClaim Γm Context μ finalize a b v w ξ := by
  show (a ≤ b ∧ b ≤ w.length ∧ finalize (indexedFold Γm (fun p => μ p.1) w a b) = v) ↔ _
  rw [indexedFold_raw]
  exact ⟨fun ⟨_, hb, h⟩ => ⟨hb, h⟩, fun ⟨hb, h⟩ => ⟨hab, hb, h⟩⟩

/-! ## The block-opening interface -/

variable {Comm : Type} (Γ : Factoring.Commitment (prefixGrowth Entry) Comm)

/-- The abstract block-opening relation. -/
structure BlockOpener (Comm M : Type) where
  /-- `openBlock h blk m` reads "the certificate's claim that block `blk`
      folds to `m` opens against commitment `h`." -/
  openBlock : Comm → Block → M → Prop

variable (Op : BlockOpener Comm M)

/-- The true fold of a single block. -/
def blockFold (μ : Entry × Nat → M) (w : Record Entry) (blk : Block) : M :=
  indexedFold Γm μ w blk.1 (blk.1 + blk.2)

/-- Opening soundness, the collision-freeness grant read block by block:
    every accepted opening is of a block present in the record that
    produced the commitment ("an authentication path cannot be produced for
    a leaf the tree does not yet have") and equals the true fold of that
    block. A hypothesis, never a field, never an axiom. -/
def OpeningSound (μ : Entry × Nat → M) : Prop :=
  ∀ w blk m, Op.openBlock (Γ.C w) blk m → blk.1 + blk.2 ≤ w.length ∧ m = blockFold Γm μ w blk

/-- Opening completeness, scoped to the present blocks satisfying `P`: the
    true fold of each such block opens against the record's own commitment.
    Scoping to presence is needed, since `OpeningSound` forbids opening an
    absent block; scoping to `P` is what a hashed tree can meet. -/
def OpeningCompleteOn (μ : Entry × Nat → M) (P : Block → Prop) : Prop :=
  ∀ w blk, P blk → blk.1 + blk.2 ≤ w.length → Op.openBlock (Γ.C w) blk (blockFold Γm μ w blk)

/-- **The honest opener**, the interface's example: it opens exactly the
    true block folds of the committed record. -/
def honestOpener (μ : Entry × Nat → M) : BlockOpener Comm M where
  openBlock h blk m := ∃ w : Record Entry, blk.1 + blk.2 ≤ w.length ∧ Γ.C w = h ∧
    m = blockFold Γm μ w blk

/-- **The honest opener is sound**, a realization of `OpeningSound`: a
    record committing to the given value is the committed record, because the
    commitment function binds at the log (`prefix_commitment_binds`), so an
    accepted opening is that record's true block fold. -/
theorem honestOpener_sound (μ : Entry × Nat → M) :
    OpeningSound Γm Γ (honestOpener Γm Γ μ) μ := by
  rintro w blk m ⟨w', hp, hC, hm⟩
  obtain rfl := prefix_commitment_binds Γ w' w hC
  exact ⟨hp, hm⟩

/-- The honest opener is complete on every predicate. -/
theorem honestOpener_complete (μ : Entry × Nat → M) (P : Block → Prop) :
    OpeningCompleteOn Γm Γ (honestOpener Γm Γ μ) μ P :=
  fun w _ _ hp => ⟨w, hp, rfl, rfl⟩

/-! ## Honest certificates, and their recombination -/

/-- The honest certificate for a list of blocks: each with its true fold. -/
def buildCert (μ : Entry × Nat → M) (w : Record Entry) (l : List Block) : Cert M :=
  l.map fun blk => (blk, blockFold Γm μ w blk)

theorem buildCert_map_fst (μ : Entry × Nat → M) (w : Record Entry) (l : List Block) :
    (buildCert Γm μ w l).map Prod.fst = l := by
  simp [buildCert, Function.comp_def]

theorem buildCert_honest (μ : Entry × Nat → M) (w : Record Entry) (l : List Block) :
    ∀ p ∈ buildCert Γm μ w l, p.2 = blockFold Γm μ w p.1 := by
  intro p hp
  obtain ⟨blk, _, rfl⟩ := List.mem_map.mp hp
  rfl

theorem buildCert_open (μ : Entry × Nat → M) (w : Record Entry) (P : Block → Prop)
    (hc : OpeningCompleteOn Γm Γ Op μ P) (l : List Block)
    (hp : ∀ blk ∈ l, blk.1 + blk.2 ≤ w.length) (hP : ∀ blk ∈ l, P blk) :
    ∀ p ∈ buildCert Γm μ w l, Op.openBlock (Γ.C w) p.1 p.2 := by
  intro p hmem
  obtain ⟨blk, hblk, rfl⟩ := List.mem_map.mp hmem
  exact hc w blk (hP blk hblk) (hp blk hblk)

/-- **The bridge.** A tiling laid out consecutively from `a`, every one of
    whose summaries is its block's true fold, recombines to the fold of the
    range its lengths sum to. -/
theorem recombine_honest (μ : Entry × Nat → M) (w : Record Entry) :
    ∀ (c : Cert M) (a : Nat), Consecutive (c.map Prod.fst) a →
      (∀ p ∈ c, p.2 = blockFold Γm μ w p.1) → a + sumLen c ≤ w.length →
      recombine Γm c = indexedFold Γm μ w a (a + sumLen c)
  | [], a, _, _, _ => (indexedFold_self Γm μ w a).symm
  | (blk, m) :: rest, a, hcons, hhonest, hb => by
      have hoff : blk.1 = a := hcons.1
      have hrest : Consecutive (rest.map Prod.fst) (a + blk.2) := hcons.2
      have hm : m = blockFold Γm μ w blk := hhonest (blk, m) List.mem_cons_self
      have hs : sumLen ((blk, m) :: rest) = blk.2 + sumLen rest := rfl
      rw [hs] at hb ⊢
      have ih := recombine_honest μ w rest (a + blk.2) hrest
        (fun p hp => hhonest p (List.mem_cons_of_mem _ hp)) (by omega)
      rw [recombine_cons, ih, hm, blockFold, hoff, ← Nat.add_assoc,
        ← indexedFold_split Γm μ w (Nat.le_add_right a blk.2) (Nat.le_add_right _ _) (by omega)]

/-- A generic fact about filtering after a recorded map. -/
theorem filter_map_congr {α β : Type} (f : α → β) (Q : β → Bool) (c : List α) (l : List β)
    (hmap : c.map f = l) : (c.filter (fun x => Q (f x))).map f = l.filter Q := by
  subst hmap
  induction c with
  | nil => rfl
  | cons x xs ih =>
      cases hqx : Q (f x) with
      | false => simp [hqx, ih]
      | true => simp [hqx, ih]

/-- The positive-length blocks of a certificate matching `D.cover a b` lie
    consecutively from `a` and sum to `b - a`. -/
theorem cover_filter (D : Decomposition) {a b : Nat} (hab : a ≤ b) (c : Cert M)
    (hmap : c.map Prod.fst = D.cover a b) :
    Consecutive ((c.filter (fun p => 0 < p.1.2)).map Prod.fst) a ∧
      sumLen (c.filter (fun p => 0 < p.1.2)) = b - a := by
  have hfiltmap : (c.filter (fun p => 0 < p.1.2)).map Prod.fst
      = (D.cover a b).filter (fun blk => 0 < blk.2) :=
    filter_map_congr Prod.fst (fun blk => decide (0 < blk.2)) c (D.cover a b) hmap
  refine ⟨?_, ?_⟩
  · rw [hfiltmap]; exact (D.consecutive a b hab).1
  · rw [sumLen_eq, hfiltmap]; exact (D.consecutive a b hab).2

/-- The positive-length blocks of an honest certificate matching
    `D.cover a b` recombine to the fold of `[a, b)`. -/
theorem recombine_cover_eq (D : Decomposition) (μ : Entry × Nat → M) (w : Record Entry)
    (a b : Nat) (hab : a ≤ b) (hble : b ≤ w.length) (c : Cert M)
    (hmap : c.map Prod.fst = D.cover a b) (hhonest : ∀ p ∈ c, p.2 = blockFold Γm μ w p.1) :
    recombine Γm (c.filter (fun p => 0 < p.1.2)) = indexedFold Γm μ w a b := by
  obtain ⟨hcons, hsum⟩ := cover_filter D hab c hmap
  rw [recombine_honest Γm μ w _ a hcons (fun p hp => hhonest p (List.mem_filter.mp hp).1)
    (by omega), hsum, show a + (b - a) = b by omega]

/-! ## The window scheme

A certificate matches `D.cover a b` exactly, opens every one of its blocks,
and its positive-length blocks' recombination, finalized, is the claimed
value. -/

variable {D : Decomposition} {P : Block → Prop}

/-- **The window scheme's verifier**, at a given cover of `[a, b)`: the
    certificate's blocks are the cover, the window is a window, every block
    opens against the commitment, and the positive-length blocks'
    recombination, finalized, is `v`. -/
def windowAccepts (cover : List Block) (finalize : Nat → Nat → M → V) (a b : Nat) (v : V)
    (h : Comm) (c : Cert M) : Prop :=
  c.map Prod.fst = cover ∧ a ≤ b ∧ (∀ p ∈ c, Op.openBlock h p.1 p.2) ∧
    finalize a b (recombine Γm (c.filter (fun p => 0 < p.1.2))) = v

/-- The bounded window scheme. -/
def windowScheme (D : Decomposition) (Context : Type) (μ : Entry × Nat → M)
    (finalize : Nat → Nat → M → V) (a b : Nat) (v : V) (P : Block → Prop)
    (hc : OpeningCompleteOn Γm Γ Op μ P) (hP : ∀ a b, ∀ blk ∈ D.cover a b, P blk) :
    Scheme oracle () Γ.C (windowClaim Γm Context μ finalize a b v) where
  Proof := Cert M
  eP := ()
  V := windowAccepts Γm Op (D.cover a b) finalize a b v
  dec := trivial
  complete := by
    intro w ξ hφ
    obtain ⟨hab, hble, heqv⟩ := hφ
    have hpresent : ∀ blk ∈ D.cover a b, blk.1 + blk.2 ≤ w.length :=
      fun blk hblk => Nat.le_trans ((D.pinsEnd a b).1 blk hblk) hble
    refine ⟨buildCert Γm μ w (D.cover a b), buildCert_map_fst Γm μ w _, hab,
      buildCert_open Γm Γ Op μ w P hc _ hpresent (hP a b), ?_⟩
    rw [recombine_cover_eq Γm D μ w a b hab hble _ (buildCert_map_fst Γm μ w _)
      (buildCert_honest Γm μ w _)]
    exact heqv

/-- Snapshot-sound under `H` (`OpeningSound`): `D.pinsEnd`'s designated
    end-block, opened through `H`, gives `b ≤ w.length`, and every opening is
    the true fold of its block, so the recombination is the window's fold. -/
theorem windowScheme_snapshotSound (D : Decomposition) (Context : Type) (μ : Entry × Nat → M)
    (finalize : Nat → Nat → M → V) (a b : Nat) (v : V) (P : Block → Prop)
    (hc : OpeningCompleteOn Γm Γ Op μ P) (hP : ∀ a b, ∀ blk ∈ D.cover a b, P blk)
    (H : OpeningSound Γm Γ Op μ) :
    SnapshotSound (windowScheme Γm Γ Op D Context μ finalize a b v P hc hP) := by
  intro w c hacc w' ξ hw
  subst hw
  obtain ⟨hmap, hab, hopen, hfin⟩ := hacc
  obtain ⟨blk, hblk, hend⟩ := (D.pinsEnd a b).2
  obtain ⟨p, hp, hpblk⟩ := List.mem_map.mp (hmap ▸ hblk : blk ∈ c.map Prod.fst)
  have hble : b ≤ w.length := by
    have := (H w p.1 p.2 (hopen p hp)).1
    rw [hpblk] at this
    omega
  refine ⟨hab, hble, ?_⟩
  rw [← recombine_cover_eq Γm D μ w a b hab hble c hmap (fun p hp => (H w p.1 p.2 (hopen p hp)).2)]
  exact hfin

/-- Snapshot-sound plus `windowClaim_monotone` gives enduring-sound. -/
theorem windowScheme_enduringSound (D : Decomposition) (Context : Type) (μ : Entry × Nat → M)
    (finalize : Nat → Nat → M → V) (a b : Nat) (v : V) (P : Block → Prop)
    (hc : OpeningCompleteOn Γm Γ Op μ P) (hP : ∀ a b, ∀ blk ∈ D.cover a b, P blk)
    (H : OpeningSound Γm Γ Op μ) :
    EnduringSound (prefixGrowth Entry) (windowScheme Γm Γ Op D Context μ finalize a b v P hc hP) := by
  intro w c hacc w' ξ hext
  exact windowClaim_monotone Γm Context μ finalize a b v w w' ξ
    (windowScheme_snapshotSound Γm Γ Op D Context μ finalize a b v P hc hP H w c hacc w ξ rfl) hext

/-! ## Why `pinsEnd` cannot be dropped

A cover supplying **no** blocks for a positive, empty window
(`cover b b = []`, `b > 0`) lets the scheme's verifier (`windowAccepts`)
accept the empty certificate against the commitment of the **empty**
record, while `windowClaim`'s `b ≤ w.length` conjunct fails there. The
example is `binaryCover.cover` with its diagonal entries replaced by `[]`:
away from the diagonal it is `binaryCover.cover` outright, so it meets
`consecutive`, `pinsEnd`'s first conjunct and `binaryCover`'s count bound
there, and on the diagonal the empty list meets all three. Only `pinsEnd`'s
second conjunct, that some block reaches exactly `b`, fails, at every
`b > 0`. -/

/-- **The counterexample, with an example proving the other fields
    satisfiable.** A necessity witness: `pinsEnd` cannot be dropped from a
    decomposition. A cover function exists that meets `consecutive`, the
    first conjunct of `pinsEnd` and `binaryCover`'s count bound
    `2 * Nat.log2 (y - x) + 2` at every window, yet, lacking `pinsEnd`'s
    second conjunct at `[b, b)`, lets the window scheme's verifier, under any
    opener, accept the empty certificate for that window at the commitment
    of the empty record, where the window claim fails, for every `b > 0`. -/
theorem windowScheme_pinsEnd_needed (Context : Type) (μ : Entry × Nat → M)
    (finalize : Nat → Nat → M → V) (b : Nat) (hb : 0 < b) (ξ : Context) :
    ∃ cover : Nat → Nat → List Block,
      (∀ x y, x ≤ y → Consecutive ((cover x y).filter (fun blk => 0 < blk.2)) x ∧
        (((cover x y).filter (fun blk => 0 < blk.2)).map Prod.snd).sum = y - x) ∧
      (∀ x y, ∀ blk ∈ cover x y, blk.1 + blk.2 ≤ y) ∧
      (∀ x y, (cover x y).length ≤ 2 * Nat.log2 (y - x) + 2) ∧
      ¬ (∃ blk ∈ cover b b, blk.1 + blk.2 = b) ∧
      windowAccepts Γm Op (cover b b) finalize b b (finalize b b Γm.e) (Γ.C []) [] ∧
      ¬ windowClaim Γm Context μ finalize b b (finalize b b Γm.e) [] ξ := by
  refine ⟨fun x y => if x = y then [] else binaryCover.cover x y, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hxy'
    by_cases hxy : x = y
    · subst hxy; simp [Consecutive]
    · simpa [hxy] using binaryCover.consecutive x y hxy'
  · intro x y blk hblk
    by_cases hxy : x = y
    · simp [hxy] at hblk
    · simp only [if_neg hxy] at hblk
      exact (binaryCover.pinsEnd x y).1 blk hblk
  · intro x y
    by_cases hxy : x = y
    · simp [hxy]
    · simpa [hxy] using binaryCover.count x y
  · simp
  · exact ⟨by simp, Nat.le_refl b, by simp, rfl⟩
  · rintro ⟨-, hble, -⟩
    simp only [List.length_nil] at hble
    omega

/-- **The certificate-length bound**, structural: an accepted certificate's
    blocks are `D.cover a b` by `V`'s own definition, so its length is
    bounded by `D.bound a b`; it needs neither `H` nor `hc`. -/
theorem windowScheme_certLen (D : Decomposition) (Context : Type) (μ : Entry × Nat → M)
    (finalize : Nat → Nat → M → V) (a b : Nat) (v : V) (P : Block → Prop)
    (hc : OpeningCompleteOn Γm Γ Op μ P)
    (hP : ∀ a b, ∀ blk ∈ D.cover a b, P blk) (h : Comm) (c : Cert M) (hacc : (windowScheme Γm Γ Op D Context μ finalize a b v P hc hP).V h c) :
    c.length ≤ D.bound a b := by
  obtain ⟨hmap, _⟩ := hacc
  rw [← List.length_map (f := Prod.fst), hmap]
  exact D.count a b

/-- **The prefix bound.** At the binary cover and `a = 0`, an accepted
    certificate opens at most `Nat.log2 b + 1` blocks, one per set bit of
    `b` at most (`binaryCover_prefix_bound`); the loose
    `binaryCover.bound 0 b` is not used. -/
theorem prefixScheme_certLen (Context : Type) (μ : Entry × Nat → M) (finalize : Nat → Nat → M → V)
    (b : Nat) (v : V) (hc : OpeningCompleteOn Γm Γ Op μ Aligned) (h : Comm) (c : Cert M)
    (hacc : (windowScheme Γm Γ Op binaryCover Context μ finalize 0 b v Aligned hc
      binaryCover_aligned).V h c) :
    c.length ≤ Nat.log2 b + 1 := by
  obtain ⟨hmap, _⟩ := hacc
  rw [← List.length_map (f := Prod.fst), hmap]
  exact binaryCover_prefix_bound b

/-- **The refutation-absence bound.** The prefix bound at the refutation
    instance (`Log.QueryProof.refuteMeasure`, finalized by emptiness): an
    accepted certificate opens at most `Nat.log2 b + 1` blocks. It bounds the
    number of openings, not their size, since each opening carries its
    block's refutations. -/
theorem refutationAbsence_certLen (Context : Type) (refutes : Entry → Bool) (b : Nat)
    (Opr : BlockOpener Comm (List Entry))
    (hc : OpeningCompleteOn (listMonoid Entry) Γ Opr
      (fun p => Log.QueryProof.refuteMeasure refutes p.1) Aligned) (h : Comm) (c : Cert (List Entry))
    (hacc : (windowScheme (listMonoid Entry) Γ Opr binaryCover Context
      (fun p => Log.QueryProof.refuteMeasure refutes p.1) (fun _ _ x => List.isEmpty x)
      0 b true Aligned hc binaryCover_aligned).V h c) :
    c.length ≤ Nat.log2 b + 1 :=
  prefixScheme_certLen (listMonoid Entry) Γ Opr Context _ _ b true hc h c hacc

/-! ## The size of a certificate

The module doc's "The size of a certificate, and which members it is
bounded for" is the argument; these are its statements. -/

/-- **`FoldBounded`**: every window's fold costs at most `s` of the
    window's width — a bound on the summaries that folds actually produce,
    not on every inhabitant of the carrier. -/
def FoldBounded (size : M → Nat) (μ : Entry × Nat → M) (s : Nat → Nat) : Prop :=
  ∀ (w : Record Entry) (a b : Nat), a ≤ b → b ≤ w.length → size (indexedFold Γm μ w a b) ≤ s (b - a)

/-- The cost of a certificate: the summed sizes of its opened summaries.
    Block descriptors are not counted; there are at most `D.bound a b` of
    them (`windowScheme_certLen`). -/
def certCost (size : M → Nat) (c : Cert M) : Nat :=
  (c.map fun p => size p.2).sum

/-- The cost of a certificate is at most its length times any per-opening
    bound. -/
theorem certCost_le (size : M → Nat) (c : Cert M) (k : Nat) (h : ∀ p ∈ c, size p.2 ≤ k) :
    certCost size c ≤ c.length * k := by
  induction c with
  | nil => simp [certCost]
  | cons p ps ih =>
      have hp := h p List.mem_cons_self
      have hps := ih (fun x hx => h x (List.mem_cons_of_mem p hx))
      simp only [certCost, List.map_cons, List.sum_cons, List.length_cons] at hps ⊢
      rw [Nat.add_mul, Nat.one_mul]
      omega

/-- A member of a list of naturals is at most its sum. -/
theorem le_sum_of_mem {l : List Nat} {x : Nat} (h : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => cases h
  | cons y ys ih =>
      rcases List.mem_cons.mp h with h | h
      · simp [h]
      · have := ih h; simp only [List.sum_cons]; omega

/-- **`windowScheme_certCost`**: an accepted certificate for a `FoldBounded`
    measure costs at most the decomposition's opening bound times `s` of the
    window's width. Every accepted certificate at `Γ.C w` is covered, not
    only the honest one: `OpeningSound` makes each opened summary the true
    fold of its block, which costs at most `s` of that block's width. That
    width is at most `b - a`: a positive-width block is one of the blocks
    `D.consecutive` sums to `b - a`, and a zero-width block has width `0`.
    `s` is asked to be monotone so that `s` of the block's width is at most
    `s (b - a)`. -/
theorem windowScheme_certCost (D : Decomposition) (Context : Type) (μ : Entry × Nat → M)
    (finalize : Nat → Nat → M → V) (a b : Nat) (v : V) (P : Block → Prop)
    (hc : OpeningCompleteOn Γm Γ Op μ P) (hP : ∀ a b, ∀ blk ∈ D.cover a b, P blk)
    (H : OpeningSound Γm Γ Op μ) (size : M → Nat) (s : Nat → Nat)
    (hs : ∀ {i j : Nat}, i ≤ j → s i ≤ s j) (hμ : FoldBounded Γm size μ s)
    (w : Record Entry) (c : Cert M)
    (hacc : (windowScheme Γm Γ Op D Context μ finalize a b v P hc hP).V (Γ.C w) c) :
    certCost size c ≤ D.bound a b * s (b - a) := by
  have hlen := windowScheme_certLen Γm Γ Op D Context μ finalize a b v P hc hP (Γ.C w) c hacc
  obtain ⟨hmap, hab, hopen, _⟩ := hacc
  have hterm : ∀ p ∈ c, size p.2 ≤ s (b - a) := by
    intro p hp
    obtain ⟨hp', hmeq⟩ := H w p.1 p.2 (hopen p hp)
    have hwid : p.1.2 ≤ b - a := by
      rcases Nat.eq_zero_or_pos p.1.2 with hz | hpz
      · omega
      · have hmemfilt : p ∈ c.filter (fun p => 0 < p.1.2) :=
          List.mem_filter.mpr ⟨hp, by simpa using hpz⟩
        have hsum := (cover_filter D hab c hmap).2
        have hle := le_sum_of_mem (List.mem_map_of_mem (f := fun p : Block × M => p.1.2) hmemfilt)
        unfold sumLen at hsum
        dsimp only at hle
        omega
    have hbound : size p.2 ≤ s p.1.2 := by
      have hraw := hμ w p.1.1 (p.1.1 + p.1.2) (Nat.le_add_right _ _) hp'
      rw [show p.1.1 + p.1.2 - p.1.1 = p.1.2 by omega] at hraw
      rw [hmeq]
      exact hraw
    exact Nat.le_trans hbound (hs hwid)
  exact Nat.le_trans (certCost_le size c _ hterm) (Nat.mul_le_mul_right _ hlen)

/-- **`listFold_size`**: the free collapse's fold of `[a, b)` is the
    window's own entries, so under the size that counts entries it costs
    exactly the window's width. -/
theorem listFold_size (E : Type) (w : Record E) (a b : Nat) (hab : a ≤ b) (hb : b ≤ w.length) :
    (indexedFold (listMonoid E) (fun p => [p.1]) w a b).length = b - a := by
  rw [indexedFold_raw (listMonoid E) (fun e => [e]), rangeFold_eq_foldAll_slice,
    foldAll_eq_of_isListHom (listMonoid E) (fun l : List E => l) rfl (fun _ _ => rfl),
    length_slice w hab hb]

/-- **`list_not_foldBounded`**: the free collapse is outside every bound
    that falls below the identity at some width `k`. At entry count, the
    fold of `[0, k)` over any record of length `k` costs `k`
    (`listFold_size`), which exceeds `s k`. `Inhabited E` supplies that
    record. -/
theorem list_not_foldBounded (E : Type) [Inhabited E] (s : Nat → Nat) (k : Nat) (hk : s k < k) :
    ¬ FoldBounded (listMonoid E) (fun l : List E => l.length) (fun p => [p.1]) s := by
  intro h
  have hle := h (List.replicate k default) 0 k (Nat.zero_le k) (by simp)
  dsimp only at hle
  rw [listFold_size E _ 0 k (Nat.zero_le k) (by simp), Nat.sub_zero] at hle
  omega

/-! ### The count summary

Counting the entries of a window that satisfy a predicate is a fold into
natural-number addition (`Log.countMonoid`), blind to the index. At the
size that charges a count its bits, every window's count fits in
`log₂ (b − a) + 1` bits, a monotone bound, so the count's certificates are
polylogarithmic in bits. -/

/-- The count measure: one for an entry satisfying `p`, zero otherwise. -/
def countMeasure (p : Entry → Bool) : Entry × Nat → Nat :=
  fun q => if p q.1 then 1 else 0

/-- A list's count is at most its length. -/
theorem foldAll_count_le (p : Entry → Bool) (l : Record Entry) :
    foldAll countMonoid (fun e => if p e then 1 else 0) l ≤ l.length := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
      have h := foldAll_append countMonoid (fun e => if p e then 1 else 0) [x] xs
      simp only [List.singleton_append] at h
      rw [h]
      show 0 + (if p x then 1 else 0) + _ ≤ _
      simp only [List.length_cons]
      split <;> omega

/-- **The count is bounded in bits.** Every window's count costs at most
    `log₂ (b − a) + 1` bits. -/
theorem count_foldBounded (p : Entry → Bool) :
    FoldBounded countMonoid (fun n => Nat.log2 n + 1) (countMeasure p)
      (fun k => Nat.log2 k + 1) := by
  intro w a b hab hb
  show Nat.log2 (indexedFold countMonoid (fun q => (fun e => if p e then 1 else 0) q.1) w a b) + 1
    ≤ Nat.log2 (b - a) + 1
  rw [indexedFold_raw countMonoid (fun e => if p e then 1 else 0), rangeFold_eq_foldAll_slice]
  have hle := foldAll_count_le p (slice w a b)
  rw [length_slice w hab hb] at hle
  have := log2_mono hle
  omega

/-- **The cost of a count.** An accepted certificate for a count window over
    `[a, b)` costs at most the decomposition's opening bound times
    `log₂ (b − a) + 1` bits: `windowScheme_certCost` at the count measure,
    under an opener sound and complete on the decomposition's blocks. -/
theorem count_certCost (Opc : BlockOpener Comm Nat) (p : Entry → Bool) (Dc : Decomposition)
    (Context : Type) (finalize : Nat → Nat → Nat → V) (a b : Nat) (v : V) (Pc : Block → Prop)
    (hc : OpeningCompleteOn countMonoid Γ Opc (countMeasure p) Pc)
    (hP : ∀ a b, ∀ blk ∈ Dc.cover a b, Pc blk) (H : OpeningSound countMonoid Γ Opc (countMeasure p))
    (w : Record Entry) (c : Cert Nat)
    (hacc : (windowScheme countMonoid Γ Opc Dc Context (countMeasure p) finalize a b v Pc hc hP).V
      (Γ.C w) c) :
    certCost (fun n => Nat.log2 n + 1) c ≤ Dc.bound a b * (Nat.log2 (b - a) + 1) :=
  windowScheme_certCost countMonoid Γ Opc Dc Context (countMeasure p) finalize a b v Pc hc hP H _ _
    (fun h => Nat.succ_le_succ (log2_mono h)) (count_foldBounded p) w c hacc

/-! ### Absence is a count

The refutation-absence claim collects the refuting entries of `[0, b)` and
asks the collection to be empty. The collection is a list, whose summary is
unbounded (`refutationAbsence_certLen` bounds the openings, not their size).
But emptiness is the count at zero: the number of refuting entries is `0`
exactly when none refutes. So the claim is the count window claim finalized
at `0` (`refutationAbsence_iff_count`), and the count's bounds apply
unchanged: an accepted certificate costs at most
`(2⌊log₂ b⌋ + 2)(⌊log₂ b⌋ + 1)` bits (`absence_count_certCost`). That is
the sense in which a fixed-window absence, such as the expiry of a key, is
eusynoptic: what the verifier must be shown about a window is one number of
logarithmically many bits per block, not the entries. The bound rests on an
opener sound and complete for the count of this `refutes` predicate on
aligned blocks, that is, one that commits to each aligned block's count of
refuting entries (a count-annotated tree); a plain Merkle or CT tree does
not give it. -/

/-- The bridge on lists: the refutations collected are empty exactly when
    their count is zero. -/
theorem refutations_isEmpty_iff_count (refutes : Entry → Bool) (l : List Entry) :
    (foldAll (listMonoid Entry) (Log.QueryProof.refuteMeasure refutes) l).isEmpty = true ↔
      foldAll countMonoid (fun e => if refutes e then 1 else 0) l = 0 := by
  induction l with
  | nil => simp [foldAll_nil, listMonoid, countMonoid]
  | cons x xs ih =>
      have h1 := foldAll_append (listMonoid Entry) (Log.QueryProof.refuteMeasure refutes) [x] xs
      have h2 := foldAll_append countMonoid (fun e => if refutes e then 1 else 0) [x] xs
      simp only [List.singleton_append, foldAll_singleton] at h1 h2
      rw [h1, h2]
      simp only [listMonoid, countMonoid] at ih ⊢
      cases h : refutes x <;> simp_all [Log.QueryProof.refuteMeasure, List.isEmpty_iff]

/-- **Absence is the count at zero.** The fixed-window refutation-absence
    claim over `[0, b)` is the count window claim finalized by `n = 0`. -/
theorem refutationAbsence_iff_count (refutes : Entry → Bool) (b : Nat)
    (w : Record Entry) (ξ : Context) :
    Log.QueryProof.refutationAbsenceClaim (Context := Context) refutes b w ξ ↔
      windowClaim countMonoid Context (countMeasure refutes)
        (fun _ _ n => decide (n = 0)) 0 b true w ξ := by
  show (b ≤ w.length ∧ _) ↔ (0 ≤ b ∧ b ≤ w.length ∧ _)
  have hraw := indexedFold_raw countMonoid (fun e => if refutes e then 1 else 0) w 0 b
  have hs : slice w 0 b = w.take b := List.drop_zero
  unfold countMeasure
  rw [hraw, rangeFold_eq_foldAll_slice, hs]
  unfold Log.QueryProof.prefixFold
  constructor
  · rintro ⟨hb, h⟩
    exact ⟨Nat.zero_le b, hb, by simpa using (refutations_isEmpty_iff_count refutes _).mp h⟩
  · rintro ⟨_, hb, h⟩
    exact ⟨hb, (refutations_isEmpty_iff_count refutes _).mpr (by simpa using h)⟩

/-- **The cost of absence.** An accepted count certificate for the absence
    window `[0, b)` over the binary cover costs at most
    `(2⌊log₂ b⌋ + 2)(⌊log₂ b⌋ + 1)` bits (`binaryCover.bound 0 b` openings,
    each at most `⌊log₂ b⌋ + 1` bits), under an opener sound and complete on
    aligned blocks. -/
theorem absence_count_certCost {Comm : Type} (Γ : Commitment (prefixGrowth Entry) Comm)
    (Opc : BlockOpener Comm Nat) (refutes : Entry → Bool) (b : Nat)
    (hc : OpeningCompleteOn countMonoid Γ Opc (countMeasure refutes) Aligned)
    (H : OpeningSound countMonoid Γ Opc (countMeasure refutes)) (w : Record Entry) (c : Cert Nat)
    (hacc : (windowScheme countMonoid Γ Opc binaryCover Context (countMeasure refutes)
      (fun _ _ n => decide (n = 0)) 0 b true Aligned hc binaryCover_aligned).V (Γ.C w) c) :
    certCost (fun n => Nat.log2 n + 1) c ≤ (2 * Nat.log2 b + 2) * (Nat.log2 b + 1) := by
  have h := count_certCost Γ Opc refutes binaryCover Context _ 0 b true Aligned hc
    binaryCover_aligned H w c hacc
  simpa [binaryCover] using h

/-! ## Under the boundary theorem

`Log.Boundary.representation` is stated over a scheme shape — `Verify`: any
`Consecutive` tiling whose blocks open, recombined through the monoid and
finalized — and four hypotheses. The construction above discharges three of
them from its own two opening hypotheses; the fourth is a property of the
finalizer alone.
- `windowQuery_local`: the query the construction answers, the finalized
  fold, is window-local (`Log.Indexed.indexedFold_local`).
- `sound_of_openingSound`: `Sound` follows from `OpeningSound` alone. Every
  block of an accepted `Verify` tiling opens honestly, so the tiling's
  recombination *is* the fold (`recombine_honest`); no cover shape is
  consulted. That is also why the concrete verifier's exact-cover match is
  stricter than `Verify`, never weaker.
- `complete_of_openingCompleteOn`: `Complete` follows from
  `OpeningCompleteOn` on the blocks the decomposition supplies, the
  certificate being `buildCert` over the positive-length blocks of
  `D.cover a b`.
- `NonOverRevealing` holds for any finalizer injective at each window
  (`Log.Boundary.nonOverRevealing_of_injective`). -/

/-- The window query the construction answers: the fold, finalized. -/
def windowQuery (μ : Entry × Nat → M) (finalize : Nat → Nat → M → V) (a b : Nat)
    (w : Record Entry) (_hab : a ≤ b) (_hb : b ≤ w.length) : V :=
  finalize a b (indexedFold Γm μ w a b)

theorem windowQuery_local (μ : Entry × Nat → M) (finalize : Nat → Nat → M → V) :
    QueryLocal (windowQuery Γm μ finalize) := by
  intro a b w w' hab hb hb' hs
  show finalize a b (indexedFold Γm μ w a b) = finalize a b (indexedFold Γm μ w' a b)
  rw [indexedFold_local Γm μ w w' hs]

/-- **`Sound`, from `OpeningSound` alone.** -/
theorem sound_of_openingSound (μ : Entry × Nat → M) (finalize : Nat → Nat → M → V)
    (H : OpeningSound Γm Γ Op μ) : Sound Γm Γ Op.openBlock finalize (windowQuery Γm μ finalize) := by
  intro w a b hab hb c v hV
  obtain ⟨hcons, heq, hopen, hfin⟩ := hV
  rw [← hfin]
  show finalize a b (recombine Γm c) = finalize a b (indexedFold Γm μ w a b)
  rw [recombine_honest Γm μ w c a hcons (fun p hp => (H w p.1 p.2 (hopen p hp)).2) (by omega), heq]

/-- **`Complete`, from `OpeningCompleteOn` on the decomposition's blocks.**
    The certificate is `buildCert` over the positive-length blocks of
    `D.cover a b`, whose tiling and span `Decomposition.consecutive`
    supplies. -/
theorem complete_of_openingCompleteOn (D : Decomposition) (μ : Entry × Nat → M)
    (finalize : Nat → Nat → M → V) (P : Block → Prop) (hc : OpeningCompleteOn Γm Γ Op μ P)
    (hP : ∀ a b, ∀ blk ∈ D.cover a b, P blk) :
    Complete Γm Γ Op.openBlock finalize (windowQuery Γm μ finalize) := by
  intro w a b hab hb
  let l := (D.cover a b).filter (fun blk => 0 < blk.2)
  have hpresent : ∀ blk ∈ l, blk.1 + blk.2 ≤ w.length :=
    fun blk hblk => Nat.le_trans ((D.pinsEnd a b).1 blk (List.mem_filter.mp hblk).1) hb
  have hmap := buildCert_map_fst Γm μ w l
  have hcons : Consecutive ((buildCert Γm μ w l).map Prod.fst) a := by
    rw [hmap]; exact (D.consecutive a b hab).1
  have hsum : sumLen (buildCert Γm μ w l) = b - a := by
    rw [sumLen_eq, hmap]; exact (D.consecutive a b hab).2
  refine ⟨buildCert Γm μ w l, hcons, by omega,
    buildCert_open Γm Γ Op μ w P hc l hpresent (fun blk hblk => hP a b blk (List.mem_filter.mp hblk).1),
    ?_⟩
  rw [recombine_honest Γm μ w _ a hcons (buildCert_honest Γm μ w l) (by omega), hsum,
    show a + (b - a) = b by omega]
  rfl

/-- **The bridge.** A certificate the concrete verifier accepts is, with its
    zero-length blocks dropped, one `Verify` accepts at the same value: the
    tiling and span of the filtered list are `Decomposition.consecutive`'s
    (`cover_filter`), and every filtered block opened already. -/
theorem accepted_verifies (D : Decomposition) (Context : Type)
    (μ : Entry × Nat → M)
    (finalize : Nat → Nat → M → V) (a b : Nat) (v : V) (P : Block → Prop)
    (hc : OpeningCompleteOn Γm Γ Op μ P)
    (hP : ∀ a b, ∀ blk ∈ D.cover a b, P blk) (h : Comm) (c : Cert M)
    (hacc : (windowScheme Γm Γ Op D Context μ finalize a b v P hc hP).V h c) :
    Verify Γm Op.openBlock finalize h a b
      (c.filter (fun p => 0 < p.1.2)) v :=
by
  obtain ⟨hmap, hab, hopen, hfin⟩ := hacc
  obtain ⟨hcons, hsum⟩ := cover_filter D hab c hmap
  exact ⟨hcons, by omega, fun p hp => hopen p (List.mem_filter.mp hp).1, hfin⟩

/-- **The boundary theorem, applied to this construction.** Window-locality,
    soundness and completeness come from the construction's own opening
    hypotheses; `NonOverRevealing` is the theorem's named property of the
    finalizer, taken as given. -/
theorem windowScheme_representation (D : Decomposition) (μ : Entry × Nat → M)
    (finalize : Nat → Nat → M → V) (P : Block → Prop) (hc : OpeningCompleteOn Γm Γ Op μ P)
    (hP : ∀ a b, ∀ blk ∈ D.cover a b, P blk) (H : OpeningSound Γm Γ Op μ)
    (hfaithful : NonOverRevealing Γm Γ Op.openBlock finalize) :
    ∃ hh : Summary M Entry, IsLocalHom Γm hh ∧
      ∀ (w : Record Entry) (a b : Nat) (hab : a ≤ b) (hb : b ≤ w.length),
        windowQuery Γm μ finalize a b w hab hb = finalize a b (hh a b w hab hb) :=
  representation Γm Γ Op.openBlock finalize (windowQuery Γm μ finalize)
    (windowQuery_local Γm μ finalize) (sound_of_openingSound Γm Γ Op μ finalize H)
    (complete_of_openingCompleteOn Γm Γ Op D μ finalize P hc hP) hfaithful

end Log.Window
