import Instance.QueryProof

/-!
# Instance.Window — a bounded scheme over any window `[a, b)`, not only `[0, b)`

**STATEMENTS ONLY.** Every theorem and every proof-carrying structure field below
is `sorry`. Only `binaryCover`'s `cover` field and the small helpers it is built
from (`trailingZeros`, `chooseExp`, `greedyAux`, `greedyCover`) are genuine,
complete definitions — no `sorry` inhabits a computational value in this file, and
the `decide`-closed `example`s at the end verify them for real, against the
concrete literal covers a reviewer can read directly. A statement here that is
TRUE but weaker than the goal, or a statement that is FALSE, is exactly the
defect a later proving pass would either paper over or get stuck on.

## Why this module exists

The calculus's own fixed-window terms range over `[a, b)`: `Witness.Grammar.
Term.checkedFixed` unfolds to `rangeClaim` over `rangeFold … a b := foldAll Γm μ
((w.take b).drop a)` (`Witness/Grammar.lean:105-141`). The only *bounded*
(certificate-length-`O(log)`) construction this package has,
`Instance.QueryProof.blockScheme`, is stated for the prefix `queryClaim` over
`[0, b)` only (`Instance/QueryProof.lean:293-434`), with at most `Nat.log2 b + 1`
openings (`blockScheme_certLen`, :492-505). A window cannot be recovered from two
prefix answers unless the fold monoid has inverses, which the paper's own monoids
(a refutation list, `max`, boolean `or` — `docs/calculus.qmd`) do not. So
`endurance_construction` supplies an *unbounded* enduring-sound scheme for every
window (`Witness.Grammar.rangeClaim_enduring_exists`, oracle-stratum,
whole-witnessing-prefix certificate), but nothing bounded reaches past `a = 0`.

The target, in three layers:

1. A scheme stated over a *decomposition supplied by the structure*, with its
   coverage/reach/count facts as hypotheses on that decomposition rather than
   proved once for one fixed layout (`Decomposition`, `windowScheme` below).
2. The binary-tree instance: *aligned* power-of-two intervals — the shape a
   binary Merkle subtree actually covers, one hash per internal node — not
   `Instance.QueryProof.blocks`' own low-bit-first layout, whose larger blocks
   (e.g. `blocks 6 = [(0,2),(2,4)]`, containing `[2,6)`) are not aligned dyadic
   intervals (`binaryCover` below).
3. A concrete Merkle opener meeting `OpeningSound`/`OpeningComplete` is **out of
   scope here**: this module states the interface and the aligned instance
   only, leaving `Op : BlockOpener Comm M` abstract throughout, exactly as
   `Instance.QueryProof` does ("No Merkle hashing anywhere,"
   `Instance/QueryProof.lean:44`).

Generalizing the prefix scheme to windows also exposes a soundness condition the
prefix form hides for free: the prefix scheme recovers `queryClaim`'s
`b ≤ w.length` conjunct from the *reach* of its blocks (`withOffsets_reach_le`,
`Instance/QueryProof.lean:197-210`, consumed at `blockScheme_snapshotSound`,
:454-479) — and its only empty window is `b = 0`, where that conjunct is
trivial. Generalized to `[a, b)`, an empty window can sit at any `a = b > 0`,
where a decomposition supplying *no* blocks lets a verifier accept an empty
certificate at *any* commitment, including one for a record strictly shorter
than `b` — `windowScheme_pinsEnd_needed` below states this counterexample
directly, isolating reach-to-`b` as the condition that forecloses it.

## Module layout and the import-order constraint

`rangeFold` lives in `Witness.Grammar`, which imports `Instance.QueryProof` — so
this module (which `Instance.QueryProof` itself must remain importable from, per
`Instance.lean`'s aggregation) cannot import `Witness.Grammar` without inverting
that layering. **`windowFold` is defined locally here**, with the identical body
`rangeFold` has, and the **bridging lemma** identifying the two by name lives in
`Witness/Grammar.lean` instead (`windowFold_eq_rangeFold`), where both symbols
are in scope after that file gains `import Instance.Window` — the one place the
import order allows it. The theorem connecting `windowScheme` to `checkedFixed`'s
own claim (`checkedFixed_bounded_scheme`) sits beside it, for the same reason: it
needs both this module's scheme and `Witness.Grammar`'s `Term`/`denote`.

## What is reused, what is new

`FoldMonoid`, `foldAll`, `foldAll_append`, `Block`, `blockFold`, `BlockOpener`,
`OpeningSound`, `OpeningComplete` are `Instance.QueryProof`'s, reused verbatim
(`open Instance.QueryProof` below) — nothing about the fold algebra or the
abstract opening relation changes for windows. What is new is the *decomposition*
layer `blockScheme` hard-codes to `Instance.QueryProof.blocks`: `Decomposition`
pulls it out as a supplied interface, `windowScheme` is `blockScheme` generalized
to consume one, and `binaryCover` is the one instance this module supplies,
built to be genuinely *aligned* (unlike `blocks`), justified against
`Aligned` below.
-/

namespace Instance.Window

open EonEalm
open Instance.QueryProof

variable {Entry Context : Type}

/-! ## The window fold `[a, b)`, local to this module

Identical in body to `Witness.Grammar.rangeFold` — see the module doc for why it
cannot simply be imported, and `windowFold_eq_rangeFold` (`Witness/Grammar.lean`,
added by this module's own item 10) for the bridging lemma identifying them. -/

/-- `[a, b)` of `w`, via `μ`: take the first `b` entries, then drop the first `a`
    of those — the same take-then-drop framing `Witness.Grammar.rangeFold` uses,
    for the same reason (monotonicity needs only `(w ++ u).take b = w.take b`,
    identically for any `a`). -/
def windowFold {M : Type} (Γm : FoldMonoid M) (μ : Entry → M) (w : Record Entry) (a b : Nat) :
    M :=
  foldAll Γm μ ((w.take b).drop a)

variable {M : Type} (Γm : FoldMonoid M) {V : Type}

/-! ## The claim, matching `rangeClaim`'s shape exactly -/

/-- The window-query claim: the fold over `w[a, b)`, finalized, equals `v` — and
    `b` is actually available (`b ≤ w.length`). Same shape as `Witness.Grammar.
    rangeClaim` and `Instance.QueryProof.queryClaim`; stated independently here
    (over `windowFold`, not `rangeFold`) per the import-order constraint above. -/
def windowClaim (Context : Type) (μ : Entry → M) (finalize : M → V) (a b : Nat) (v : V) :
    Claim Entry Context :=
  fun w _ => b ≤ w.length ∧ finalize (windowFold Γm μ w a b) = v

/-- `Determined`, by the same argument `rangeClaim_determined`/`queryClaim_
    determined` give: the claim ignores `ξ` by construction. -/
theorem windowClaim_determined (Context : Type) (μ : Entry → M) (finalize : M → V) (a b : Nat)
    (v : V) : Determined (windowClaim Γm Context μ finalize a b v) := by
  sorry

/-- `Monotone`, by the same argument `rangeClaim_monotone` gives: extending the
    record cannot touch entries below `b`, for any `a`. -/
theorem windowClaim_monotone (Context : Type) (μ : Entry → M) (finalize : M → V) (a b : Nat)
    (v : V) : Monotone (windowClaim Γm Context μ finalize a b v) := by
  sorry

/-! ## `Decomposition` — the block-supply interface `blockScheme` hard-codes

`Instance.QueryProof.blockScheme` is built directly against `blocks b`
(`Instance/QueryProof.lean:404`); its three proofs (`completeness`,
`blockScheme_snapshotSound`, `blockScheme_certLen`) each consume one fact about
that one decomposition — coverage (`blockLens_sum`, used at `blocks_fold_eq`),
reach to `b` (`blockLens_ne_nil`, chained through `withOffsets_reach_le`, used at
`blockScheme_snapshotSound`), and the count bound (`blocks_length_le`).
`Decomposition` below names the same three obligations for an arbitrary
structure's own decomposition, so `windowScheme` need not be re-proved per
layout — every fact `blockScheme`'s three proofs consume about `blocks` becomes
a field here instead. -/

/-- `l` is laid out consecutively from `start`: each block's offset is the sum of
    every earlier block's length, in order. The structural recursion on `l`
    terminates automatically (Lean's equation compiler decreases on the list
    constructor); no `termination_by` is needed. -/
def Consecutive : List Block → Nat → Prop
  | [], _ => True
  | (off, len) :: rest, start => off = start ∧ Consecutive rest (start + len)

/-- A supplier of window decompositions, generalizing `Instance.QueryProof.
    blocks`/`withOffsets` to an arbitrary `cover`. Every field is the precise
    obligation a specific theorem below needs — see each field's own doc comment
    for which one.

    Reach (`pinsEnd`) is stated **unconditionally over all `a b`**, not only
    `a ≤ b`: the empty-window counterexample (`windowScheme_pinsEnd_needed`)
    needs it to constrain `cover b b` specifically, and `a > b` needs no
    separate carve-out since a decomposition is free to supply the same
    zero-length pin there too. `consecutive` is likewise stated **over all
    `a b`**, not scoped to `a ≤ b`: `b - a` is Nat's *truncating* subtraction,
    so for `a > b` the field's sum equation reads `… = 0`, forcing the
    positive-length blocks to be empty — exactly the constraint an inverted
    window needs (a `cover a b` with `a > b` that still supplies a positive-
    length block, e.g. `cover a b := [(0, b)]` whenever `a > b`, is otherwise
    unconstrained by every other field, and is exactly the counterexample that
    makes an `a ≤ b`-scoped version of `windowScheme_snapshotSound` false —
    see that theorem's own doc comment). The truncation is not a gap this
    field must dodge; it is what forbids stray positive blocks in an inverted
    window, so the unconditional form is both the stronger statement and the
    one `binaryCover` (whose `cover` is the degenerate pin `(b, 0)` for every
    `a ≥ b`) satisfies for free.

    `pinsEnd` carries **two** conjuncts, not merely "some block of `cover a b`
    ends exactly at `b`": `consecutive` alone bounds only the *positive*-length
    blocks (filtered out from it, so the field stays satisfiable alongside a
    pin); nothing forces every block — positive- or zero-length — supplied by
    `cover a b` to stay within `[0, b]`. A `cover` could satisfy `consecutive`,
    a one-conjunct `pinsEnd`, and `count` while also including a garbage
    zero-length block at an arbitrary out-of-range offset, and `windowScheme`'s
    `completeness` would then be unprovable for it: `hc : OpeningComplete`
    needs presence (`blk.1 + blk.2 ≤ w.length`) to manufacture an honest
    opening for *every* block `V` demands (`c.map Prod.fst = cover a b`), and
    nothing in the one-conjunct field supplies it for that stray block. The
    first conjunct below closes this: every block of `cover a b` ends at or
    before `b`, not only the one `pinsEnd`'s second conjunct designates. -/
structure Decomposition where
  /-- The blocks covering window `[a, b)`. -/
  cover : Nat → Nat → List Block
  /-- The certificate-length bound this decomposition promises, consumed by
      `windowScheme_certLen`. -/
  bound : Nat → Nat → Nat
  /-- **Coverage.** For every `a b` — not only `a ≤ b`, see the structure's own
      doc comment for why the unconditional form is both required and free —
      the positive-length blocks of `cover a b` are laid out consecutively
      from `a` and their lengths sum to exactly `b - a` (Nat-truncating, `0`
      when `a > b`) — the fact `windowScheme`'s `completeness` needs to
      exhibit a certificate whose recombination equals `windowFold w a b`
      (`blockScheme`'s own `completeness` uses `blocks_fold_eq`, this field's
      analogue), and the fact `windowScheme_snapshotSound` needs to rule out a
      `cover` that supplies stray positive-length blocks for an inverted
      window `a > b`. Restricted to positive-length blocks so a decomposition
      may still supply a zero-length pin (for `pinsEnd`) without it disturbing
      the sum. -/
  consecutive : ∀ a b,
    Consecutive ((cover a b).filter (fun blk => 0 < blk.2)) a ∧
      (((cover a b).filter (fun blk => 0 < blk.2)).map Prod.snd).sum = b - a
  /-- **Reach**, two halves (see the structure's own doc comment for why the
      first is here at all). Every block of `cover a b` ends at or before
      `b` — the fact `windowScheme`'s `completeness` needs so that `hc :
      OpeningComplete`'s presence precondition is met for *every* block the
      certificate must open, not only the positive-length ones `consecutive`
      bounds. Some block ends exactly at `b` — the fact
      `windowScheme_snapshotSound` needs to recover `windowClaim`'s own
      `b ≤ w.length` conjunct from `OpeningSound`'s presence half applied to
      *that one block* directly, a strictly shorter route than
      `blockScheme_snapshotSound`'s own summed argument over
      `withOffsets_reach_le`. `windowScheme_pinsEnd_needed` below mechanizes
      this second half's necessity as a counterexample; the first half's own
      necessity is argued in this structure's own doc comment above rather
      than by a second mechanized counterexample. -/
  pinsEnd : ∀ a b, (∀ blk ∈ cover a b, blk.1 + blk.2 ≤ b) ∧ ∃ blk ∈ cover a b, blk.1 + blk.2 = b
  /-- **Count.** `windowScheme_certLen`'s own conclusion, restated as the
      decomposition's promise: an accepted certificate's blocks are exactly
      `cover a b` (by construction of `windowScheme`'s verifier), so its length
      is `(cover a b).length`, bounded here by `bound a b`. -/
  count : ∀ a b, (cover a b).length ≤ bound a b

variable {Comm : Type} (Γ : Commitment Entry Comm) (Op : BlockOpener Comm M)

/-! ## The window scheme, over a supplied `Decomposition`

Exactly `blockScheme`'s own shape (`Instance/QueryProof.lean:404-434`), with
`D.cover a b` standing in for the hard-coded `blocks b`. -/

/-- The window-summary scheme: a certificate is a list of `(block, summary)`
    pairs matching `D.cover a b` exactly, each summary opened against the
    commitment through `Op`, and the finalized recombination equal to the
    claimed answer — `blockScheme`, generalized past `[0, b)`. -/
def windowScheme (D : Decomposition) (Context : Type) (μ : Entry → M) (finalize : M → V)
    (a b : Nat) (v : V) (hc : OpeningComplete Γm μ Γ Op) :
    Scheme Γ (windowClaim Γm Context μ finalize a b v) where
  Proof := List (Block × M)
  V := fun h c =>
    c.map Prod.fst = D.cover a b ∧
      (∀ p ∈ c, Op.openBlock h p.1 p.2) ∧
      finalize (c.foldl (fun acc p => Γm.op acc p.2) Γm.e) = v
  completeness := by
    sorry

/-- Snapshot-sound under `H` (`OpeningSound`): acceptance forces every opened
    block genuinely present, `D.pinsEnd`'s designated end-block among them
    recovering `b ≤ w.length` directly (the one-block route, not
    `blockScheme_snapshotSound`'s summed one), and the finalized combination of
    the *true* block folds equal to `v`, which `D.consecutive` identifies with
    `windowFold`. -/
theorem windowScheme_snapshotSound (D : Decomposition) (Context : Type) (μ : Entry → M)
    (finalize : M → V) (a b : Nat) (v : V) (hc : OpeningComplete Γm μ Γ Op)
    (H : OpeningSound Γm μ Γ Op) :
    SnapshotSound (windowScheme Γm Γ Op D Context μ finalize a b v hc) := by
  sorry

/-- Snapshot-sound plus `windowClaim_monotone` gives enduring-sound directly, the
    same lift `blockScheme_enduringSound` performs. -/
theorem windowScheme_enduringSound (D : Decomposition) (Context : Type) (μ : Entry → M)
    (finalize : M → V) (a b : Nat) (v : V) (hc : OpeningComplete Γm μ Γ Op)
    (H : OpeningSound Γm μ Γ Op) :
    EnduringSound (windowScheme Γm Γ Op D Context μ finalize a b v hc) := by
  sorry

/-- The certificate-length bound, structural (needs neither `H` nor `hc`, exactly
    as `blockScheme_certLen` does not): an accepted certificate's blocks are
    `D.cover a b` by `V`'s own definition, so its length is bounded by
    `D.bound a b` via `D.count`. -/
theorem windowScheme_certLen (D : Decomposition) (Context : Type) (μ : Entry → M)
    (finalize : M → V) (a b : Nat) (v : V) (hc : OpeningComplete Γm μ Γ Op) (h : Comm)
    (c : List (Block × M))
    (hacc : (windowScheme Γm Γ Op D Context μ finalize a b v hc).V h c) :
    c.length ≤ D.bound a b := by
  sorry

/-! ## Why `pinsEnd` cannot be dropped

The counterexample: a `cover`-like function supplying **no**
blocks for a positive, empty window (`cover b b = []`, `b > 0`) — which can still
satisfy `consecutive` (vacuously: the empty list is consecutive and sums to
`b - b = 0`) and `count` (`0 ≤` anything) — lets a `windowScheme`-shaped verifier
accept the empty certificate against the commitment of the **empty** record,
while `windowClaim`'s own `b ≤ w.length` conjunct fails there (`b > 0 = [].
length`). Stated directly over the empty certificate and an arbitrary `cover`
hypothesis `cover b b = []`, isolating `pinsEnd` as the field that forecloses it
without needing a full `Decomposition` missing that one field. -/

/-- **The counterexample.** Given only `cover b b = []` (no `pinsEnd`), the
    empty certificate is accepted by a `windowScheme`-shaped verifier for
    `cover` at the commitment of the empty record, yet `windowClaim b b
    (finalize Γm.e)` fails there whenever `b > 0` — `pinsEnd`'s absence is
    exactly what a sound scheme cannot survive. -/
theorem windowScheme_pinsEnd_needed (Context : Type) [Nonempty Context] (μ : Entry → M)
    (finalize : M → V) (cover : Nat → Nat → List Block) (b : Nat) (hb : 0 < b)
    (hempty : cover b b = []) (ξ : Context) :
    (fun (h : Comm) (c : List (Block × M)) =>
        c.map Prod.fst = cover b b ∧ (∀ p ∈ c, Op.openBlock h p.1 p.2) ∧
          finalize (c.foldl (fun acc p => Γm.op acc p.2) Γm.e) = finalize Γm.e)
      (Γ.C ([] : Record Entry)) ([] : List (Block × M)) ∧
      ¬ windowClaim Γm Context μ finalize b b (finalize Γm.e) [] ξ := by
  sorry

/-! ## Aligned blocks, and the canonical binary cover

`Instance.QueryProof.blocks` lays its blocks low-bit-first (`blockLens`,
`Instance/QueryProof.lean:124-131`): every block has power-of-two length, but a
larger one need not be an aligned dyadic interval (`blocks 6 = [(0,2),(2,4)]`
contains `[2,6)`, not a subtree). `Aligned` below is the shape a binary Merkle
subtree actually covers; `binaryCover` is built to satisfy it by construction
(high-bit/maximal-fit first, not `blocks`' low-bit-first), not merely to share
`blocks`' block-length popcount count. -/

/-- A block is `Aligned` when it is either the zero-length end pin or a genuine
    dyadic interval `[k·2ʲ, (k+1)·2ʲ)` — the shape a binary tree's `j`-th-level
    node covers. -/
def Aligned (blk : Block) : Prop := blk.2 = 0 ∨ ∃ j k, blk = (k * 2 ^ j, 2 ^ j)

/-- `trailingZeros`'s structural-recursion engine: `fuel` steps of "halve `a`
    while it is even and nonzero," fuelled generously (`trailingZeros` below
    supplies `fuel := a`, at least as many halvings as `a` can ever need).
    Structural on `fuel` alone — no `termination_by`/`decreasing_by` — so it
    (and therefore `trailingZeros`, `chooseExp`, `greedyAux`'s block lengths,
    and `binaryCover.cover` built from them) reduces by the kernel's own
    iota rule: the `decide`-closed `example`s below need exactly this, since a
    well-founded-recursive `trailingZeros` (this module's first draft) leaves
    `decide`/`rfl` stuck mid-reduction, a known gap between Lean's
    well-founded-recursion compilation and definitional unfolding. -/
def trailingZerosAux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, a => if a % 2 = 1 ∨ a = 0 then 0 else trailingZerosAux fuel (a / 2) + 1

/-- The 2-adic valuation of `a` (the largest `j` with `2 ^ j ∣ a`), total by
    returning `0` at `a = 0` — a value `chooseExp` never actually asks for,
    since alignment at the origin is unconstrained and handled by `chooseExp`'s
    own `a = 0` branch instead. -/
def trailingZeros (a : Nat) : Nat := trailingZerosAux a a

/-- The length-exponent of the maximal *aligned* block starting at `a` that
    still fits inside `[a, b)`: bounded above by how many low-order zero bits
    `a` carries (`trailingZeros a`, unconstrained when `a = 0`, handled by the
    `if`) and by how much of `[a, b)` remains (`Nat.log2 (b - a)`, the largest
    `j` with `2 ^ j ≤ b - a` — `Nat.log2_self_le`, core Lean's `Init.Data.
    Nat.Lemmas`). -/
def chooseExp (a b : Nat) : Nat :=
  if a = 0 then Nat.log2 (b - a) else min (trailingZeros a) (Nat.log2 (b - a))

/-- Peel `fuel` aligned blocks off `[a, b)`, largest-first at each offset.
    Structural on `fuel` alone (the equation compiler decreases on it
    automatically, matching the leading `Nat` argument's constructor — no
    `termination_by` needed), and reaches `b` exactly whenever `fuel ≥ b - a`:
    `chooseExp` never returns an exponent making `2 ^ chooseExp a b > b - a`
    (it is capped by `Nat.log2 (b - a)`), so every step advances the offset by
    at least `1` without overshooting `b`. `greedyCover` below supplies
    `fuel := b - a`, sufficient by this same fact. -/
def greedyAux : Nat → Nat → Nat → List Block
  | 0, _, _ => []
  | fuel + 1, a, b =>
      if a < b then (a, 2 ^ chooseExp a b) :: greedyAux fuel (a + 2 ^ chooseExp a b) b
      else []

/-- The greedy canonical dyadic decomposition of `[a, b)`: repeatedly peel off
    the largest aligned block fitting at the current offset, fuelled by
    `b - a` itself. -/
def greedyCover (a b : Nat) : List Block := greedyAux (b - a) a b

/-- **The canonical aligned decomposition of `[a, b)`.** `greedyCover` handles
    every `a < b`; the `else` branch (`a ≥ b`, the empty window `a = b`
    included) supplies the single zero-length pin `(b, 0)` directly — `pinsEnd`
    needs no *separate* pin for `a < b`, since `greedyCover`'s own last block
    ends at `b` by construction (each step's length is capped so as never to
    overshoot `b`, and the recursion only stops once the offset reaches `b`).

    `bound a b := 2 * Nat.log2 (b - a) + 2`: the greedy pass runs in two
    phases — while `a`'s own alignment (`trailingZeros a`) is the binding
    constraint, each step's block leaves `a` *more* aligned than before (if
    `trailingZeros a = j` bounds the step, `a`'s next value is `2^j · (odd +
    1)`, whose own valuation exceeds `j`), so this phase costs at most
    `Nat.log2 (b - a)` steps before alignment stops binding; once `Nat.log2
    (b - a)` (the remaining room) is the binding constraint instead, each step
    at least halves what remains, costing at most one more `Nat.log2 (b - a)`
    steps — `Nat.log2 b + 1`'s own popcount argument (`blockLens_length_le`),
    replayed on the remaining span. `+ 2` covers the degenerate `a ≥ b` pin.
    **This bound is a reasoned estimate, not a proven fact** — `count` below is
    `sorry`, and this two-phase argument is exactly what a later proof must
    discharge or refute. An exhaustive check of `greedyCover a b`'s length
    against `2 * Nat.log2 (b - a) + 2`, `binaryCover`'s `consecutive`/`pinsEnd`
    obligations, and `Aligned` itself, over every `0 ≤ a ≤ b < 2000`, found no
    violation — evidence for the bound, not a proof of it. -/
def binaryCover : Decomposition where
  cover := fun a b => if a < b then greedyCover a b else [(b, 0)]
  bound := fun a b => 2 * Nat.log2 (b - a) + 2
  consecutive := by sorry
  pinsEnd := by sorry
  count := by sorry

/-- Every block `binaryCover.cover a b` produces is `Aligned` — the property
    `Instance.QueryProof.blocks` lacks (its low-bit-first layout gives
    power-of-two lengths at unaligned offsets), and the whole reason this
    module builds its own instance rather than reusing `blocks`. -/
theorem binaryCover_aligned (a b : Nat) : ∀ blk ∈ binaryCover.cover a b, Aligned blk := by
  sorry

/-- `binaryCover` recovers the prefix bound at `a = 0` **exactly**, the same
    `Nat.log2 b + 1` `blockScheme_certLen` publishes, not a weaker one: no pin
    is needed there (`greedyCover 0 b`'s own last block already ends at `b`
    whenever `b > 0`, and `binaryCover.cover 0 0 = [(0,0)]` trivially
    satisfies the bound at `Nat.log2 0 + 1 = 1`), and `chooseExp 0 b`'s
    unconstrained-alignment branch (`if a = 0 then Nat.log2 (b - a) else …`)
    makes the greedy pass identical in *count* to `Instance.QueryProof.
    blockLens`'s own popcount decomposition of `b`: both peel off exactly one
    block per set bit of `b`, high-bit-first here against `blockLens`'
    low-bit-first, so `(greedyCover 0 b).length = (blockLens b).length` — the
    bit order differs, the popcount does not — and `blockLens_length_le`
    already publishes the bound this equality inherits. This is a later
    change's own load-bearing fact (the module doc's "why it matters"): a
    later change retires `Instance.QueryProof.blocks` in favour of this
    construction, and any bound looser than `Nat.log2 b + 1` would lose the
    published prefix bound rather than merely restate it. -/
theorem binaryCover_prefix_bound (b : Nat) : (binaryCover.cover 0 b).length ≤ Nat.log2 b + 1 := by
  sorry

/-! ## Concrete covers, for the reviewer

`binaryCover.cover`'s `else`-branch pin never fires for these three (each `a <
b`, and `greedyCover`'s own last block already reaches `b`) — the aligned,
segment-tree-shaped decomposition alone, high-bit/maximal-fit first.

Stated as `example`s closed by `decide`, not `#eval`: `binaryCover` (the
structure value) carries three `sorry`-bodied proof fields, and Lean's `#eval`
refuses to run *any* expression mentioning a declaration that depends on the
`sorry` axiom, even one reached only through an unrelated field projection —
`Decomposition.cover binaryCover` is exactly such a projection. `decide`
sidesteps this: kernel reduction of a structure projection is iota-reduction,
which inspects only the projected field (`cover`, no `sorry` in its own
definition), never forcing the other two. So these are genuine, checked
computations of `binaryCover.cover`'s actual output — not hand-predicted
literals a human must merely trust — and a wrong literal here would make the
`decide` fail to close, exactly the failure mode red-first review wants
machine-caught rather than eyeballed. -/

example : binaryCover.cover 2 6 = [(2, 2), (4, 2)] := by decide
example : binaryCover.cover 0 6 = [(0, 4), (4, 2)] := by decide
example : binaryCover.cover 5 13 = [(5, 1), (6, 2), (8, 4), (12, 1)] := by decide

end Instance.Window
