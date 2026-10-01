import Log.QueryProof

/-!
# Log.Window — blocks, covers, and the opening interface

A bounded scheme answers a window `[a, b)` of the log from summaries of the
blocks that tile it. A window cannot be recovered from two prefix answers
unless the fold monoid has inverses, which common monoids (a refutation list,
`max`, boolean `or`) do not; so the blocks tile the window itself. This
module is that scheme's block arithmetic and its position-free opening
interface; the scheme is `Log.PositionalWindow.positionalWindowScheme`,
whose position-free case is the flat monoid (`Log.Positional.flat`).

* **Blocks and their layout.** A block is an offset and a length (`Block`);
  `Consecutive` says a block list tiles from a start, and a `Decomposition`
  supplies, for every window, a cover that tiles it, reaches its end
  (`pinsEnd`), and opens at most a bounded number of blocks (`count`).
  `consecutive` is stated over all `a b`, not only `a ≤ b`: the scoped form
  would admit an inverted-window cover with stray positive-length blocks.
* **The binary cover.** `binaryCover` lays out aligned power-of-two blocks,
  the shape a binary Merkle subtree covers (`Aligned`, `binaryCover_aligned`),
  high bit first. Its count is at most `2 * Nat.log2 (b - a) + 2`, and for a
  prefix at most `Nat.log2 b + 1` (`binaryCover_prefix_bound`), exactly one
  block per set bit of `b` (`binaryCover_prefix_popcount`), each a distinct
  power of two (`binaryCover_prefix_lengths_pow2`).
* **The opening interface.** An opener relates a commitment, a block and a
  summary (`BlockOpener`); `OpeningSound` says an accepted opening is the
  true fold of a block present in the record, and `OpeningCompleteOn` that
  every present block satisfying `P` opens. Completeness is scoped to `P`
  because a hashed tree opens only aligned blocks. No concrete opener is
  built here: a Merkle tree's openings stand on `OpeningSound` alone, which
  the artifact assumes and does not construct. The positional opener's
  witness is `Log.PositionalWindow.honestOpener`, and this interface's is
  its flat reading, `Log.Window.flatHonest`.
* **Why `pinsEnd` cannot be dropped.** An empty window can sit at any
  `a = b > 0`, where a cover supplying no blocks lets a verifier of the
  window shape accept the empty certificate at any commitment, including one
  for a record shorter than `b` (`windowScheme_pinsEnd_needed`).

The certificate-length bounds of the scheme at the flat monoid keep their
names here (`windowScheme_certLen`, `prefixScheme_certLen`,
`refutationAbsence_certLen`) and are stated in `Log.PositionalWindow`,
where the scheme is.
-/

namespace Log.Window

open Factoring
open Log.QueryProof

variable {Entry Context : Type}

variable {M : Type} (Γm : FoldMonoid M) {V : Type}

/-! ## The block infrastructure

`Block` and `blockFold` are the vocabulary `Decomposition.cover` below returns
and the abstract opening relation further down (`BlockOpener`, `OpeningSound`,
`OpeningCompleteOn`) is stated over. They live here because this module, and
the positional window modules built on it, are their only users. -/

/-- A block: an offset and a length, identifying the sub-range `[off, off + len)`. -/
abbrev Block := Nat × Nat

/-- The true fold of a single block within a given record — what an honest opening
    must equal, and what an opening-complete `BlockOpener` supplies directly
    (`OpeningCompleteOn`). -/
def blockFold (μ : Entry → M) (w : Record Entry) (blk : Block) : M :=
  foldAll Γm μ ((w.drop blk.1).take blk.2)

/-! ## `Decomposition` — the block-supply interface the window scheme is generic over

The window scheme (`Log.PositionalWindow.positionalWindowScheme`) is stated
over an arbitrary block supplier meeting three obligations, coverage, reach
and a count bound, named as `Decomposition`'s own fields, so the scheme need
not be re-proved per layout. `binaryCover` (below) is the one instance this
module supplies. -/

/-- `l` is laid out consecutively from `start`: each block's offset is the sum of
    every earlier block's length, in order. The structural recursion on `l`
    terminates automatically (Lean's equation compiler decreases on the list
    constructor); no `termination_by` is needed. -/
def Consecutive : List Block → Nat → Prop
  | [], _ => True
  | (off, len) :: rest, start => off = start ∧ Consecutive rest (start + len)

/-- A supplier of window decompositions. Every field is the precise obligation a
    specific theorem below needs — see each field's own doc comment for which
    one.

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
    makes an `a ≤ b`-scoped version of `Log.PositionalWindow.positionalWindowScheme_snapshotSound` false —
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
    zero-length block at an arbitrary out-of-range offset, and the window scheme's
    `complete` field would then be unprovable for it: `hc : OpeningCompleteOn`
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
      when `a > b`) — the fact the window scheme's `complete` field needs to
      exhibit a certificate whose recombination equals `rangeFold w a b`,
      and the fact `Log.PositionalWindow.positionalWindowScheme_snapshotSound` needs to rule out a
      `cover` that supplies stray positive-length blocks for an inverted
      window `a > b`. Restricted to positive-length blocks so a decomposition
      may still supply a zero-length pin (for `pinsEnd`) without it disturbing
      the sum. -/
  consecutive : ∀ a b,
    Consecutive ((cover a b).filter (fun blk => 0 < blk.2)) a ∧
      (((cover a b).filter (fun blk => 0 < blk.2)).map Prod.snd).sum = b - a
  /-- **Reach**, two halves (see the structure's own doc comment for why the
      first is here at all). Every block of `cover a b` ends at or before
      `b` — the fact the window scheme's `complete` field needs so that `hc :
      OpeningCompleteOn`'s presence precondition is met for *every* block the
      certificate must open, not only the positive-length ones `consecutive`
      bounds. Some block ends exactly at `b` — the fact
      `Log.PositionalWindow.positionalWindowScheme_snapshotSound` needs to recover `rangeClaim`'s own
      `b ≤ w.length` conjunct from `OpeningSound`'s presence half applied to
      *that one block* directly — a one-block route, not a summed one.
      `windowScheme_pinsEnd_needed` below mechanizes
      this second half's necessity as a counterexample; the first half's own
      necessity is argued in this structure's own doc comment above rather
      than by a second mechanized counterexample. -/
  pinsEnd : ∀ a b, (∀ blk ∈ cover a b, blk.1 + blk.2 ≤ b) ∧ ∃ blk ∈ cover a b, blk.1 + blk.2 = b
  /-- **Count.** `windowScheme_certLen`'s own conclusion, restated as the
      decomposition's promise: an accepted certificate's blocks are exactly
      `cover a b` (by construction of the window scheme's verifier), so its length
      is `(cover a b).length`, bounded here by `bound a b`. -/
  count : ∀ a b, (cover a b).length ≤ bound a b

variable {Comm : Type} (Γ : Factoring.Commitment (prefixGrowth Entry) Comm)

/-! ## The abstract opening relation

`BlockOpener` carries the abstract opening relation alone — a small structure —
and nothing else: soundness (`H`,
`OpeningSound`) and opening-completeness (`OpeningCompleteOn`) are both external
hypotheses on the theorems that consume them, never fields — the reverse of
`Factoring.Commitment`, which takes `Commitment.sound` as a field, unconditionally
required, while the collision extraction discharges it at the effective stratum
(cited, conditional). The window scheme is built against this relation, and
its positional opener's witness that soundness and completeness are jointly
satisfiable is `Log.PositionalWindow.honestOpener`. They live here because this module, and the positional
window modules built on it, are their only users.

**Why completeness is scoped to a predicate.** No hashed
tree satisfies an unconditional grant: a Merkle tree opens only *aligned*
blocks (`Aligned` below), and a real path opener genuinely cannot supply an
opening for an arbitrary present block that happens not to be a subtree.
`OpeningCompleteOn μ P` narrows the quantifier to blocks satisfying a supplied
predicate `P`, so the window scheme's completeness hypothesis asks only for
what the decomposition's blocks actually are (`binaryCover_aligned`
supplying `P := Aligned` at the binary cover). Unconditional completeness over
present blocks is the case `P := fun _ => True`, where the `P blk` conjunct is
vacuous. -/

/-- The abstract block-opening relation, bundled alone. -/
structure BlockOpener (Comm : Type) (M : Type) where
  /-- `openBlock h blk m` reads "the certificate's claim that block `blk` folds to `m`
      opens against commitment `h`." -/
  openBlock : Comm → Block → M → Prop

variable (Op : BlockOpener Comm M)

/-- **H** — block-opening soundness, the collision-freeness grant made local: every
    accepted opening (a) equals the true fold of that block within the record that
    produced the commitment, and (b) is only ever accepted for a block genuinely
    *present* in that record (`blk.1 + blk.2 ≤ w.length`) — the abstract analogue of
    "an authentication path cannot be produced for a leaf the tree does not yet
    have," and exactly what recovers `rangeClaim`'s own `b ≤ w.length` conjunct
    from acceptance alone (`Log.PositionalWindow.positionalWindowScheme_snapshotSound` below). A hypothesis,
    never a field, never an axiom. -/
def OpeningSound (μ : Entry → M) : Prop :=
  ∀ w blk m, Op.openBlock (Γ.C w) blk m → blk.1 + blk.2 ≤ w.length ∧ m = blockFold Γm μ w blk

/-- Opening completeness, restricted to blocks satisfying `P`: the true fold of
    every *present* block satisfying `P` (`blk.1 + blk.2 ≤ w.length` — an
    out-of-range block is not something an honest prover ever holds a genuine
    opening for, so completeness is scoped to it, exactly the blocks `H`'s
    presence conjunct concerns) opens against the record's own commitment.
    Scoping to presence is load-bearing, not cosmetic: an unscoped `∀ w blk`
    here would demand acceptance for a block `H` simultaneously forbids
    (`blk.1 + blk.2 > w.length`), making `OpeningSound ∧ OpeningCompleteOn`
    jointly unsatisfiable by *any* `openBlock`. Scoping to `P` besides presence
    is what lets a genuine Merkle-shaped opener, which opens only aligned
    blocks, satisfy this hypothesis at all (`P := Aligned`, the module doc's
    own "why" above); `P := fun _ => True` gives unconditional completeness
    over present blocks. -/
def OpeningCompleteOn (μ : Entry → M) (P : Block → Prop) : Prop :=
  ∀ w blk, P blk → blk.1 + blk.2 ≤ w.length → Op.openBlock (Γ.C w) blk (blockFold Γm μ w blk)

/-! ## Aligned blocks, and the canonical binary cover

`Aligned` below is the shape a binary Merkle subtree actually covers — a
dyadic interval `[k·2ʲ, (k+1)·2ʲ)`, one per internal node. `binaryCover` is
built to satisfy it by construction: high-bit/maximal-fit first at each
offset, greedily peeling the largest aligned block that still fits. -/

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
    well-founded-recursive definition leaves `decide`/`rfl` stuck mid-reduction,
    a known gap between Lean's well-founded-recursion compilation and
    definitional unfolding. -/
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
    `b - a` itself. Supplies `binaryCover.cover`'s `a < b` branch; the
    degenerate `a ≥ b` pin is `binaryCover.cover`'s own `else`. -/
def greedyCover (a b : Nat) : List Block := greedyAux (b - a) a b

/-! ## `trailingZeros`, `chooseExp` and `greedyAux`: the arithmetic behind the count bound

The theorems below prove the number-theoretic facts `binaryCover.count` needs
to discharge `2 * Nat.log2 (b - a) + 2`. The shape of the argument (stated in
full at `greedyAux_length_bound` below): `chooseExp` always picks the smaller
of two
exponents, `trailingZeros a` (how aligned the current offset already is) and
`Nat.log2 (b - a)` (how much room remains) — call the first the "alignment"
case and the second the "remaining" case. A remaining-case step provably
*halves* the remaining span, and — the fact that makes the whole argument
close — a remaining-case step is provably always followed by another
remaining-case step (the offset it produces is at least as aligned as the
span it leaves, so alignment can never again bind after remaining does). So
the walk has at most one transition, alignment-then-remaining, each phase
individually bounded by `Nat.log2 (b - a)`: an alignment-case step strictly
increases `trailingZeros`, whose value is capped by the (non-increasing)
remaining-room bound, while every step of the remaining phase costs one full
halving. The `2 *` in `2 * Nat.log2 (b - a) + 2` is exactly these two phases;
the `+ 2` is slack over the `+ 1` this argument actually delivers, and over
`binaryCover`'s degenerate `a ≥ b` pin. -/

/-- `trailingZerosAux`'s own `fuel` parameter is bookkeeping, not content: any
    two fuel supplies sufficient for `a` (i.e. `≥ a`) agree. Needed so
    `trailingZeros`'s single self-fuelled call (`trailingZerosAux a a`) can be
    related to a *recursive* call at a smaller value with its own, unrelated
    fuel (`trailingZeros_unfold` below), without re-deriving termination. -/
theorem trailingZerosAux_fuel_invariant :
    ∀ a fuel fuel', a ≤ fuel → a ≤ fuel' → trailingZerosAux fuel a = trailingZerosAux fuel' a := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro fuel fuel' hf hf'
    match fuel, fuel', hf, hf' with
    | 0, 0, _, _ => rfl
    | 0, f' + 1, hf, hf' =>
        have ha : a = 0 := by omega
        subst ha
        simp [trailingZerosAux]
    | f + 1, 0, hf, hf' =>
        have ha : a = 0 := by omega
        subst ha
        simp [trailingZerosAux]
    | f + 1, f' + 1, hf, hf' =>
      by_cases hcase : a % 2 = 1 ∨ a = 0
      · show trailingZerosAux (f + 1) a = trailingZerosAux (f' + 1) a
        simp [trailingZerosAux, hcase]
      · show trailingZerosAux (f + 1) a = trailingZerosAux (f' + 1) a
        simp only [trailingZerosAux, hcase, if_false]
        have h0 : a > 0 := by
          rcases Nat.eq_zero_or_pos a with h0 | h0
          · exact absurd h0 (fun h => hcase (Or.inr h))
          · exact h0
        have hlt : a / 2 < a := Nat.div_lt_self h0 (by decide)
        have h2 : a / 2 ≤ f := by omega
        have h2' : a / 2 ≤ f' := by omega
        have := ih (a / 2) hlt f f' h2 h2'
        omega

/-- `trailingZeros` unfolds one step, purely in terms of itself (not
    `trailingZerosAux`'s fuel), for `a ≠ 0` — the recursive characterization
    every downstream fact about `trailingZeros` (its odd-cofactor
    decomposition, its divisibility characterization) is built from. -/
theorem trailingZeros_unfold (a : Nat) (ha : a ≠ 0) :
    trailingZeros a = if a % 2 = 1 then 0 else trailingZeros (a / 2) + 1 := by
  obtain ⟨f, hf⟩ : ∃ f, a = f + 1 := ⟨a - 1, by omega⟩
  have hstep : trailingZerosAux a a = trailingZerosAux (f + 1) a := by
    have h := congrArg (fun x => trailingZerosAux x a) hf
    simpa using h
  show trailingZerosAux a a = _
  rw [hstep]
  by_cases hodd : a % 2 = 1
  · simp [trailingZerosAux, hodd]
  · have hnot : ¬ (a % 2 = 1 ∨ a = 0) := by omega
    rw [if_neg hodd]
    show trailingZerosAux (f + 1) a = trailingZeros (a / 2) + 1
    simp only [trailingZerosAux, hnot, if_false]
    congr 1
    have hle : a / 2 ≤ f := by omega
    exact trailingZerosAux_fuel_invariant (a / 2) f (a / 2) hle (Nat.le_refl (a / 2))

/-- The 2-adic decomposition `trailingZeros` names: `a = 2 ^ (trailingZeros a)
    · m` for an odd cofactor `m`. Needed to show an alignment-bound greedy
    step strictly increases alignment (`trailingZeros_advance_gt` below): the
    odd cofactor is exactly what turns even under `+ 2 ^ (trailingZeros a)`. -/
theorem trailingZeros_spec (a : Nat) (ha : a ≠ 0) :
    ∃ m, a = 2 ^ (trailingZeros a) * m ∧ m % 2 = 1 := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases hodd : a % 2 = 1
    · refine ⟨a, ?_, hodd⟩
      rw [trailingZeros_unfold a ha, if_pos hodd]
      simp
    · have heven : a % 2 = 0 := by omega
      obtain ⟨b, hb⟩ : ∃ b, a / 2 = b := ⟨a / 2, rfl⟩
      have ha2 : a = 2 * b := by omega
      have hb'pos : b ≠ 0 := by omega
      have hlt : b < a := by omega
      obtain ⟨m', hm'eq, hm'odd⟩ := ih b hlt hb'pos
      have hstep : trailingZeros a = trailingZeros b + 1 := by
        rw [trailingZeros_unfold a ha, if_neg hodd, hb]
      refine ⟨m', ?_, hm'odd⟩
      have step1 : 2 * b = 2 * (2 ^ trailingZeros b * m') := congrArg (fun x => 2 * x) hm'eq
      have step2 : 2 * (2 ^ trailingZeros b * m') = 2 ^ (trailingZeros b + 1) * m' := by
        rw [Nat.pow_succ]
        simp [Nat.mul_comm, Nat.mul_left_comm]
      rw [hstep, ha2]
      exact step1.trans step2

/-- `trailingZeros`'s maximality: `k ≤ trailingZeros x` (for `x ≠ 0`) iff
    `2 ^ k` genuinely divides `x` — the bridge between the divisibility facts
    a greedy step's algebra produces and `trailingZeros`'s own recursive
    value, used throughout the count bound to move between the two. -/
theorem trailingZeros_dvd_iff (k : Nat) :
    ∀ x, x ≠ 0 → (2 ^ k ∣ x ↔ k ≤ trailingZeros x) := by
  induction k with
  | zero => intro x hx; simp
  | succ k ih =>
    intro x hx
    rw [trailingZeros_unfold x hx]
    by_cases hodd : x % 2 = 1
    · rw [if_pos hodd]
      constructor
      · intro hdvd
        exfalso
        have hpow : (2 : Nat) ∣ 2 ^ (k + 1) := ⟨2 ^ k, by rw [Nat.pow_succ, Nat.mul_comm]⟩
        have h2 : (2 : Nat) ∣ x := Nat.dvd_trans hpow hdvd
        obtain ⟨c, hc⟩ := h2
        omega
      · omega
    · rw [if_neg hodd]
      have heven : x % 2 = 0 := by omega
      obtain ⟨y, hy⟩ : ∃ y, x = 2 * y := ⟨x / 2, by omega⟩
      have hypos : y ≠ 0 := by omega
      have hiff : 2 ^ (k + 1) ∣ x ↔ 2 ^ k ∣ y := by
        rw [hy, Nat.pow_succ, Nat.mul_comm (2 ^ k) 2]
        exact Nat.mul_dvd_mul_iff_left (by decide)
      rw [hiff]
      have hxy : x / 2 = y := by omega
      rw [hxy, ih y hypos]
      omega

/-- A greedy step never *loses* alignment: if the offset `a` is already
    `2 ^ j`-aligned (or is `0`, unconstrained), so is `a + 2 ^ j`. This is
    exactly what makes a remaining-bound step (`j = Nat.log2 (b - a)`)
    self-perpetuating — the fact that collapses the greedy walk to at most one
    alignment-to-remaining transition. -/
theorem trailingZeros_advance_ge (a j : Nat) (h : a = 0 ∨ 2 ^ j ∣ a) :
    j ≤ trailingZeros (a + 2 ^ j) := by
  have hdvd : 2 ^ j ∣ a := by
    rcases h with h0 | h
    · rw [h0]; exact Nat.dvd_zero _
    · exact h
  have hdvd' : 2 ^ j ∣ (a + 2 ^ j) := Nat.dvd_add hdvd (Nat.dvd_refl _)
  have hpow : 0 < 2 ^ j := Nat.two_pow_pos j
  have hne : a + 2 ^ j ≠ 0 := by omega
  exact (trailingZeros_dvd_iff j (a + 2 ^ j) hne).mp hdvd'

/-- An alignment-bound step (`trailingZeros a = j` exactly, `a ≠ 0`) strictly
    increases alignment: `a`'s odd cofactor (`trailingZeros_spec`) turns even
    under `+ 2 ^ j`, so `a + 2 ^ j` is `2 ^ (j+1)`-aligned. This is what bounds
    an alignment-only run by `Nat.log2 (b - a)` steps: the exponents used are
    strictly increasing and capped by the (non-increasing) remaining-room
    bound. -/
theorem trailingZeros_advance_gt (a j : Nat) (ha : a ≠ 0) (hj : trailingZeros a = j) :
    j + 1 ≤ trailingZeros (a + 2 ^ j) := by
  obtain ⟨m, hm, hmodd⟩ := trailingZeros_spec a ha
  rw [hj] at hm
  obtain ⟨t, ht⟩ : ∃ t, m + 1 = 2 * t := ⟨(m + 1) / 2, by omega⟩
  have heq : a + 2 ^ j = 2 ^ (j + 1) * t := by
    have hleft : 2 ^ j * m + 2 ^ j = 2 ^ j * (m + 1) := by rw [Nat.mul_add, Nat.mul_one]
    have hright : 2 ^ j * (m + 1) = 2 ^ j * 2 * t := by rw [ht, Nat.mul_assoc]
    rw [hm, Nat.pow_succ, hleft, hright]
  have hdvd : 2 ^ (j + 1) ∣ (a + 2 ^ j) := ⟨t, heq⟩
  have hpow : 0 < 2 ^ j := Nat.two_pow_pos j
  have hne : a + 2 ^ j ≠ 0 := by omega
  exact (trailingZeros_dvd_iff (j + 1) (a + 2 ^ j) hne).mp hdvd

/-- `Nat.log2` is monotone — core Lean states its two bounding inequalities
    (`log2_self_le`, `lt_log2_self`) but not monotonicity directly; needed
    throughout the count bound to compare the remaining room before and after
    a greedy step (`b - a'` against `b - a`, for `a' ≥ a`). Mathlib already has
    this lemma, but this module imports only `Log.QueryProof`, which
    imports `Core` alone — Mathlib-free — so it is restated here rather than
    pulled in through a Mathlib import. -/
theorem log2_mono {n n' : Nat} (h : n ≤ n') : Nat.log2 n ≤ Nat.log2 n' := by
  rcases Nat.eq_zero_or_pos n with hn0 | hn0
  · subst hn0; simp
  · have hn'0 : n' ≠ 0 := by omega
    have hle : 2 ^ (Nat.log2 n) ≤ n := Nat.log2_self_le (by omega)
    have hle' : 2 ^ (Nat.log2 n) ≤ n' := by omega
    exact (Nat.le_log2 hn'0).mpr hle'

/-- `chooseExp` never exceeds the remaining-room bound — both its branches are
    literally `Nat.log2 (b - a)` or a `min` against it. Consumed throughout the
    count-bound argument (`greedyAux_length_bound`, `greedyAux_sum`,
    `greedyAux_last_reaches`, and `binaryCover.count` directly) to cap each
    greedy step's exponent by the room that step must still fit inside. -/
theorem chooseExp_le_log2 (a b : Nat) : chooseExp a b ≤ Nat.log2 (b - a) := by
  unfold chooseExp
  split
  · exact Nat.le_refl _
  · exact Nat.min_le_right _ _

/-- `chooseExp`'s `a = 0` branch, restated without the `if` — the value a
    prefix (`a = 0`) greedy step always picks. Consumed at `greedyAux_length_
    bound`'s own `a = 0` case and at `binaryCover_prefix_bound`, which
    specializes the count bound to the prefix at `a = 0`. -/
theorem chooseExp_eq_log2_of_zero (b : Nat) : chooseExp 0 b = Nat.log2 b := by
  unfold chooseExp; simp

/-- `chooseExp` picks the remaining-room bound whenever the offset is already
    at least that aligned (`a ≠ 0`, alignment not binding) — the
    "remaining-bound" case the two-phase argument names. -/
theorem chooseExp_eq_log2_of_ge (a b : Nat) (ha : a ≠ 0) (h : Nat.log2 (b - a) ≤ trailingZeros a) :
    chooseExp a b = Nat.log2 (b - a) := by
  unfold chooseExp
  rw [if_neg ha]
  omega

/-- `chooseExp` picks the offset's own alignment whenever it is the binding
    constraint (`a ≠ 0`, strictly less aligned than the remaining room allows)
    — the "alignment-bound" case. -/
theorem chooseExp_eq_tz_of_lt (a b : Nat) (ha : a ≠ 0) (h : trailingZeros a < Nat.log2 (b - a)) :
    chooseExp a b = trailingZeros a := by
  unfold chooseExp
  rw [if_neg ha]
  omega

/-- A lower bound transfers through `chooseExp`'s `min`: if both the offset's
    alignment and the remaining room are at least `k`, so is `chooseExp a b`.
    Needed for the sub-case of an alignment-bound step whose *successor* step
    is already in the remaining-bound phase on both counts. -/
theorem chooseExp_ge_of_ge (a b k : Nat) (ha : a ≠ 0)
    (h1 : k ≤ trailingZeros a) (h2 : k ≤ Nat.log2 (b - a)) : k ≤ chooseExp a b := by
  unfold chooseExp
  rw [if_neg ha]
  omega

/-- `greedyAux` produces nothing once the offset has reached or passed `b`,
    for *any* remaining fuel — the fact `greedyAux_sum`/`greedyAux_last_reaches`
    need to identify the step that terminates the recursion. -/
theorem greedyAux_eq_nil_of_ge (fuel a b : Nat) (h : b ≤ a) : greedyAux fuel a b = [] := by
  cases fuel with
  | zero => rfl
  | succ f => simp [greedyAux, show ¬ a < b from by omega]

/-- A remaining-bound step (`j = Nat.log2 n`) leaves less than `2 ^ j` behind:
    `2 ^ j ≤ n < 2 ^ (j+1) = 2 · 2 ^ j`, so `n - 2 ^ j < 2 ^ j` — the halving
    half of the two-phase argument. -/
theorem remaining_step_halves (n j : Nat) (hn : 0 < n) (hj : j = Nat.log2 n) :
    n - 2 ^ j < 2 ^ j := by
  have h1 : 2 ^ j ≤ n := hj ▸ Nat.log2_self_le (by omega)
  have h2 : n < 2 ^ (j + 1) := hj ▸ Nat.lt_log2_self
  have h3 : (2 : Nat) ^ (j + 1) = 2 ^ j * 2 := Nat.pow_succ 2 j
  omega

/-- **The count bound, proved.** Strong induction on `fuel`, carrying a
    potential sharper than the final `2 * Nat.log2 (b - a) + 2`
    (`2 * Nat.log2 (b - a) + 1 - chooseExp a b`, which already accounts for
    however aligned the *current* step already is) through one greedy step.
    Every step either (a) is remaining-bound, in which case
    `remaining_step_halves` plus `trailingZeros_advance_ge`'s
    self-perpetuation fact identify the *next* step's `chooseExp` exactly and
    the potential decreases by the full halving, or (b) is alignment-bound, in
    which case `trailingZeros_advance_gt`'s strict increase either already
    lands the next step in case (a)'s territory or is absorbed by the still-
    binding room bound (`Nat.log2 (b - a)` itself dropping accordingly) —
    both closed by `omega` once the case-specific facts are in context.
    `binaryCover_prefix_bound` is the `a = 0` specialization of this same
    theorem (`chooseExp 0 b = Nat.log2 b` collapses the potential to
    `Nat.log2 b + 1` directly), not a separate argument. -/
theorem greedyAux_length_bound :
    ∀ fuel a b, a < b → b - a ≤ fuel →
      (greedyAux fuel a b).length ≤ 2 * Nat.log2 (b - a) + 1 - chooseExp a b := by
  intro fuel
  induction fuel with
  | zero => intro a b ha hf; omega
  | succ fuel ih =>
    intro a b ha hf
    have hunfold : greedyAux (fuel + 1) a b
        = (a, 2 ^ chooseExp a b) :: greedyAux fuel (a + 2 ^ chooseExp a b) b := by
      simp [greedyAux, ha]
    rw [hunfold, List.length_cons]
    have hjle : chooseExp a b ≤ Nat.log2 (b - a) := chooseExp_le_log2 a b
    by_cases hlt : a + 2 ^ chooseExp a b < b
    · -- recursive step
      have h2pow : 0 < 2 ^ chooseExp a b := Nat.two_pow_pos _
      have hn' : b - (a + 2 ^ chooseExp a b) ≤ fuel := by omega
      have IH := ih (a + 2 ^ chooseExp a b) b hlt hn'
      have hane' : a + 2 ^ chooseExp a b ≠ 0 := by omega
      by_cases ha0 : a = 0
      · -- prefix branch: j = log2 n exactly, and remaining-bound self-perpetuates
        have hjeq : chooseExp a b = Nat.log2 (b - a) := by
          rw [ha0]; exact chooseExp_eq_log2_of_zero b
        have hadv : chooseExp a b ≤ trailingZeros (a + 2 ^ chooseExp a b) :=
          trailingZeros_advance_ge a (chooseExp a b) (Or.inl ha0)
        have hmono : Nat.log2 (b - (a + 2 ^ chooseExp a b)) ≤ Nat.log2 (b - a) :=
          log2_mono (by omega)
        have hge' : Nat.log2 (b - (a + 2 ^ chooseExp a b)) ≤ trailingZeros (a + 2 ^ chooseExp a b) := by
          omega
        have hj'eq : chooseExp (a + 2 ^ chooseExp a b) b = Nat.log2 (b - (a + 2 ^ chooseExp a b)) :=
          chooseExp_eq_log2_of_ge _ b hane' hge'
        have hhalve : (b - a) - 2 ^ chooseExp a b < 2 ^ chooseExp a b :=
          remaining_step_halves (b - a) (chooseExp a b) (by omega) hjeq
        have hlog2lt : Nat.log2 (b - (a + 2 ^ chooseExp a b)) < chooseExp a b := by
          rw [Nat.log2_lt (by omega)]
          omega
        rw [hj'eq] at IH
        omega
      · by_cases hge : Nat.log2 (b - a) ≤ trailingZeros a
        · -- remaining-bound branch (a ≠ 0, alignment already sufficient)
          have hjeq : chooseExp a b = Nat.log2 (b - a) := chooseExp_eq_log2_of_ge a b ha0 hge
          have hdvd : 2 ^ (chooseExp a b) ∣ a := by
            rw [hjeq]
            exact (trailingZeros_dvd_iff (Nat.log2 (b - a)) a ha0).mpr hge
          have hadv : chooseExp a b ≤ trailingZeros (a + 2 ^ chooseExp a b) :=
            trailingZeros_advance_ge a (chooseExp a b) (Or.inr hdvd)
          have hmono : Nat.log2 (b - (a + 2 ^ chooseExp a b)) ≤ Nat.log2 (b - a) :=
            log2_mono (by omega)
          have hge' : Nat.log2 (b - (a + 2 ^ chooseExp a b)) ≤ trailingZeros (a + 2 ^ chooseExp a b) := by
            omega
          have hj'eq : chooseExp (a + 2 ^ chooseExp a b) b = Nat.log2 (b - (a + 2 ^ chooseExp a b)) :=
            chooseExp_eq_log2_of_ge _ b hane' hge'
          have hhalve : (b - a) - 2 ^ chooseExp a b < 2 ^ chooseExp a b :=
            remaining_step_halves (b - a) (chooseExp a b) (by omega) hjeq
          have hlog2lt : Nat.log2 (b - (a + 2 ^ chooseExp a b)) < chooseExp a b := by
            rw [Nat.log2_lt (by omega)]
            omega
          rw [hj'eq] at IH
          omega
        · -- alignment-bound branch: tz(a) < log2(b-a), strictly increases
          have hltz : trailingZeros a < Nat.log2 (b - a) := by omega
          have hjeq : chooseExp a b = trailingZeros a := chooseExp_eq_tz_of_lt a b ha0 hltz
          have hadv : chooseExp a b + 1 ≤ trailingZeros (a + 2 ^ chooseExp a b) :=
            trailingZeros_advance_gt a (chooseExp a b) ha0 hjeq.symm
          have hj'le : chooseExp (a + 2 ^ chooseExp a b) b ≤ Nat.log2 (b - (a + 2 ^ chooseExp a b)) :=
            chooseExp_le_log2 _ _
          have hmono : Nat.log2 (b - (a + 2 ^ chooseExp a b)) ≤ Nat.log2 (b - a) :=
            log2_mono (by omega)
          by_cases hx : chooseExp a b + 1 ≤ Nat.log2 (b - (a + 2 ^ chooseExp a b))
          · -- j' ≥ j+1 case: both trailingZeros a' and log2 n' are ≥ j+1
            have hj'geR : chooseExp a b + 1 ≤ chooseExp (a + 2 ^ chooseExp a b) b :=
              chooseExp_ge_of_ge (a + 2 ^ chooseExp a b) b (chooseExp a b + 1) hane' hadv hx
            omega
          · -- j' = log2 n' case (small remainder)
            have hlt' : trailingZeros (a + 2 ^ chooseExp a b) < Nat.log2 (b - (a + 2 ^ chooseExp a b))
                ∨ Nat.log2 (b - (a + 2 ^ chooseExp a b)) ≤ trailingZeros (a + 2 ^ chooseExp a b) := by
              omega
            have hj'eq : chooseExp (a + 2 ^ chooseExp a b) b = Nat.log2 (b - (a + 2 ^ chooseExp a b)) := by
              rcases hlt' with h | h
              · exact chooseExp_eq_tz_of_lt _ b hane' h ▸ by omega
              · exact chooseExp_eq_log2_of_ge _ b hane' h
            rw [hj'eq] at IH
            omega
    · -- terminal step: block reaches exactly b
      have heq : greedyAux fuel (a + 2 ^ chooseExp a b) b = [] :=
        greedyAux_eq_nil_of_ge fuel _ b (by omega)
      rw [heq]
      simp only [List.length_nil]
      omega

/-- Every offset `chooseExp` is ever called at is already aligned to its own
    answer (`0`, unconstrained, or genuinely `2 ^ (chooseExp a b)`-divisible)
    — the fact `greedyAux_aligned` needs to show each emitted block is a
    genuine dyadic interval, not merely a power-of-two length at an arbitrary
    offset. -/
theorem chooseExp_aligned (a b : Nat) : a = 0 ∨ 2 ^ (chooseExp a b) ∣ a := by
  by_cases ha : a = 0
  · left; exact ha
  · right
    have hle : chooseExp a b ≤ trailingZeros a := by
      unfold chooseExp; rw [if_neg ha]; exact Nat.min_le_left _ _
    exact (trailingZeros_dvd_iff (chooseExp a b) a ha).mpr hle

/-- `greedyAux`'s own output is `Consecutive` from its starting offset,
    unconditionally (no `a < b`/fuel-sufficiency hypothesis needed: an
    under-fuelled or already-empty run is vacuously consecutive too) — the
    fact `binaryCover.consecutive`'s first conjunct is built from. -/
theorem greedyAux_consecutive : ∀ fuel a b, Consecutive (greedyAux fuel a b) a := by
  intro fuel
  induction fuel with
  | zero => intro a b; simp [greedyAux, Consecutive]
  | succ fuel ih =>
    intro a b
    unfold greedyAux
    split
    · exact ⟨rfl, ih (a + 2 ^ chooseExp a b) b⟩
    · trivial

/-- Every block `greedyAux` emits has positive length (`2 ^ chooseExp a b`,
    always `≥ 1`) — needed so filtering `binaryCover.cover` down to its
    positive-length blocks (`D.consecutive`'s own scope) never discards any of
    `greedyAux`'s output. -/
theorem greedyAux_pos : ∀ fuel a b blk, blk ∈ greedyAux fuel a b → 0 < blk.2 := by
  intro fuel
  induction fuel with
  | zero => intro a b blk hmem; simp [greedyAux] at hmem
  | succ fuel ih =>
    intro a b blk hmem
    unfold greedyAux at hmem
    split at hmem
    · rw [List.mem_cons] at hmem
      rcases hmem with heq | hmem
      · subst heq; exact Nat.two_pow_pos _
      · exact ih _ _ _ hmem
    · simp at hmem

/-- Every block `greedyAux` emits is `Aligned` — `chooseExp_aligned` applied
    at the step that emitted it. -/
theorem greedyAux_aligned : ∀ fuel a b blk, blk ∈ greedyAux fuel a b → Aligned blk := by
  intro fuel
  induction fuel with
  | zero => intro a b blk hmem; simp [greedyAux] at hmem
  | succ fuel ih =>
    intro a b blk hmem
    unfold greedyAux at hmem
    split at hmem
    · rw [List.mem_cons] at hmem
      rcases hmem with heq | hmem
      · subst heq
        right
        rcases chooseExp_aligned a b with h0 | hdvd
        · exact ⟨chooseExp a b, 0, by simp [h0]⟩
        · obtain ⟨c, hc⟩ := hdvd
          refine ⟨chooseExp a b, c, ?_⟩
          exact congrArg (fun x => (x, 2 ^ chooseExp a b)) (hc.trans (Nat.mul_comm _ _))
      · exact ih _ _ _ hmem
    · simp at hmem

/-- `greedyAux`'s emitted lengths sum to exactly the span it was fuelled over
    — the coverage half of `binaryCover.consecutive`, and (via the terminal
    step reaching `b` exactly) the fact `greedyAux_last_reaches` below also
    needs. -/
theorem greedyAux_sum : ∀ fuel a b, a < b → b - a ≤ fuel →
    ((greedyAux fuel a b).map Prod.snd).sum = b - a := by
  intro fuel
  induction fuel with
  | zero => intro a b ha hf; omega
  | succ fuel ih =>
    intro a b ha hf
    have hunfold : greedyAux (fuel + 1) a b
        = (a, 2 ^ chooseExp a b) :: greedyAux fuel (a + 2 ^ chooseExp a b) b := by
      simp [greedyAux, ha]
    rw [hunfold]
    simp only [List.map_cons, List.sum_cons]
    have h2pow : 0 < 2 ^ chooseExp a b := Nat.two_pow_pos _
    have hjle : chooseExp a b ≤ Nat.log2 (b - a) := chooseExp_le_log2 a b
    by_cases hlt : a + 2 ^ chooseExp a b < b
    · have hn' : b - (a + 2 ^ chooseExp a b) ≤ fuel := by omega
      have IH := ih (a + 2 ^ chooseExp a b) b hlt hn'
      omega
    · have heq : greedyAux fuel (a + 2 ^ chooseExp a b) b = [] :=
        greedyAux_eq_nil_of_ge fuel _ b (by omega)
      rw [heq]
      have hreach : a + 2 ^ chooseExp a b = b := by
        have hcap : 2 ^ chooseExp a b ≤ 2 ^ Nat.log2 (b - a) := Nat.pow_le_pow_right (by omega) hjle
        have hle2 : 2 ^ Nat.log2 (b - a) ≤ b - a := Nat.log2_self_le (by omega)
        omega
      simp only [List.map_nil, List.sum_nil, Nat.add_zero]
      omega

/-- Every block of a `Consecutive`-laid-out list ends at or before the start
    plus the total span — needed for `binaryCover.pinsEnd`'s first conjunct
    (every block ends at or before `b`). -/
theorem consecutive_mem_le : ∀ (l : List Block) (start : Nat), Consecutive l start →
    ∀ blk ∈ l, blk.1 + blk.2 ≤ start + (l.map Prod.snd).sum := by
  intro l
  induction l with
  | nil => intro start _ blk hmem; simp at hmem
  | cons hd tl ih =>
    intro start hcons blk hmem
    obtain ⟨hoff, hrest⟩ := hcons
    simp only [List.map_cons, List.sum_cons, List.mem_cons] at hmem ⊢
    rcases hmem with heq | hmem
    · subst heq; omega
    · have := ih (start + hd.2) hrest blk hmem
      omega

/-- `greedyAux` always emits a block ending exactly at `b` — the block that
    terminates the recursion (`greedyAux_sum`'s own `hreach`), surfaced as an
    existential. Needed for `binaryCover.pinsEnd`'s second conjunct. -/
theorem greedyAux_last_reaches : ∀ fuel a b, a < b → b - a ≤ fuel →
    ∃ blk ∈ greedyAux fuel a b, blk.1 + blk.2 = b := by
  intro fuel
  induction fuel with
  | zero => intro a b ha hf; omega
  | succ fuel ih =>
    intro a b ha hf
    have hunfold : greedyAux (fuel + 1) a b
        = (a, 2 ^ chooseExp a b) :: greedyAux fuel (a + 2 ^ chooseExp a b) b := by
      simp [greedyAux, ha]
    rw [hunfold]
    have h2pow : 0 < 2 ^ chooseExp a b := Nat.two_pow_pos _
    have hjle : chooseExp a b ≤ Nat.log2 (b - a) := chooseExp_le_log2 a b
    by_cases hlt : a + 2 ^ chooseExp a b < b
    · have hn' : b - (a + 2 ^ chooseExp a b) ≤ fuel := by omega
      obtain ⟨blk, hmem, heq⟩ := ih (a + 2 ^ chooseExp a b) b hlt hn'
      exact ⟨blk, List.mem_cons_of_mem _ hmem, heq⟩
    · have hcap : 2 ^ chooseExp a b ≤ 2 ^ Nat.log2 (b - a) := Nat.pow_le_pow_right (by omega) hjle
      have hle2 : 2 ^ Nat.log2 (b - a) ≤ b - a := Nat.log2_self_le (by omega)
      exact ⟨(a, 2 ^ chooseExp a b), List.mem_cons_self, by omega⟩

/-- **The canonical aligned decomposition of `[a, b)`.** `greedyCover` handles
    every `a < b`; the `else` branch (`a ≥ b`, the empty window `a = b`
    included) supplies the single zero-length pin `(b, 0)` directly — `pinsEnd`
    needs no *separate* pin for `a < b`, since `greedyCover`'s own last block
    ends at `b` by construction (each step's length is capped so as never to
    overshoot `b`, and the recursion only stops once the offset reaches `b`).

    `bound a b := 2 * Nat.log2 (b - a) + 2`: the greedy pass runs in two
    phases, proved at `greedyAux_length_bound` above — while `a`'s own
    alignment (`trailingZeros a`) is the binding constraint, each step's
    block leaves `a` *more* aligned than before (`trailingZeros_advance_gt`),
    so this phase costs at most `Nat.log2 (b - a)` steps before alignment
    stops binding; once `Nat.log2 (b - a)` (the remaining room) is the
    binding constraint instead, each step at least halves what remains
    (`remaining_step_halves`), and — the fact that closes the argument —
    stays in that phase for good (`trailingZeros_advance_ge`), costing at
    most one more `Nat.log2 (b - a)` steps. `+ 2` is slack: one full unit
    over the `+ 1` the proved bound actually delivers, plus the degenerate
    `a ≥ b` pin below. -/
def binaryCover : Decomposition where
  cover := fun a b => if a < b then greedyCover a b else [(b, 0)]
  bound := fun a b => 2 * Nat.log2 (b - a) + 2
  consecutive := by
    intro a b
    by_cases hab : a < b
    · simp only [hab, if_true]
      have hpos : ∀ blk ∈ greedyCover a b, 0 < blk.2 := fun blk hmem =>
        greedyAux_pos (b - a) a b blk hmem
      have hfilter : (greedyCover a b).filter (fun blk => 0 < blk.2) = greedyCover a b :=
        List.filter_eq_self.mpr (fun blk hmem => decide_eq_true (hpos blk hmem))
      rw [hfilter]
      exact ⟨greedyAux_consecutive (b - a) a b, greedyAux_sum (b - a) a b hab (Nat.le_refl _)⟩
    · simp only [hab, if_false]
      have hfilter : ([(b, 0)] : List Block).filter (fun blk => 0 < blk.2) = [] := by simp
      rw [hfilter]
      refine ⟨trivial, ?_⟩
      simp only [List.map_nil, List.sum_nil]
      omega
  pinsEnd := by
    intro a b
    by_cases hab : a < b
    · simp only [hab, if_true]
      have hcons := greedyAux_consecutive (b - a) a b
      have hsum := greedyAux_sum (b - a) a b hab (Nat.le_refl _)
      constructor
      · intro blk hmem
        have := consecutive_mem_le (greedyAux (b - a) a b) a hcons blk hmem
        omega
      · exact greedyAux_last_reaches (b - a) a b hab (Nat.le_refl _)
    · simp only [hab, if_false]
      refine ⟨?_, (b, 0), List.mem_singleton_self _, by omega⟩
      intro blk hmem
      simp only [List.mem_singleton] at hmem
      subst hmem
      omega
  count := by
    intro a b
    by_cases hab : a < b
    · simp only [hab, if_true]
      have hbound := greedyAux_length_bound (b - a) a b hab (Nat.le_refl _)
      have hjle : chooseExp a b ≤ Nat.log2 (b - a) := chooseExp_le_log2 a b
      show (greedyCover a b).length ≤ 2 * Nat.log2 (b - a) + 2
      unfold greedyCover
      omega
    · simp only [hab, if_false]
      simp

/-- Every block `binaryCover.cover a b` produces is `Aligned` — a genuine
    dyadic interval, not merely a power-of-two length at an arbitrary
    offset. -/
theorem binaryCover_aligned (a b : Nat) : ∀ blk ∈ binaryCover.cover a b, Aligned blk := by
  show ∀ blk ∈ (if a < b then greedyCover a b else [(b, 0)]), Aligned blk
  by_cases hab : a < b
  · simp only [hab, if_true]
    intro blk hmem
    exact greedyAux_aligned (b - a) a b blk hmem
  · simp only [hab, if_false]
    intro blk hmem
    simp only [List.mem_singleton] at hmem
    subst hmem
    left
    rfl

/-- `binaryCover` recovers the prefix bound at `a = 0` **exactly**, the same
    `Nat.log2 b + 1` `prefixScheme_certLen` publishes, not a weaker
    one: no pin is needed there (`greedyCover 0 b`'s own last block already
    ends at `b` whenever `b > 0`, and `binaryCover.cover 0 0 = [(0,0)]`
    trivially satisfies the bound at `Nat.log2 0 + 1 = 1`). This is the `a = 0`
    specialization of `greedyAux_length_bound`'s own general potential:
    `chooseExp 0 b = Nat.log2 b` (`chooseExp_eq_log2_of_zero`) collapses
    `2 * Nat.log2 b + 1 - chooseExp 0 b` to `Nat.log2 b + 1` directly, with no
    separate popcount argument needed. -/
theorem binaryCover_prefix_bound (b : Nat) : (binaryCover.cover 0 b).length ≤ Nat.log2 b + 1 := by
  show (if (0:Nat) < b then greedyCover 0 b else [(b, 0)]).length ≤ Nat.log2 b + 1
  by_cases hb : (0:Nat) < b
  · simp only [hb, if_true]
    have hbound := greedyAux_length_bound (b - 0) 0 b hb (Nat.le_refl _)
    have hjeq : chooseExp 0 b = Nat.log2 (b - 0) := chooseExp_eq_log2_of_zero b
    show (greedyCover 0 b).length ≤ Nat.log2 b + 1
    unfold greedyCover
    rw [Nat.sub_zero] at hbound hjeq ⊢
    omega
  · simp only [hb, if_false]
    have hb0 : b = 0 := by omega
    subst hb0
    simp

/-! ## The count bound, exact: one block per set bit of `b`

The prefix cover opens one block per set bit of `b`.
`binaryCover_prefix_bound` above proves
only an upper bound, loose by design (the general `Decomposition` bound
the window scheme needs to hold for every window, not only the prefix). At
`a = 0` the greedy walk never leaves the "remaining-bound" phase
`greedyAux_length_bound`'s own proof names (`chooseExp_eq_log2_of_zero`
starts it, `trailingZeros_advance_ge` keeps it there every step after): each
step peels off the *largest* aligned block that still fits, which is exactly
the standard "binary greedy" decomposition of `b` into distinct powers of
two — one term per set bit, most-significant first. `popcount` below counts
set bits the same way this greedy walk peels off blocks (most-significant
bit first, via `Nat.log2`), which is what makes `greedyAux_length_eq_popcount`
below line up with the walk's own recursion, no translation needed between a
least-significant-bit popcount and a most-significant-bit walk. -/

/-- `fuel` steps of "strip the highest set bit and count it" — the same
    self-fuelled idiom `trailingZerosAux`/`trailingZeros` use, needed for the
    identical reason: a well-founded-recursive definition leaves
    `decide`/`rfl` stuck mid-reduction (`trailingZerosAux`'s own doc comment),
    so `popcountAux`/`popcount` stay structural on `fuel` alone. -/
def popcountAux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if n = 0 then 0 else 1 + popcountAux fuel (n - 2 ^ Nat.log2 n)

/-- The number of set bits of `n` — `0` at `n = 0`, matching `popcountAux`'s
    own base case; `binaryCover.cover 0 0` has length `1`, the zero-length
    pin, not `popcount 0`. -/
def popcount (n : Nat) : Nat := popcountAux n n

/-- `popcountAux`'s own `fuel` parameter is bookkeeping, not content — the
    same invariant `trailingZerosAux_fuel_invariant` states, needed for the
    same reason: `popcount`'s single self-fuelled call must be related to a
    *recursive* call at a smaller value carrying its own, unrelated fuel
    (`popcount_unfold` below), without re-deriving termination. -/
theorem popcountAux_fuel_invariant :
    ∀ n fuel fuel', n ≤ fuel → n ≤ fuel' → popcountAux fuel n = popcountAux fuel' n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro fuel fuel' hf hf'
    match fuel, fuel', hf, hf' with
    | 0, 0, _, _ => rfl
    | 0, f' + 1, hf, hf' =>
        have hn : n = 0 := by omega
        subst hn
        simp [popcountAux]
    | f + 1, 0, hf, hf' =>
        have hn : n = 0 := by omega
        subst hn
        simp [popcountAux]
    | f + 1, f' + 1, hf, hf' =>
      by_cases hn0 : n = 0
      · simp [popcountAux, hn0]
      · show popcountAux (f + 1) n = popcountAux (f' + 1) n
        simp only [popcountAux, hn0, if_false]
        have hlt : n - 2 ^ Nat.log2 n < n := by
          have h1 : 1 ≤ 2 ^ Nat.log2 n := Nat.one_le_two_pow
          have h2 : 2 ^ Nat.log2 n ≤ n := Nat.log2_self_le hn0
          omega
        have h2 : n - 2 ^ Nat.log2 n ≤ f := by omega
        have h2' : n - 2 ^ Nat.log2 n ≤ f' := by omega
        have := ih (n - 2 ^ Nat.log2 n) hlt f f' h2 h2'
        omega

/-- `popcount` unfolds one step, purely in terms of itself, for `n ≠ 0` — the
    recursive characterization the main theorem below is driven by, the same
    role `trailingZeros_unfold` plays for `trailingZeros`. -/
theorem popcount_unfold (n : Nat) (hn : n ≠ 0) :
    popcount n = 1 + popcount (n - 2 ^ Nat.log2 n) := by
  obtain ⟨f, hf⟩ : ∃ f, n = f + 1 := ⟨n - 1, by omega⟩
  have hstep : popcountAux n n = popcountAux (f + 1) n := by
    have h := congrArg (fun x => popcountAux x n) hf
    simpa using h
  show popcountAux n n = _
  rw [hstep]
  show (if n = 0 then 0 else 1 + popcountAux f (n - 2 ^ Nat.log2 n))
      = 1 + popcount (n - 2 ^ Nat.log2 n)
  rw [if_neg hn]
  congr 1
  have hlt : n - 2 ^ Nat.log2 n < n := by
    have h1 : 1 ≤ 2 ^ Nat.log2 n := Nat.one_le_two_pow
    have h2 : 2 ^ Nat.log2 n ≤ n := Nat.log2_self_le hn
    omega
  have hle : n - 2 ^ Nat.log2 n ≤ f := by omega
  exact popcountAux_fuel_invariant (n - 2 ^ Nat.log2 n) f (n - 2 ^ Nat.log2 n) hle (Nat.le_refl _)

/-- Every block `greedyAux` emits is bounded by the room available at the
    walk's OWN starting offset `a`, not merely its own step's: room only
    shrinks as the walk proceeds, so this bounds every block in the tail, not
    only the one that emitted it. General over every `fuel a b` — no `hRB`
    needed, unlike the two theorems below. -/
theorem greedyAux_snd_le_log2 :
    ∀ fuel a b blk, blk ∈ greedyAux fuel a b → blk.2 ≤ 2 ^ Nat.log2 (b - a) := by
  intro fuel
  induction fuel with
  | zero => intro a b blk hmem; simp [greedyAux] at hmem
  | succ fuel ih =>
    intro a b blk hmem
    unfold greedyAux at hmem
    split at hmem
    · rw [List.mem_cons] at hmem
      rcases hmem with heq | hmem
      · subst heq
        exact Nat.pow_le_pow_right (by omega) (chooseExp_le_log2 a b)
      · have hrec := ih _ _ _ hmem
        have h2pow : 0 < 2 ^ chooseExp a b := Nat.two_pow_pos _
        have hle : b - (a + 2 ^ chooseExp a b) ≤ b - a := by omega
        have hmono : Nat.log2 (b - (a + 2 ^ chooseExp a b)) ≤ Nat.log2 (b - a) :=
          log2_mono hle
        exact Nat.le_trans hrec (Nat.pow_le_pow_right (by omega) hmono)
    · simp at hmem

/-- **One block per set bit.** `greedyAux`'s exact length, once the walk is
    confined to the remaining-bound phase throughout (`hRB`, matching the
    hypothesis `greedyAux_length_bound`'s own `ha0`/`hge` cases already
    isolate): the number of blocks equals the popcount of the room to cover.
    The alignment-bound phase that theorem's third case handles is excluded
    by `hRB` — exactly the phase whose exponents merely *increase* rather
    than exactly track `Nat.log2`, which is what would break the popcount
    identity below (`harith`). -/
theorem greedyAux_length_eq_popcount :
    ∀ fuel a b, b - a ≤ fuel → (a = 0 ∨ Nat.log2 (b - a) ≤ trailingZeros a) →
      (greedyAux fuel a b).length = popcount (b - a) := by
  intro fuel
  induction fuel with
  | zero =>
    intro a b hf _
    have hba : b - a = 0 := by omega
    simp [greedyAux, hba, popcount, popcountAux]
  | succ fuel ih =>
    intro a b hf hRB
    by_cases hab : a < b
    · have hjeq : chooseExp a b = Nat.log2 (b - a) := by
        rcases hRB with ha0 | hge
        · rw [ha0]; exact chooseExp_eq_log2_of_zero b
        · by_cases ha0 : a = 0
          · rw [ha0]; exact chooseExp_eq_log2_of_zero b
          · exact chooseExp_eq_log2_of_ge a b ha0 hge
      have hunfold : greedyAux (fuel + 1) a b
          = (a, 2 ^ chooseExp a b) :: greedyAux fuel (a + 2 ^ chooseExp a b) b := by
        simp [greedyAux, hab]
      have h2pow : 0 < 2 ^ chooseExp a b := Nat.two_pow_pos _
      have hRB' : (a + 2 ^ chooseExp a b) = 0 ∨
          Nat.log2 (b - (a + 2 ^ chooseExp a b)) ≤ trailingZeros (a + 2 ^ chooseExp a b) := by
        right
        rcases hRB with ha0 | hge
        · have hadv : chooseExp a b ≤ trailingZeros (a + 2 ^ chooseExp a b) :=
            trailingZeros_advance_ge a (chooseExp a b) (Or.inl ha0)
          have hmono : Nat.log2 (b - (a + 2 ^ chooseExp a b)) ≤ Nat.log2 (b - a) :=
            log2_mono (by omega)
          omega
        · by_cases ha0 : a = 0
          · have hadv : chooseExp a b ≤ trailingZeros (a + 2 ^ chooseExp a b) :=
              trailingZeros_advance_ge a (chooseExp a b) (Or.inl ha0)
            have hmono : Nat.log2 (b - (a + 2 ^ chooseExp a b)) ≤ Nat.log2 (b - a) :=
              log2_mono (by omega)
            omega
          · have hdvd : 2 ^ (chooseExp a b) ∣ a := by
              rw [hjeq]
              exact (trailingZeros_dvd_iff (Nat.log2 (b - a)) a ha0).mpr hge
            have hadv : chooseExp a b ≤ trailingZeros (a + 2 ^ chooseExp a b) :=
              trailingZeros_advance_ge a (chooseExp a b) (Or.inr hdvd)
            have hmono : Nat.log2 (b - (a + 2 ^ chooseExp a b)) ≤ Nat.log2 (b - a) :=
              log2_mono (by omega)
            omega
      have hn' : b - (a + 2 ^ chooseExp a b) ≤ fuel := by omega
      have IH := ih (a + 2 ^ chooseExp a b) b hn' hRB'
      have hbane0 : b - a ≠ 0 := by omega
      have hpu : popcount (b - a) = 1 + popcount ((b - a) - 2 ^ Nat.log2 (b - a)) :=
        popcount_unfold (b - a) hbane0
      have harith : (b - a) - 2 ^ Nat.log2 (b - a) = b - (a + 2 ^ chooseExp a b) := by
        have hle2 : 2 ^ Nat.log2 (b - a) ≤ b - a := Nat.log2_self_le hbane0
        rw [hjeq]
        omega
      rw [hunfold, List.length_cons, IH, hpu, harith]
      omega
    · have hba : b - a = 0 := by omega
      have heq : greedyAux (fuel + 1) a b = [] := by
        show (if a < b then (a, 2 ^ chooseExp a b) :: greedyAux fuel (a + 2 ^ chooseExp a b) b
          else []) = []
        rw [if_neg hab]
      show (greedyAux (fuel + 1) a b).length = popcount (b - a)
      rw [heq, hba]
      show (0 : Nat) = popcount 0
      rfl

/-- **Distinct powers of two.** The prefix cover's block lengths strictly
    decrease along the list, once the walk is confined to the remaining-bound
    phase (`hRB`, the same condition `greedyAux_length_eq_popcount` needs):
    each step's block is strictly larger than every block after it, since
    `greedyAux_snd_le_log2` bounds the tail by the *shrunk* room and the
    walk's own exponent strictly drops once room remains
    (`remaining_step_halves`, the same fact `greedyAux_length_bound`'s own
    remaining-bound case computes). Strict pairwise decrease gives
    distinctness for free (`binaryCover_prefix_lengths_nodup` below): no two
    elements of a strictly-decreasing list can be equal. -/
theorem greedyAux_lengths_pairwise_gt :
    ∀ fuel a b, (a = 0 ∨ Nat.log2 (b - a) ≤ trailingZeros a) →
      ((greedyAux fuel a b).map Prod.snd).Pairwise (· > ·) := by
  intro fuel
  induction fuel with
  | zero => intro a b _; simp [greedyAux]
  | succ fuel ih =>
    intro a b hRB
    by_cases hab : a < b
    · have hjeq : chooseExp a b = Nat.log2 (b - a) := by
        rcases hRB with ha0 | hge
        · rw [ha0]; exact chooseExp_eq_log2_of_zero b
        · by_cases ha0 : a = 0
          · rw [ha0]; exact chooseExp_eq_log2_of_zero b
          · exact chooseExp_eq_log2_of_ge a b ha0 hge
      have hunfold : greedyAux (fuel + 1) a b
          = (a, 2 ^ chooseExp a b) :: greedyAux fuel (a + 2 ^ chooseExp a b) b := by
        simp [greedyAux, hab]
      have h2pow : 0 < 2 ^ chooseExp a b := Nat.two_pow_pos _
      have hRB' : (a + 2 ^ chooseExp a b) = 0 ∨
          Nat.log2 (b - (a + 2 ^ chooseExp a b)) ≤ trailingZeros (a + 2 ^ chooseExp a b) := by
        right
        rcases hRB with ha0 | hge
        · have hadv : chooseExp a b ≤ trailingZeros (a + 2 ^ chooseExp a b) :=
            trailingZeros_advance_ge a (chooseExp a b) (Or.inl ha0)
          have hmono : Nat.log2 (b - (a + 2 ^ chooseExp a b)) ≤ Nat.log2 (b - a) :=
            log2_mono (by omega)
          omega
        · by_cases ha0 : a = 0
          · have hadv : chooseExp a b ≤ trailingZeros (a + 2 ^ chooseExp a b) :=
              trailingZeros_advance_ge a (chooseExp a b) (Or.inl ha0)
            have hmono : Nat.log2 (b - (a + 2 ^ chooseExp a b)) ≤ Nat.log2 (b - a) :=
              log2_mono (by omega)
            omega
          · have hdvd : 2 ^ (chooseExp a b) ∣ a := by
              rw [hjeq]
              exact (trailingZeros_dvd_iff (Nat.log2 (b - a)) a ha0).mpr hge
            have hadv : chooseExp a b ≤ trailingZeros (a + 2 ^ chooseExp a b) :=
              trailingZeros_advance_ge a (chooseExp a b) (Or.inr hdvd)
            have hmono : Nat.log2 (b - (a + 2 ^ chooseExp a b)) ≤ Nat.log2 (b - a) :=
              log2_mono (by omega)
            omega
      have hIH := ih (a + 2 ^ chooseExp a b) b hRB'
      rw [hunfold]
      simp only [List.map_cons]
      refine List.Pairwise.cons ?_ hIH
      intro y hy
      rw [List.mem_map] at hy
      obtain ⟨blk, hblk, hyeq⟩ := hy
      subst hyeq
      by_cases hlt : a + 2 ^ chooseExp a b < b
      · have hble := greedyAux_snd_le_log2 fuel (a + 2 ^ chooseExp a b) b blk hblk
        have hhalve : (b - a) - 2 ^ chooseExp a b < 2 ^ chooseExp a b :=
          remaining_step_halves (b - a) (chooseExp a b) (by omega) hjeq
        have hstrict : Nat.log2 (b - (a + 2 ^ chooseExp a b)) < chooseExp a b := by
          rw [Nat.log2_lt (by omega)]
          omega
        exact Nat.lt_of_le_of_lt hble (Nat.pow_lt_pow_right (by omega) hstrict)
      · exfalso
        have heqnil : greedyAux fuel (a + 2 ^ chooseExp a b) b = [] :=
          greedyAux_eq_nil_of_ge fuel _ b (by omega)
        rw [heqnil] at hblk
        exact absurd hblk (by simp)
    · have heq : greedyAux (fuel + 1) a b = [] := by simp [greedyAux, hab]
      rw [heq]
      simp

/-- **One block per set bit, stated on `binaryCover` itself.** `binaryCover.
    cover 0 b` has exactly `popcount b` blocks, for `b > 0` — the greedy walk
    from `a = 0` never leaves the remaining-bound phase (`Or.inl rfl`
    instantiates `greedyAux_length_eq_popcount`'s own `hRB` at `a = 0`
    trivially, per that theorem's own doc comment). -/
theorem binaryCover_prefix_popcount (b : Nat) (hb : 0 < b) :
    (binaryCover.cover 0 b).length = popcount b := by
  show (if (0:Nat) < b then greedyCover 0 b else [(b, 0)]).length = popcount b
  rw [if_pos hb]
  show (greedyAux (b - 0) 0 b).length = popcount b
  have h := greedyAux_length_eq_popcount (b - 0) 0 b (Nat.le_refl _) (Or.inl rfl)
  rw [h]
  congr 1

/-- **The prefix cover's block lengths are pairwise distinct.** From
    `greedyAux_lengths_pairwise_gt` for `b > 0`; at `b = 0` the cover is the
    single pin. With `binaryCover_prefix_lengths_pow2` below, the blocks are
    distinct powers of two summing to `b`, which are exactly its set bits. -/
theorem binaryCover_prefix_lengths_nodup (b : Nat) :
    ((binaryCover.cover 0 b).map Prod.snd).Nodup := by
  show ((if (0:Nat) < b then greedyCover 0 b else [(b, 0)]).map Prod.snd).Nodup
  by_cases hb : (0:Nat) < b
  · simp only [hb, if_true]
    show ((greedyAux (b - 0) 0 b).map Prod.snd).Nodup
    have h := greedyAux_lengths_pairwise_gt (b - 0) 0 b (Or.inl rfl)
    exact h.imp (fun {_ _} hxy => Nat.ne_of_gt hxy)
  · simp only [hb, if_false]
    simp

/-- **Every block of a nonempty prefix cover has power-of-two length.** Each
    block is `Aligned` (`binaryCover_aligned`), and for `b > 0` no block is
    the zero-length pin, since every block of `greedyAux` has positive length
    (`greedyAux_pos`). -/
theorem binaryCover_prefix_lengths_pow2 (b : Nat) (hb : 0 < b) :
    ∀ blk ∈ binaryCover.cover 0 b, ∃ j, blk.2 = 2 ^ j := by
  intro blk hblk
  have hpos : 0 < blk.2 := by
    have hmem : blk ∈ greedyAux (b - 0) 0 b := by
      simpa [binaryCover, greedyCover, hb] using hblk
    exact greedyAux_pos _ _ _ _ hmem
  rcases binaryCover_aligned 0 b blk hblk with h0 | ⟨j, k, rfl⟩
  · omega
  · exact ⟨j, rfl⟩

/-! ## Why `pinsEnd` cannot be dropped

A `cover`-like function supplying **no** blocks for a positive, empty window
(`cover b b = []`, `b > 0`) lets a window-shaped verifier accept the
empty certificate against the commitment of the **empty** record, while
`rangeClaim`'s own `b ≤ w.length` conjunct fails there (`b > 0 = [].length`).
That alone leaves open whether such a `cover` could ever satisfy `consecutive`,
the first half of `pinsEnd` and `count` genuinely, or only by also being
malformed elsewhere. `windowScheme_pinsEnd_needed` below settles it with a
witness: `binaryCover.cover`, with its diagonal entries replaced by `[]`. Away
from the diagonal it is `binaryCover.cover` outright, so it inherits
`consecutive`, `pinsEnd`'s first conjunct and `count` there directly; on the
diagonal the empty list satisfies all three of those vacuously. Only `pinsEnd`'s
second conjunct — some block reaches exactly `b` — fails, at every `b > 0`, and
that is exactly where the counterexample bites. -/

/-- **The counterexample, with a witness proving the other fields
    satisfiable.** A cover function exists that satisfies `consecutive`, the
    first conjunct of `pinsEnd` (every block ends at or before the window's
    own right endpoint) and a count bound of `2 * Nat.log2 (y - x) + 2`, for
    *every* `x y` — yet, lacking the second conjunct of `pinsEnd`, lets a
    window-shaped verifier accept the empty certificate at the
    commitment of the empty record for window `[b, b)` while `rangeClaim b b
    (finalize Γm.e)` fails there, for every `b > 0`. The witness is
    `binaryCover.cover` off the diagonal and `[]` on it. -/
theorem windowScheme_pinsEnd_needed (Context : Type) [Nonempty Context] (μ : Entry → M)
    (finalize : M → V) (b : Nat) (hb : 0 < b) (ξ : Context) :
    ∃ cover : Nat → Nat → List Block,
      (∀ x y, Consecutive ((cover x y).filter (fun blk => 0 < blk.2)) x ∧
        (((cover x y).filter (fun blk => 0 < blk.2)).map Prod.snd).sum = y - x) ∧
      (∀ x y, ∀ blk ∈ cover x y, blk.1 + blk.2 ≤ y) ∧
      (∀ x y, (cover x y).length ≤ 2 * Nat.log2 (y - x) + 2) ∧
      ¬ (∃ blk ∈ cover b b, blk.1 + blk.2 = b) ∧
      (fun (h : Comm) (c : List (Block × M)) =>
          c.map Prod.fst = cover b b ∧ (∀ p ∈ c, Op.openBlock h p.1 p.2) ∧
            finalize (c.foldl (fun acc p => Γm.op acc p.2) Γm.e) = finalize Γm.e)
        (Γ.C ([] : Record Entry)) ([] : List (Block × M)) ∧
      ¬ rangeClaim Γm Context μ finalize b b (finalize Γm.e) [] ξ := by
  refine ⟨fun x y => if x = y then [] else binaryCover.cover x y, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    by_cases hxy : x = y
    · subst hxy; simp [Consecutive]
    · simpa [hxy] using binaryCover.consecutive x y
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
  · refine ⟨by simp, ?_, rfl⟩
    intro p hp; simp at hp
  · rintro ⟨hble, -⟩
    simp only [List.length_nil] at hble
    omega

/-! ## Concrete covers, for the reviewer

`binaryCover.cover`'s `else`-branch pin never fires for these three (each `a <
b`, and `greedyCover`'s own last block already reaches `b`) — the aligned,
segment-tree-shaped decomposition alone, high-bit/maximal-fit first.

Stated as `example`s closed by `decide`: kernel reduction of `binaryCover.cover`
against each literal is a checked computation of its actual output, so a
wrong literal makes `decide` fail to close. -/

example : binaryCover.cover 2 6 = [(2, 2), (4, 2)] := by decide
example : binaryCover.cover 0 6 = [(0, 4), (4, 2)] := by decide
example : binaryCover.cover 5 13 = [(5, 1), (6, 2), (8, 4), (12, 1)] := by decide

/-- `binaryCover.cover 0 6`'s own two blocks above, `[(0,4),(4,2)]`, against
    `6`'s two set bits (`110₂`) — the same `decide`-checked idiom, now for
    `binaryCover_prefix_popcount`'s own claim. -/
example : popcount 6 = 2 := by decide

/-- `13`'s three set bits (`1101₂`); no cover literal above shares `b = 13`
    with the prefix (`5 13` above starts at `a = 5`, not `0`), so this checks
    `popcount` alone, against the count a reviewer can verify by hand. -/
example : popcount 13 = 3 := by decide

end Log.Window
