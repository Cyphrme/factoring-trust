import Core

/-!
# Instance.QueryProof — the prefix-range fold, a third member of the query class

`Instance.Identity` and `Instance.SuretyLite` exercise the neutral ceiling and the
D/C/M trichotomy over two record domains; this third instance stays inside `Core`
alone (no `Ceiling`) and exercises the **scheme** side directly — a list-homomorphic
query answered against the record's own commitment, rather than a claim about
authorship or well-formedness. The query itself is `Σ_μ [0, b)`: a monoid-valued fold
over the prefix `w.take b`, for an abstract measure `μ : Entry → M`. Inclusion and
consistency (Prop. 2.3/2.4 of the query-proofs model this instance is cited against)
are its two content-free specializations; a `μ = fixed constant` fold over `[0, b)` is
a third, non-degenerate one, which is why this instance earns its place beside
`SuretyLite` rather than duplicating a cell the cell table already covers.

Two schemes are exhibited, deliberately kept apart:

1. **The abstract existential** — `queryClaim` is `Determined` and `Monotone`, so
   `endurance_construction` (`Core.Endurance`'s reverse leg) hands back an
   enduring-sound scheme immediately, at the oracle stratum (`npMembership_trivial`).
   This is `endurance_construction` applied, not new content — "the constructed
   verifier IS the demonstration," per the design note this module implements. Its
   certificate is the whole witnessing prefix, not succinct.
2. **The concrete block-summary scheme** (`blockScheme`) — the module's genuine
   content: a certificate of `≤ Nat.log2 b + 1` block summaries (the binary
   decomposition of `b`), each opened against the commitment through an **abstract**
   opening relation `openBlock`, sound only under the explicit hypothesis **H**
   (`OpeningSound`) that an accepted opening equals the block's true fold — the
   collision-freeness grant, made local to this one relation rather than assumed of
   `Commitment` itself. `H` is never a field of `BlockOpener` and never an axiom: it
   is threaded on every theorem that needs it, exactly as `hfiber` is threaded through
   `Instance.Identity`/`Instance.SuretyLite`.

No Merkle hashing anywhere: `openBlock`'s soundness stands on `H` alone, not on a
concrete authentication-path construction — cryptography is the floor this artifact
does not descend to (see `AGENTS.md`).

Row 3's witness sits beside the query scheme rather than inside it: `isTip` is the
"currency" claim of the query-proofs model (Cor. 6.3) — `Determined` (a record either
is `w₀` or it is not, independent of context) but **not** `Monotone` (the very next
append refutes it), so `eon_trilemma_impossibility` forecloses any enduring-sound
scheme for it. This is the module's one negative result, stated to show the positive
one (the query scheme above) does not silently generalize past where monotonicity
holds.
-/

namespace Instance.QueryProof

open EonEalm

/-! ## The fold monoid

No Mathlib: a bare structure standing in for Mathlib's `Monoid`, carrying exactly the
three laws the split lemma (`foldAll_append`) needs and nothing else — `Instance/`
stays Mathlib-free unless `Instance.Identity` already imports it, and it does not. -/

/-- A monoid `(M, ⊕, ε)`, hand-rolled the same way `Core.Model`'s `⊑` is: the three
    laws as explicit fields rather than a borrowed typeclass. -/
structure FoldMonoid (M : Type) where
  /-- The combine `⊕`. -/
  op : M → M → M
  /-- The identity `ε`. -/
  e : M
  assoc : ∀ a b c, op (op a b) c = op a (op b c)
  id_left : ∀ a, op e a = a
  id_right : ∀ a, op a e = a

variable {M : Type} (Γm : FoldMonoid M) (μ : Entry → M)

/-- The list-homomorphic fold over a whole record: `foldAll μ w = μ(w₀) ⊕ … ⊕ μ(w_{n-1})`,
    left-to-right, seeded at `ε`. -/
def foldAll (w : Record) : M := w.foldl (fun acc e => Γm.op acc (μ e)) Γm.e

theorem foldAll_nil : foldAll Γm μ [] = Γm.e := rfl

/-- The list-homomorphism property itself (fold-closed-log §3's `Σ_μ` split, Lemma 3.3,
    specialized to the whole-list case): folding a concatenation is the combine of the
    two folds. -/
theorem foldAll_append (xs ys : Record) :
    foldAll Γm μ (xs ++ ys) = Γm.op (foldAll Γm μ xs) (foldAll Γm μ ys) := by
  sorry

/-- The prefix-range query `Σ_μ [0, b)` — the object this instance exhibits a
    verification scheme for. -/
def prefixFold (w : Record) (b : Nat) : M := foldAll Γm μ (w.take b)

/-! ## Dyadic block decomposition of `b`

`blockLens b` is the binary decomposition of `b` into block lengths (a power of two
per set bit, low bit first), and `blockLens_length_le` bounds the block count by
`Nat.log2 b + 1` — the design's own stated alternative to `Nat.size b`, which core
Lean does not define; `Nat.log2` does (`Init.Data.Nat.Log2`). -/

/-- The binary decomposition of `n`, low bit first: one block of length `1` when the
    low bit is set, then the remaining blocks (from the decomposition of `n / 2`)
    doubled in length. -/
def blockLens (n : Nat) : List Nat :=
  if hz : n = 0 then []
  else (if n % 2 = 1 then [1] else []) ++ (blockLens (n / 2)).map (2 * ·)
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero hz) (by decide)

theorem blockLens_sum (n : Nat) : (blockLens n).sum = n := by
  sorry

/-- The certificate-length bound, in its own right (before it is lifted to
    `blockScheme`'s `Proof`): the binary decomposition of `n` has at most
    `Nat.log2 n + 1` blocks. -/
theorem blockLens_length_le (n : Nat) : (blockLens n).length ≤ Nat.log2 n + 1 := by
  sorry

/-- A block: an offset and a length, identifying the sub-range `[off, off + len)`. -/
abbrev Block := Nat × Nat

/-- Lay block lengths out left to right starting at `start`, pairing each with its
    offset. -/
def withOffsets (start : Nat) : List Nat → List Block
  | [] => []
  | l :: ls => (start, l) :: withOffsets (start + l) ls

theorem withOffsets_length (start : Nat) (ls : List Nat) :
    (withOffsets start ls).length = ls.length := by
  sorry

/-- The canonical block decomposition of `[0, b)`. -/
def blocks (b : Nat) : List Block := withOffsets 0 (blockLens b)

theorem blocks_length_le (b : Nat) : (blocks b).length ≤ Nat.log2 b + 1 := by
  sorry

/-- The true fold of a single block within a given record — what an honest opening
    must equal, and what `blockScheme`'s completeness supplies directly. -/
def blockFold (w : Record) (blk : Block) : M := foldAll Γm μ ((w.drop blk.1).take blk.2)

/-- The block-combination telescoping lemma, general in the starting offset and fold
    accumulator: combining `blockFold` over `withOffsets start ls` (in order) matches
    folding `w` directly over the range `[start, start + ls.sum)`. This is where
    associativity of `Γm.op` does the list-homomorphism work fold-closed-log §3
    attributes to `⊕`. -/
theorem combineBlocks_eq (w : Record) (start : Nat) (ls : List Nat) (acc : M) :
    (withOffsets start ls).foldl (fun a blk => Γm.op a (blockFold Γm μ w blk)) acc
      = Γm.op acc (foldAll Γm μ ((w.drop start).take ls.sum)) := by
  sorry

/-- `combineBlocks_eq` specialized to the canonical decomposition of `[0, b)`: combining
    the true block folds recovers `prefixFold` exactly. -/
theorem blocks_fold_eq (w : Record) (b : Nat) :
    (blocks b).foldl (fun acc blk => Γm.op acc (blockFold Γm μ w blk)) Γm.e
      = prefixFold Γm μ w b := by
  sorry

/-! ## The claim -/

variable {V : Type} (finalize : M → V)

/-- The prefix-range query claim: the fold over `w`'s first `b` entries, finalized,
    equals `v` — and `b` is actually available (`b ≤ w.length`). Ignores `ξ`
    (`Determined`) by construction. -/
def queryClaim (b : Nat) (v : V) : Claim :=
  fun w _ => b ≤ w.length ∧ finalize (prefixFold Γm μ w b) = v

theorem queryClaim_determined (b : Nat) (v : V) : Determined (queryClaim Γm μ finalize b v) := by
  sorry

/-- `w ⊑ w'` leaves `w'.take b = w.take b` for `b ≤ w.length` (fold-closed-log's
    monotone-boundary fact, Theorem 6.2, specialized to a fixed prefix length): the
    query's answer about a committed prefix survives every extension. -/
theorem queryClaim_monotone (b : Nat) (v : V) : Monotone (queryClaim Γm μ finalize b v) := by
  sorry

/-- `C`, at the oracle stratum: trivially satisfiable, per `Core.Corollaries.
    npMembership_trivial` — the same triviality every instance in this corpus cites
    rather than re-derives (a genuinely certifiable witness is a follow-up-paper
    concern, per `Instance.SuretyLite`'s own module doc). -/
theorem queryClaim_hnp (b : Nat) (v : V) :
    NPMembership (determinedProj (queryClaim Γm μ finalize b v) (queryClaim_determined Γm μ finalize b v)) :=
  npMembership_trivial _

/-! ## The scheme, obtained from the biconditional's reverse leg

`queryClaim` is `Determined` and `Monotone`; `endurance_construction` (`Core.
Endurance`'s ⟸ direction) therefore hands back an enduring-sound scheme with no
further work — the constructed verifier IS the demonstration. Its certificate is the
generic one (`Record × Unit × Γ.VCProof`, from `npMembership_trivial`'s `Witness :=
Unit`), i.e. the whole witnessing prefix: this leg proves existence, not succinctness,
which is exactly why the concrete scheme below is exhibited separately. -/

theorem queryClaim_enduring_exists {Comm : Type} (Γ : Commitment Comm) (b : Nat) (v : V) :
    ∃ S : Scheme Γ (queryClaim Γm μ finalize b v), EnduringSound S := by
  sorry

/-! ## The concrete block-summary scheme

`BlockOpener` carries the abstract opening relation alone — "a small structure," per
the design note this module implements — and nothing else: soundness (`H`,
`OpeningSound`) and opening-completeness (`OpeningComplete`) are both external
hypotheses on the theorems below, never fields, exactly as `Core.Commitment`'s module
doc distinguishes `binding` (a field, unconditionally required) from the collision
extraction that discharges `Commitment.soundness` at the effective stratum (cited,
conditional). -/

/-- The abstract block-opening relation, bundled alone. -/
structure BlockOpener (Comm : Type) (M : Type) where
  /-- `openBlock h blk m` reads "the certificate's claim that block `blk` folds to `m`
      opens against commitment `h`." -/
  openBlock : Comm → Block → M → Prop

variable {Comm : Type} (Γ : Commitment Comm) (Op : BlockOpener Comm M)

/-- **H** — block-opening soundness, the collision-freeness grant made local: every
    accepted opening equals the true fold of that block within the record that
    produced the commitment. A hypothesis, never a field, never an axiom. -/
def OpeningSound : Prop := ∀ w blk m, Op.openBlock (Γ.C w) blk m → m = blockFold Γm μ w blk

/-- Opening completeness: the true fold of every block opens against the record's own
    commitment — the mechanical half an honest prover holding the record always has
    available, needed for `blockScheme`'s own completeness field (E1). -/
def OpeningComplete : Prop := ∀ w blk, Op.openBlock (Γ.C w) blk (blockFold Γm μ w blk)

/-- The concrete block-summary scheme: a certificate is a list of `(block, summary)`
    pairs matching the canonical decomposition exactly, each summary opened, and the
    finalized recombination equal to the claimed answer. -/
def blockScheme (b : Nat) (v : V) (hc : OpeningComplete Γm μ Γ Op) :
    Scheme Γ (queryClaim Γm μ finalize b v) where
  Proof := List (Block × M)
  V := fun h c =>
    c.map Prod.fst = blocks b ∧
      (∀ p ∈ c, Op.openBlock h p.1 p.2) ∧
      finalize (c.foldl (fun acc p => Γm.op acc p.2) Γm.e) = v
  completeness := by
    sorry

/-- The block scheme is snapshot-sound under `H`: acceptance forces the finalized
    combination of the *true* block folds to equal `v`, and `blocks_fold_eq`
    identifies that combination with `prefixFold`. -/
theorem blockScheme_snapshotSound (b : Nat) (v : V) (hc : OpeningComplete Γm μ Γ Op)
    (H : OpeningSound Γm μ Γ Op) :
    SnapshotSound (blockScheme Γm μ finalize Γ Op b v hc) := by
  sorry

/-- Snapshot-sound plus `Monotone φ` gives enduring-sound directly (`w' ⊒ w` lifts
    along the claim's own monotonicity, not the scheme's) — the complementary
    direction to `Core.Schemes.enduringSound_snapshotSound`, proved inline since
    `Core/Schemes.lean` is outside this dispatch's file surface. -/
theorem blockScheme_enduringSound (b : Nat) (v : V) (hc : OpeningComplete Γm μ Γ Op)
    (H : OpeningSound Γm μ Γ Op) :
    EnduringSound (blockScheme Γm μ finalize Γ Op b v hc) := by
  sorry

/-- The certificate-length bound, on `blockScheme`'s own `Proof` — the module's
    headline claim: any certificate `V` accepts has at most `Nat.log2 b + 1` block
    summaries. Needs neither `H` nor `hc`: it is a structural fact about acceptance
    (`c.map Prod.fst = blocks b` forces the length), not a soundness consequence. -/
theorem blockScheme_certLen (b : Nat) (v : V) (hc : OpeningComplete Γm μ Γ Op)
    (h : Comm) (c : List (Block × M))
    (hacc : (blockScheme Γm μ finalize Γ Op b v hc).V h c) :
    c.length ≤ Nat.log2 b + 1 := by
  sorry

/-! ## Row 3 — the currency witness, beside the query scheme

`isTip w₀` is `queryClaim`'s dual: the query-proofs model's Corollary 6.3, "no proof of
currency," restated in this model's own `Claim` type. -/

/-- "The record is exactly `w₀`" — `Determined` (ignores `ξ`), refuted by the very next
    append. -/
def isTip (w₀ : Record) : Claim := fun w _ => w = w₀

theorem isTip_determined (w₀ : Record) : Determined (isTip w₀) := by
  sorry

/-- Not `Monotone`: `w₀ ⊑ w₀ ++ [e]`, but `isTip w₀` holds at `w₀` and fails at
    `w₀ ++ [e]` — the `[] → [e]` flip idiom `Witness.Cells.absenceClaim_not_monotone`
    uses, parametric in `e` since `Core.Model.Entry` carries no inhabitedness axiom. -/
theorem isTip_not_monotone (w₀ : Record) (e : Entry) (ξ : Context) :
    ¬ Monotone (isTip w₀) := by
  sorry

/-- The connection to the endurance biconditional: `isTip` admits no enduring-sound
    scheme at any commitment, at the oracle stratum — `eon_trilemma_impossibility`
    applied, the query scheme's positive result mirrored by its negative complement. -/
theorem isTip_no_enduring_scheme {Comm : Type} (Γ : Commitment Comm) (w₀ : Record)
    (e : Entry) (ξ : Context) :
    ¬ ∃ S : Scheme Γ (isTip w₀), EnduringSound S := by
  sorry

end Instance.QueryProof
