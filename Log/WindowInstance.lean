import Log.WindowScheme

/-!
# Log.WindowInstance — key expiry decided from three block summaries

**Rank: structures (3), the log; the certificate side.** It reads the
bounded window scheme (`Log.WindowScheme`) and `Log.QueryProof`'s key-expiry
claim, and contributes no theorem of its own: one concrete run of the scheme,
whose values are kernel-checked.

The window scheme (`Log.WindowScheme`) answers a window of the log from the
summaries of the aligned blocks that tile it. This module is one concrete
run of it, small enough to draw: the window figure draws these values, each
kernel-checked here.

## The instance

A record of thirteen key events: the key is issued (entry 0), used eight
times, renewed (entry 9), and used three more times.

| entry | 0     | 1 to 8 | 9     | 10 to 12 |
|-------|-------|--------|-------|----------|
| event | issue | use    | renew | use      |

The claim is "the key expired unrenewed by 13": no entry of `[0, 13)`
renews, `Log.QueryProof.refutationAbsenceClaim` at the predicate `renews`.

## What is demonstrated

* **The tiling.** At `b = 13 = 8 + 4 + 1` the binary cover of `[0, 13)` is
  the three aligned blocks `[0, 8)`, `[8, 12)`, `[12, 13)`, one per set bit of
  13, high bit first (`cover_thirteen`; the general shape is
  `Log.Window.binaryCover_prefix_popcount`).
* **The summaries.** The count of renewing entries in each block is `0`, `1`,
  `0` (`summaries_eq`), the fold summary `Log.Window.countMeasure` gives.
* **The combination.** Adding the three summaries gives `1`
  (`combined_eq`), and that is the direct count over `[0, 13)`
  (`combined_eq_direct`): the block summaries decide the window without
  the entries. The count is nonzero, so the key did not expire unrenewed
  (`not_expired`), by `Log.Window.refutationAbsence_iff_count`: the
  absence claim is the count window claim finalized at zero.
* **The cost.** Each summary fits in the bits the window's length allows
  (`summary_bits`, from `Log.Window.count_foldBounded`), and the
  certificate's total cost, in bits, is within the bound
  `(2 * log2 b + 2) * (log2 b + 1)` that
  `Log.Window.absence_count_certCost` proves for every accepted
  certificate (`cost_within_bound`); here the cost is `3` and the bound `32`.

Every fact is kernel-checked by `decide` or `rfl`.
-/

namespace Log.Window.Instance

open Factoring Log Log.Indexed Log.Window Log.Boundary

/-- The events of a key's life that the claim distinguishes. -/
inductive KeyEvent
  | issue
  | use
  | renew
  deriving DecidableEq, Repr

/-- The refuting predicate of the absence claim: an entry that renews the key. -/
def renews : KeyEvent → Bool
  | .renew => true
  | _ => false

/-- The record: issued, eight uses, one renewal, three uses. -/
def keyRecord : Record KeyEvent :=
  [.issue] ++ List.replicate 8 .use ++ [.renew] ++ List.replicate 3 .use

/-- The window's end. -/
def b : Nat := 13

/-- The certificate the window scheme demands: each block of the cover of
    `[0, b)` with its fold summary, the count of renewing entries in it. -/
def cert : Cert Nat :=
  (binaryCover.cover 0 b).map fun blk =>
    (blk, indexedFold countMonoid (countMeasure renews) keyRecord blk.1 (blk.1 + blk.2))

/-- The record has thirteen entries, so `[0, 13)` is a window of it. -/
theorem length_eq : keyRecord.length = b := by decide

/-- **The tiling.** The binary cover of `[0, 13)` is the aligned blocks
    `[0, 8)`, `[8, 12)`, `[12, 13)`, as (offset, length) pairs. -/
theorem cover_thirteen : binaryCover.cover 0 b = [(0, 8), (8, 4), (12, 1)] := by decide

/-- The three blocks' summaries: the renewal at entry 9 lies in `[8, 12)`. -/
theorem summaries_eq : cert.map Prod.snd = [0, 1, 0] := by decide

/-- The combined answer: the recombination of the three summaries. -/
theorem combined_eq : recombine countMonoid cert = 1 := by decide

/-- **The combined answer is the direct answer.** Recombining the three
    block summaries is the count of renewing entries over the whole window
    `[0, 13)`, computed from the entries. -/
theorem combined_eq_direct :
    recombine countMonoid cert = indexedFold countMonoid (countMeasure renews) keyRecord 0 b := by
  decide

/-- **The key did not expire unrenewed.** The absence claim over `[0, 13)`
    fails: the count window claim finalized at zero, which
    `refutationAbsence_iff_count` proves equivalent to it, is decided by the
    combined count `1 ≠ 0`. -/
theorem not_expired : ¬ Log.QueryProof.refutationAbsenceClaim (Context := Unit) renews b keyRecord () := by
  rw [refutationAbsence_iff_count]
  rintro ⟨-, -, h⟩
  revert h
  decide

/-- Each block's summary fits in the bits its length allows
    (`count_foldBounded`, applied to the three blocks of the cover). -/
theorem summary_bits :
    ∀ p ∈ cert, Nat.log2 p.2 + 1 ≤ Nat.log2 p.1.2 + 1 := by
  intro p hp
  simp only [cert, List.mem_map] at hp
  obtain ⟨blk, hblk, rfl⟩ := hp
  have hb : blk.1 + blk.2 ≤ keyRecord.length := by
    revert blk; rw [length_eq, cover_thirteen]; decide
  have h := count_foldBounded renews keyRecord blk.1 (blk.1 + blk.2) (Nat.le_add_right _ _) hb
  simpa using h

/-- **The certificate's cost.** Three bits in all, within the bound
    `absence_count_certCost` proves for every accepted certificate for this
    window. -/
theorem cost_within_bound :
    certCost (fun n => Nat.log2 n + 1) cert = 3 ∧
      certCost (fun n => Nat.log2 n + 1) cert ≤ (2 * Nat.log2 b + 2) * (Nat.log2 b + 1) := by
  decide

end Log.Window.Instance
