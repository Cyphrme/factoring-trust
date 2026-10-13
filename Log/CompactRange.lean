import Log.Indexed
import Log.Window

/-!
# Log.CompactRange — the compact range, a monoid over indexed entries

**Rank: structures (3), the log; the certificate side.** It reads
`Log.Indexed` and `Log.Window`, and contributes a monoid whose summary is
logarithmic in its window (`compactMonoid`, a theorem) and the separation
of folds over indexed entries from folds over raw entries
(`peak_count_not_flat`). The consistency claim is its domain reading
(`Log.Consistency`).

A compact range summarizes `[a, b)` by the peaks of the perfect subtrees
that tile it, the shape of a Merkle Mountain Range and of Certificate
Transparency's tree: aligned dyadic blocks, each carrying a digest
(`ValidCompact`).

A summary of raw entries cannot be the compact range, for one reason,
translation invariance: no fold over raw entries, over any monoid, measure or
finalizer, determines even a window's peak count (`peak_count_not_flat`).
Over indexed entries it is a fold (`compactMonoid`, `compactMeasure`): an
entry `e` at index `i` is the one-peak list `[((i, 1), leafOf e)]`, and two
peak lists combine by `merge`, which carries two peaks into one exactly when
they are dyadic siblings (`Sibling`), a test that reads the peaks' own
offsets. Every window then folds to its compact range (`compactFold_valid`).

The carrier is the peak lists in normal form (`Normal`: positive blocks, no
merge left to fire), and `merge` is defined on every pair of them, adjacent
or not; a fold only ever merges adjacent windows. The genuine content is
associativity: a carry can cascade, and two association orders run the
cascade against differently shaped intermediate lists. They agree because
the rewrite system "merge an adjacent sibling pair" is confluent, proved here
by Newman's lemma since `Core` and `Log` carry no rewriting library
(`merge_assoc`). The summary is small: at most `2 * Nat.log2 (b - a) + 1`
peaks (`ValidCompact.length_le`), and `Nat.log2 b + 1` for a prefix
(`ValidCompact.prefix_length_le`), the bounds `Log.Window` proves for its
greedy and binary covers. Its block list is unique (the last section).
-/

namespace Log.CompactRange

open Factoring
open Log.Window (Block Consecutive Aligned consecutive_append consecutive_append_inv)
open Log.Indexed

variable {Entry : Type}

/-! ## Siblings, and the carry

The merge reads positions: `Sibling` checks dyadic alignment, using a peak's
own recorded offset, before combining two peaks, not size alone.
`NoAdjacentSiblings` says no merge is left to fire, and `ValidCompact` says a
peak list is the compact range of a window: the canonical decomposition into
maximal aligned perfect subtrees. -/

/-- Two blocks are **siblings**: adjacent, equal size, and the pair's own
    combined start is aligned to twice that size — exactly the two children
    of the next dyadic level's node. -/
def Sibling (blk blk' : Block) : Prop :=
  blk.2 = blk'.2 ∧ blk'.1 = blk.1 + blk.2 ∧ blk.1 % (2 * blk.2) = 0

instance Sibling.decidable (blk blk' : Block) : Decidable (Sibling blk blk') := by
  unfold Sibling; infer_instance

/-- A positive-length block cannot be the *left* half of one sibling pair
    and the *right* half of another at the same time: if `blk` and `blk'`
    are siblings (`blk.1` an even multiple of the shared size `s`) then
    `2 * s ∣ blk'.1 - blk.1 = s` would follow from `blk'` also being
    aligned to `2 * s`, forcing `2 * s ≤ s` against `s > 0`. This is why two
    *distinct* available merges in a list are always at disjoint positions —
    the fact `mergeStep_diamond_le` below builds on. -/
theorem sibling_not_both (blk blk' blk'' : Block) (hpos : blk.2 > 0) (h : Sibling blk blk') :
    ¬ Sibling blk' blk'' := by
  obtain ⟨hsize, hoff, halign⟩ := h
  rintro ⟨_, _, halign'⟩
  have hdvd : 2 * blk.2 ∣ blk.1 := Nat.dvd_of_mod_eq_zero halign
  have hdvd' : 2 * blk.2 ∣ blk'.1 := by
    rw [← hsize] at halign'; exact Nat.dvd_of_mod_eq_zero halign'
  have hdvdSub : 2 * blk.2 ∣ (blk'.1 - blk.1) := Nat.dvd_sub hdvd' hdvd
  have heq : blk'.1 - blk.1 = blk.2 := by omega
  rw [heq] at hdvdSub
  have hle : 2 * blk.2 ≤ blk.2 := Nat.le_of_dvd hpos hdvdSub
  omega

/-- No two adjacent blocks of `l` are siblings — maximality: any two
    adjacent aligned blocks that *could* combine into a bigger aligned block
    already have. -/
def NoAdjacentSiblings : List Block → Prop
  | [] => True
  | [_] => True
  | blk :: blk' :: rest => ¬ Sibling blk blk' ∧ NoAdjacentSiblings (blk' :: rest)

theorem NoAdjacentSiblings.tail {blk : Block} {rest : List Block} :
    NoAdjacentSiblings (blk :: rest) → NoAdjacentSiblings rest := by
  cases rest with
  | nil => intro _; trivial
  | cons hd tl => intro h; exact h.2

/-- `NoAdjacentSiblings` extends across an append with no sibling pair
    straddling the join. -/
theorem NoAdjacentSiblings.append {l1 l2 : List Block} (h1 : NoAdjacentSiblings l1)
    (h2 : NoAdjacentSiblings l2) (hseam : ∀ x ∈ l1.getLast?, ∀ y ∈ l2.head?, ¬ Sibling x y) :
    NoAdjacentSiblings (l1 ++ l2) := by
  induction l1 with
  | nil => simpa using h2
  | cons blk rest ih =>
    cases rest with
    | nil =>
      cases l2 with
      | nil => simpa
      | cons y ys =>
        refine ⟨hseam blk (by simp) y (by simp), ?_⟩
        simpa using h2
    | cons blk' rest' =>
      refine ⟨h1.1, ih h1.2 ?_⟩
      simpa using hseam

variable {D : Type}

/-- **A compact range's own laws**, bundled: `l` genuinely covers `[a, b)`
    with `Consecutive`/positive-length/`Aligned` blocks and no further merge
    left (`NoAdjacentSiblings`) — the "canonical decomposition into maximal
    aligned perfect subtrees", carrying a digest of type
    `D` at each peak. -/
def ValidCompact (l : List (Block × D)) (a b : Nat) : Prop :=
  a ≤ b ∧ Consecutive (l.map Prod.fst) a ∧ ((l.map Prod.fst).map Prod.snd).sum = b - a ∧
    (∀ blk ∈ l.map Prod.fst, blk.2 > 0) ∧ (∀ blk ∈ l.map Prod.fst, Aligned blk) ∧
    NoAdjacentSiblings (l.map Prod.fst)

theorem ValidCompact.nil (a : Nat) : ValidCompact ([] : List (Block × D)) a a := by
  refine ⟨Nat.le_refl a, trivial, ?_, ?_, ?_, trivial⟩ <;> simp

variable (comb : D → D → D)

/-- **The alignment-aware carry.** Push `item` onto the stack `s`
    (position-descending, most-recently-processed on top); while the top
    and `item` are siblings, pop and carry the merged peak forward instead
    — merging on alignment (`Sibling`, using the blocks' own recorded
    offsets), not on size. -/
def insertMerge : List (Block × D) → (Block × D) → List (Block × D)
  | [], item => [item]
  | (blk, d) :: rest, item =>
      if Sibling blk item.1 then
        insertMerge rest ((blk.1, 2 * blk.2), comb d item.2)
      else
        item :: (blk, d) :: rest

theorem insertMerge_nil (item : Block × D) : insertMerge comb [] item = [item] := rfl

theorem insertMerge_sibling (blk : Block) (d : D) (rest : List (Block × D)) (item : Block × D)
    (h : Sibling blk item.1) :
    insertMerge comb ((blk, d) :: rest) item
      = insertMerge comb rest ((blk.1, 2 * blk.2), comb d item.2) := by
  show (if Sibling blk item.1 then _ else _) = _
  rw [if_pos h]

theorem insertMerge_not_sibling (blk : Block) (d : D) (rest : List (Block × D)) (item : Block × D)
    (h : ¬ Sibling blk item.1) :
    insertMerge comb ((blk, d) :: rest) item = item :: (blk, d) :: rest := by
  show (if Sibling blk item.1 then _ else _) = _
  rw [if_neg h]

/-- Merging two aligned siblings gives an aligned block at the next dyadic
    level: `blk = (k·2^j, 2^j)` with `k` even (`blk.1 % (2·blk.2) = 0`), so
    the merged `(blk.1, 2·blk.2) = ((k/2)·2^(j+1), 2^(j+1))`. -/
theorem sibling_merge_aligned (blk blk' : Block) (h : Sibling blk blk') (ha : Aligned blk) :
    Aligned (blk.1, 2 * blk.2) := by
  obtain ⟨_, _, halign⟩ := h
  rcases ha with h0 | ⟨j, k, heq⟩
  · left; omega
  · right
    have hfst : blk.1 = k * 2 ^ j := congrArg Prod.fst heq
    have hsnd : blk.2 = 2 ^ j := congrArg Prod.snd heq
    rw [hfst, hsnd] at halign ⊢
    have hpow : (0:Nat) < 2 ^ j := Nat.two_pow_pos j
    have hdvd : 2 * 2 ^ j ∣ k * 2 ^ j := Nat.dvd_of_mod_eq_zero halign
    have hdvd2 : (2:Nat) ∣ k := by
      have heq2 : k * 2 ^ j = 2 ^ j * k := Nat.mul_comm k (2 ^ j)
      have heq3 : (2:Nat) * 2 ^ j = 2 ^ j * 2 := Nat.mul_comm 2 (2 ^ j)
      rw [heq2, heq3] at hdvd
      exact (Nat.mul_dvd_mul_iff_left hpow).mp hdvd
    obtain ⟨k', hk'⟩ := hdvd2
    refine ⟨j + 1, k', ?_⟩
    rw [Prod.mk.injEq, hk', Nat.pow_succ]
    constructor
    · simp [Nat.mul_comm, Nat.mul_assoc]
    · simp [Nat.mul_comm]

/-- `NoAdjacentSiblings` of a list ending in one more block implies
    `NoAdjacentSiblings` of the list without it — the fact the "push, no
    merge" branch of `insertMerge` needs to un-cons a stack's own reverse. -/
theorem NoAdjacentSiblings_dropLast {l : List Block} {blk : Block}
    (h : NoAdjacentSiblings (l ++ [blk])) : NoAdjacentSiblings l := by
  induction l with
  | nil => trivial
  | cons hd tl ih =>
    cases tl with
    | nil => trivial
    | cons hd2 tl2 =>
      obtain ⟨h1, h2⟩ := h
      exact ⟨h1, ih h2⟩

theorem List.getLast?_append_singleton (l : List Block) (blk : Block) :
    (l ++ [blk]).getLast? = some blk := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    cases tl with
    | nil => rfl
    | cons hd2 tl2 => simpa using ih

/-- **Extending a compact range by one more block.** Given `l` valid for
    `[a, b)` and a new block starting exactly at `b`, appending it stays
    valid *provided* the new block is not a sibling of `l`'s own last block
    — the seam `insertMerge`'s "push" branch has already checked. -/
theorem ValidCompact_extend {l : List (Block × D)} {a b : Nat} {blk : Block} {d : D}
    (hl : ValidCompact l a b) (hpos : blk.2 > 0) (halign : Aligned blk) (hoff : blk.1 = b)
    (hseam : ∀ x ∈ (l.map Prod.fst).getLast?, ¬ Sibling x blk) :
    ValidCompact (l ++ [(blk, d)]) a (b + blk.2) := by
  obtain ⟨hab, hcons, hsum, hposl, halignl, hns⟩ := hl
  have hmapeq : (l ++ [(blk, d)]).map Prod.fst = l.map Prod.fst ++ [blk] := by simp
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hmapeq]
    apply consecutive_append (l.map Prod.fst) [blk] a hcons
    have hend : a + ((l.map Prod.fst).map Prod.snd).sum = b := by omega
    rw [hend]
    exact ⟨hoff, trivial⟩
  · rw [hmapeq]; simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons,
      List.map_nil, List.sum_nil]
    omega
  · intro blk' hblk'
    rw [hmapeq] at hblk'
    rcases List.mem_append.mp hblk' with h | h
    · exact hposl blk' h
    · simp only [List.mem_singleton] at h; subst h; exact hpos
  · intro blk' hblk'
    rw [hmapeq] at hblk'
    rcases List.mem_append.mp hblk' with h | h
    · exact halignl blk' h
    · simp only [List.mem_singleton] at h; subst h; exact halign
  · rw [hmapeq]
    exact hns.append trivial (fun x hx y hy => by
      have hy' : blk = y := by simpa using hy
      subst hy'
      exact hseam x hx)

/-- **Retracting a compact range's last block.** The inverse of
    `ValidCompact_extend`: everything but the last block is itself a
    compact range, up to that block's own start. -/
theorem ValidCompact_retract {l : List (Block × D)} {a c : Nat} {blk : Block} {d : D}
    (h : ValidCompact (l ++ [(blk, d)]) a c) :
    ValidCompact l a blk.1 ∧ blk.1 + blk.2 = c ∧ blk.2 > 0 ∧ Aligned blk := by
  obtain ⟨hab, hcons, hsum, hposl, halignl, hns⟩ := h
  have hmapeq : (l ++ [(blk, d)]).map Prod.fst = l.map Prod.fst ++ [blk] := by simp
  rw [hmapeq] at hcons hsum hposl halignl hns
  obtain ⟨hcons1, hcons2⟩ := consecutive_append_inv (l.map Prod.fst) [blk] a hcons
  obtain ⟨hoff, _⟩ := hcons2
  have hsum' : ((l.map Prod.fst).map Prod.snd).sum = blk.1 - a := by omega
  have hposblk : blk.2 > 0 := hposl blk (by simp)
  have halignblk : Aligned blk := halignl blk (by simp)
  have hsplit : ((l.map Prod.fst ++ [blk]).map Prod.snd).sum
      = ((l.map Prod.fst).map Prod.snd).sum + blk.2 := by simp
  refine ⟨⟨by omega, hcons1, hsum', ?_, ?_, NoAdjacentSiblings_dropLast hns⟩, by omega, hposblk,
    halignblk⟩
  · intro blk' hblk'; exact hposl blk' (List.mem_append_left _ hblk')
  · intro blk' hblk'; exact halignl blk' (List.mem_append_left _ hblk')

/-- **`insertMerge` preserves validity, one item at a time.** The stack `s`
    (position-descending; `s.reverse` is the ascending compact range it
    represents) stays a valid compact range, extended by the new item's own
    length, whether `insertMerge` merges it into the top or simply pushes
    it — the two branches are exactly `ValidCompact_retract` feeding
    `sibling_merge_aligned` into the recursive call, and `ValidCompact_extend`
    at the seam `insertMerge`'s own `if` has already checked. -/
theorem insertMerge_preserves (comb : D → D → D) :
    ∀ (s : List (Block × D)) {a y : Nat}, ValidCompact s.reverse a y →
      ∀ {blk : Block} {d : D}, blk.2 > 0 → Aligned blk → blk.1 = y →
      ValidCompact (insertMerge comb s (blk, d)).reverse a (y + blk.2)
  | [], a, y, hs, blk, d, hpos, halign, hoff => by
      have hay : a = y := by
        obtain ⟨hab, _, hsum, _, _, _⟩ := hs
        simp at hsum
        omega
      rw [insertMerge_nil]
      simpa [hay] using
        ValidCompact_extend (l := ([] : List (Block × D))) (ValidCompact.nil a) hpos halign
          (by omega)
  | (blk0, d0) :: rest, a, y, hs, blk, d, hpos, halign, hoff => by
      have hrev : ((blk0, d0) :: rest : List (Block × D)).reverse
          = rest.reverse ++ [(blk0, d0)] := by simp
      rw [hrev] at hs
      obtain ⟨hrestvalid, hend, hpos0, halign0⟩ := ValidCompact_retract hs
      by_cases hsib : Sibling blk0 blk
      · rw [insertMerge_sibling comb blk0 d0 rest (blk, d) hsib]
        have halignMerged := sibling_merge_aligned blk0 blk hsib halign0
        obtain ⟨hsz, _, _⟩ := hsib
        have := insertMerge_preserves comb rest
          (a := a) (y := blk0.1) hrestvalid (blk := (blk0.1, 2 * blk0.2)) (d := comb d0 d)
          (by omega) halignMerged rfl
        have heq : blk0.1 + 2 * blk0.2 = y + blk.2 := by omega
        rwa [heq] at this
      · rw [insertMerge_not_sibling comb blk0 d0 rest (blk, d) hsib]
        have hrev2 : ((blk, d) :: (blk0, d0) :: rest : List (Block × D)).reverse
            = ((blk0, d0) :: rest : List (Block × D)).reverse ++ [(blk, d)] := by simp
        rw [hrev2, hrev]
        have hseam : ∀ x ∈ ((rest.reverse ++ [(blk0, d0)]).map Prod.fst).getLast?, ¬ Sibling x blk := by
          intro x hx
          have hmapeq : (rest.reverse ++ [(blk0, d0)]).map Prod.fst = rest.reverse.map Prod.fst ++ [blk0] := by
            simp
          rw [hmapeq, List.getLast?_append_singleton] at hx
          have hxeq : blk0 = x := by simpa using hx
          rwa [← hxeq]
        have := ValidCompact_extend (l := rest.reverse ++ [(blk0, d0)]) (a := a) (b := y) (d := d)
          hs hpos halign hoff hseam
        exact this
  termination_by s => s.length

/-- Un-cons a compact range: its head block starts exactly at the range's
    own start, and the tail is a compact range of what remains. -/
theorem ValidCompact_cons_inv {blk : Block} {d : D} {tl : List (Block × D)} {y c : Nat}
    (h : ValidCompact ((blk, d) :: tl) y c) :
    blk.1 = y ∧ blk.2 > 0 ∧ Aligned blk ∧ ValidCompact tl (y + blk.2) c := by
  obtain ⟨hab, hcons, hsum, hposl, halignl, hns⟩ := h
  have hoff : blk.1 = y := hcons.1
  have hpos : blk.2 > 0 := hposl blk (by simp)
  have halign : Aligned blk := halignl blk (by simp)
  simp only [List.map_cons, List.sum_cons] at hsum
  have hsumtl : ((tl.map Prod.fst).map Prod.snd).sum = c - (y + blk.2) := by omega
  have hle : y + blk.2 ≤ c := by omega
  have hpostl : ∀ blk' ∈ tl.map Prod.fst, blk'.2 > 0 :=
    fun blk' hblk' => hposl blk' (List.mem_cons_of_mem _ hblk')
  have haligntl : ∀ blk' ∈ tl.map Prod.fst, Aligned blk' :=
    fun blk' hblk' => halignl blk' (List.mem_cons_of_mem _ hblk')
  exact ⟨hoff, hpos, halign, hle, hcons.2, hsumtl, hpostl, haligntl, hns.tail⟩

/-- **`insertMerge`, folded over a whole compact range, preserves
    validity.** The fold-level closure theorem: merging two adjacent
    compact ranges through `insertMerge`, one block at a time, produces a
    compact range of their union. -/
theorem foldInsertMerge_preserves (comb : D → D → D) :
    ∀ (l2 : List (Block × D)) {s : List (Block × D)} {a y c : Nat},
      ValidCompact s.reverse a y → ValidCompact l2 y c →
      ValidCompact (l2.foldl (insertMerge comb) s).reverse a c
  | [], s, a, y, c, hs, hl2 => by
      have hyc : y = c := by
        obtain ⟨hab, _, hsum, _, _, _⟩ := hl2
        simp at hsum
        omega
      simpa [hyc] using hs
  | (blk, d) :: tl, s, a, y, c, hs, hl2 => by
      obtain ⟨hoff, hpos, halign, htl⟩ := ValidCompact_cons_inv hl2
      have hstep := insertMerge_preserves comb s (d := d) hs hpos halign hoff
      have := foldInsertMerge_preserves comb tl (s := insertMerge comb s (blk, d))
        (a := a) (y := y + blk.2) (c := c) hstep htl
      simpa [List.foldl_cons] using this

/-- A known adjacent pair, anywhere inside a `NoAdjacentSiblings` list, is
    not a sibling pair — the fact `foldl_insertMerge_no_merge` needs at the
    seam between an unprocessed stack and the next item to insert. -/
theorem NoAdjacentSiblings_adjacent_pair :
    ∀ (l1 : List Block) (b1 b2 : Block) (l2 : List Block),
      NoAdjacentSiblings (l1 ++ b1 :: b2 :: l2) → ¬ Sibling b1 b2 := by
  intro l1
  induction l1 with
  | nil => intro b1 b2 l2 h; exact h.1
  | cons hd tl ih =>
    intro b1 b2 l2 h
    cases tl with
    | nil => exact h.2.1
    | cons hd2 tl2 => exact ih b1 b2 l2 h.2

/-- **No merge fires while the whole sequence stays sibling-free.** If the
    combined, ascending sequence `s.reverse ++ l` has no adjacent siblings
    anywhere — including at the seam between `s` and `l` — then folding `l`
    into the stack `s` never triggers `insertMerge`'s merge branch: it just
    pushes every item of `l`, building `l.reverse ++ s`. This is the base
    case `insertMerge_preserves`'s own recursion specializes to no-op. -/
theorem foldl_insertMerge_no_merge (comb : D → D → D) :
    ∀ (l s : List (Block × D)), NoAdjacentSiblings ((s.reverse ++ l).map Prod.fst) →
      l.foldl (insertMerge comb) s = l.reverse ++ s
  | [], s, _ => rfl
  | (blk, d) :: tl, s, h => by
      have hstep : insertMerge comb s (blk, d) = (blk, d) :: s := by
        cases s with
        | nil => rfl
        | cons hd0 srest =>
          have hmapeq : (((hd0 :: srest : List (Block × D)).reverse ++ (blk, d) :: tl).map Prod.fst)
              = srest.reverse.map Prod.fst ++ hd0.1 :: blk :: tl.map Prod.fst := by simp
          rw [hmapeq] at h
          have hnotsib : ¬ Sibling hd0.1 blk :=
            NoAdjacentSiblings_adjacent_pair (srest.reverse.map Prod.fst) hd0.1 blk
              (tl.map Prod.fst) h
          exact insertMerge_not_sibling comb hd0.1 hd0.2 srest (blk, d)
            (by simpa using hnotsib)
      rw [List.foldl_cons, hstep]
      have hmapeq2 : (((blk, d) :: s).reverse ++ tl).map Prod.fst
          = s.reverse.map Prod.fst ++ blk :: tl.map Prod.fst := by simp
      have h' : NoAdjacentSiblings ((s.reverse ++ (blk, d) :: tl).map Prod.fst) := h
      have h'' : NoAdjacentSiblings ((((blk, d) :: s).reverse ++ tl).map Prod.fst) := by
        rw [hmapeq2]; simpa using h'
      have := foldl_insertMerge_no_merge comb tl ((blk, d) :: s) h''
      simpa using this

/-- **A sibling-free list folds, from the empty stack, to its own
    reverse.** `foldl_insertMerge_no_merge` at `s := []`. -/
theorem foldl_insertMerge_self (comb : D → D → D) (l : List (Block × D))
    (h : NoAdjacentSiblings (l.map Prod.fst)) :
    l.foldl (insertMerge comb) [] = l.reverse := by
  have := foldl_insertMerge_no_merge comb l [] (by simpa using h)
  simpa using this

/-! ## The merge, and the normal form

`merge l l'` reverses `l` into a stack and inserts `l'`'s peaks one at a
time, `insertMerge` carrying wherever the stack's top and the next peak are
siblings. On two adjacent compact ranges it is the compact range of their
union (`ValidCompact.merge`). Siblings are adjacent, so peaks that do not
meet are kept side by side, and `merge` is defined on every pair of lists. A
list is in normal form (`Normal`) when every block has positive length and
no merge is left to fire; merging normal lists keeps them normal
(`merge_normal`). -/

/-- Merge the peaks of `l'` into `l`, carrying sibling pairs. -/
def merge (l l' : List (Block × D)) : List (Block × D) :=
  (l'.foldl (insertMerge comb) l.reverse).reverse

/-- **Adjacent compact ranges merge to the compact range of their union.** -/
theorem ValidCompact.merge {l l' : List (Block × D)} {a b c : Nat} (h : ValidCompact l a b)
    (h' : ValidCompact l' b c) : ValidCompact (merge comb l l') a c :=
  foldInsertMerge_preserves comb l' (s := l.reverse) (by rw [List.reverse_reverse]; exact h) h'

/-- A peak list in normal form: every block of positive length, and no two
    adjacent blocks siblings, so no merge is left to fire. -/
def Normal (l : List (Block × D)) : Prop :=
  (∀ blk ∈ l.map Prod.fst, blk.2 > 0) ∧ NoAdjacentSiblings (l.map Prod.fst)

theorem ValidCompact.normal {l : List (Block × D)} {a b : Nat} (h : ValidCompact l a b) :
    Normal l :=
  ⟨h.2.2.2.1, h.2.2.2.2.2⟩

/-- `insertMerge` keeps a normal stack normal: a push checks the seam, and a
    carry recurses on the rest of the stack with a positive merged block. -/
theorem insertMerge_normal :
    ∀ (s : List (Block × D)) (item : Block × D), Normal s.reverse → item.1.2 > 0 →
      Normal (insertMerge comb s item).reverse
  | [], item, _, hpos => by
      rw [insertMerge_nil]
      refine ⟨?_, trivial⟩
      intro blk hblk
      simp only [List.reverse_singleton, List.map_cons, List.map_nil, List.mem_singleton] at hblk
      subst hblk; exact hpos
  | (blk0, d0) :: rest, item, hs, hpos => by
      have hmap : (((blk0, d0) :: rest : List (Block × D)).reverse).map Prod.fst
          = rest.reverse.map Prod.fst ++ [blk0] := by simp
      obtain ⟨hspos, hsns⟩ := hs
      rw [hmap] at hspos hsns
      have hpos0 : blk0.2 > 0 := hspos blk0 (by simp)
      by_cases hsib : Sibling blk0 item.1
      · rw [insertMerge_sibling comb blk0 d0 rest item hsib]
        refine insertMerge_normal rest _ ⟨fun blk hblk => hspos blk (List.mem_append_left _ (by
          simpa using hblk)), by simpa using NoAdjacentSiblings_dropLast hsns⟩ ?_
        show 2 * blk0.2 > 0
        omega
      · rw [insertMerge_not_sibling comb blk0 d0 rest item hsib]
        have hmap2 : ((item :: (blk0, d0) :: rest : List (Block × D)).reverse).map Prod.fst
            = (rest.reverse.map Prod.fst ++ [blk0]) ++ [item.1] := by simp
        refine ⟨?_, ?_⟩
        · rw [hmap2]
          intro blk hblk
          rcases List.mem_append.mp hblk with h | h
          · exact hspos blk h
          · simp only [List.mem_singleton] at h; subst h; exact hpos
        · rw [hmap2]
          refine hsns.append trivial ?_
          intro x hx y hy
          rw [List.getLast?_append_singleton] at hx
          have hx' : blk0 = x := by simpa using hx
          have hy' : item.1 = y := by simpa using hy
          subst hx'; subst hy'
          exact hsib

theorem foldl_insertMerge_normal :
    ∀ (l s : List (Block × D)), Normal s.reverse → (∀ blk ∈ l.map Prod.fst, blk.2 > 0) →
      Normal (l.foldl (insertMerge comb) s).reverse
  | [], _, hs, _ => hs
  | item :: tl, s, hs, hpos => by
      rw [List.foldl_cons]
      exact foldl_insertMerge_normal tl _
        (insertMerge_normal comb s item hs (hpos item.1 (List.mem_map_of_mem List.mem_cons_self)))
        (fun blk hblk => hpos blk (by simp only [List.map_cons]; exact List.mem_cons_of_mem _ hblk))

theorem merge_normal {l l' : List (Block × D)} (h : Normal l) (h' : Normal l') :
    Normal (merge comb l l') :=
  foldl_insertMerge_normal comb l' l.reverse (by rw [List.reverse_reverse]; exact h) h'.1

/-! ### Associativity, via confluence

`merge`'s two association orders run the carry cascade against
differently-shaped intermediate lists; they provably reach the same answer,
but *why* is confluence of the rewrite system "merge an adjacent sibling
pair," not a bookkeeping identity. `MergeStep` is one such rewrite; two
distinct available rewrites of the same list are always at disjoint
positions (`sibling_not_both` rules out the only way they could overlap),
so they commute (`mergeStep_diamond`) — from which `confluence`, proved
below for an arbitrary well-founded locally-confluent relation since this
Mathlib-free codebase carries no general rewriting library, gives the two
association orders the same irreducible result. -/

/-- Two lists agreeing on a common concatenation, the shorter prefix
    extending into the longer — the list-surgery fact `mergeStep_diamond`
    needs to compare two redex positions in the same list. -/
theorem List.common_prefix_le {α : Type} {p1 r1 p2 r2 : List α} (h : p1 ++ r1 = p2 ++ r2)
    (hle : p1.length ≤ p2.length) : ∃ mid, p2 = p1 ++ mid ∧ r1 = mid ++ r2 := by
  refine ⟨p2.drop p1.length, ?_, ?_⟩
  · have h1 : p1 = (p1 ++ r1).take p1.length := by simp
    have h2 : (p1 ++ r1).take p1.length = (p2 ++ r2).take p1.length := by rw [h]
    have h3 : (p2 ++ r2).take p1.length = p2.take p1.length := by
      rw [List.take_append_of_le_length hle]
    have h4 : p2.take p1.length = p1 := (h1.trans (h2.trans h3)).symm
    have h5 : p2 = p2.take p1.length ++ p2.drop p1.length :=
      (List.take_append_drop p1.length p2).symm
    rw [h4] at h5
    exact h5
  · have h1 : r1 = (p1 ++ r1).drop p1.length := by simp
    rw [h1, h, List.drop_append_of_le_length hle]

/-- The reflexive-transitive closure of a relation, peeled from the left —
    the shape `confluence`'s own induction needs to case on the *first*
    step. -/
inductive RTC {α : Type} (R : α → α → Prop) : α → α → Prop where
  | refl (x : α) : RTC R x x
  | head {x y z : α} : R x y → RTC R y z → RTC R x z

theorem RTC.single {α : Type} {R : α → α → Prop} {x y : α} (h : R x y) : RTC R x y :=
  RTC.head h (RTC.refl y)

theorem RTC.trans {α : Type} {R : α → α → Prop} :
    ∀ {x y z : α}, RTC R x y → RTC R y z → RTC R x z
  | _, _, _, RTC.refl _, h2 => h2
  | _, _, _, RTC.head hxy hyz', h2 => RTC.head hxy (RTC.trans hyz' h2)

theorem RTC.measure_le {α : Type} {R : α → α → Prop} (measure : α → Nat)
    (hdec : ∀ x y, R x y → measure y ≤ measure x) :
    ∀ {x y : α}, RTC R x y → measure y ≤ measure x
  | _, _, RTC.refl _ => Nat.le_refl _
  | _, _, RTC.head hxy hyz => Nat.le_trans (RTC.measure_le measure hdec hyz) (hdec _ _ hxy)

/-- **Newman's Lemma.** A well-founded (via an explicit `Nat` measure that
    strictly decreases along `R`), locally confluent relation is confluent
    — proved from scratch, since this Mathlib-free codebase carries no
    general abstract-rewriting library. Strong induction on `measure x`:
    the two first steps `x → y1 →* y` and `x → z1 →* z` join at some `w1`
    by local confluence, then `y1`'s and `z1`'s own (smaller-measure)
    confluence bring `y`/`z` and `w1` together at `w2`/`w3`, and `w1`'s own
    confluence (measure strictly below `y1`'s, hence below `x`'s) brings
    `w2`/`w3` together at the final join `w4`. -/
theorem confluence {α : Type} (R : α → α → Prop) (measure : α → Nat)
    (hdec : ∀ x y, R x y → measure y < measure x)
    (hlocal : ∀ {x y z}, R x y → R x z → ∃ w, RTC R y w ∧ RTC R z w) :
    ∀ {x y z}, RTC R x y → RTC R x z → ∃ w, RTC R y w ∧ RTC R z w := by
  have hdec' : ∀ x y, R x y → measure y ≤ measure x := fun x y h => Nat.le_of_lt (hdec x y h)
  suffices H : ∀ m x, measure x = m → ∀ y z, RTC R x y → RTC R x z → ∃ w, RTC R y w ∧ RTC R z w by
    intro x y z hxy hxz
    exact H (measure x) x rfl y z hxy hxz
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro x hm y z hxy hxz
    cases hxy with
    | refl => exact ⟨z, hxz, RTC.refl z⟩
    | head hxy1 hy1y =>
      rename_i y1
      cases hxz with
      | refl => exact ⟨y, RTC.refl y, RTC.head hxy1 hy1y⟩
      | head hxz1 hz1z =>
        rename_i z1
        obtain ⟨w1, hy1w1, hz1w1⟩ := hlocal hxy1 hxz1
        have hy1lt : measure y1 < m := hm ▸ hdec x y1 hxy1
        obtain ⟨w2, hyw2, hw1w2⟩ := ih (measure y1) hy1lt y1 rfl y w1 hy1y hy1w1
        have hz1lt : measure z1 < m := hm ▸ hdec x z1 hxz1
        obtain ⟨w3, hw1w3, hzw3⟩ := ih (measure z1) hz1lt z1 rfl w1 z hz1w1 hz1z
        have hw1lt : measure w1 < m :=
          Nat.lt_of_le_of_lt (RTC.measure_le measure hdec' hy1w1) hy1lt
        obtain ⟨w4, hw2w4, hw3w4⟩ := ih (measure w1) hw1lt w1 rfl w2 w3 hw1w2 hw1w3
        exact ⟨w4, RTC.trans hyw2 hw2w4, RTC.trans hzw3 hw3w4⟩

variable (comb : D → D → D)

/-- **One step of the merge rewrite system.** Replace an adjacent, positive-
    length sibling pair, anywhere in the list, by their single merged peak
    — positive length is what makes a shared block unable to be *both*
    halves of two available redexes (`sibling_not_both`), the fact
    `mergeStep_diamond` rests on. -/
def MergeStep (l l' : List (Block × D)) : Prop :=
  ∃ (pre suf : List (Block × D)) (blk1 : Block) (d1 : D) (blk2 : Block) (d2 : D),
    blk1.2 > 0 ∧ l = pre ++ (blk1, d1) :: (blk2, d2) :: suf ∧ Sibling blk1 blk2 ∧
      l' = pre ++ ((blk1.1, 2 * blk1.2), comb d1 d2) :: suf

theorem MergeStep.length_lt {l l' : List (Block × D)} (h : MergeStep comb l l') :
    l'.length < l.length := by
  obtain ⟨pre, suf, blk1, d1, blk2, d2, _, hl, _, hl'⟩ := h
  subst hl; subst hl'
  simp

/-- **The diamond property, one side of the length comparison.** Two
    distinct redexes exposed by the same list, the first's prefix no longer
    than the second's, either name the *same* pair (`mid = []`), overlap
    (`mid = [_]`, impossible by `sibling_not_both`), or are disjoint
    (`mid` has ≥ 2 elements) — in which case each of `l1`, `l2` reaches the
    same `w` by applying the *other* redex, still untouched in each. -/
theorem mergeStep_diamond_le {l l1 l2 : List (Block × D)}
    (pre1 suf1 : List (Block × D)) (blk1 : Block) (d1 : D) (blk1' : Block) (d1' : D)
    (hpos1 : blk1.2 > 0) (hl1 : l = pre1 ++ (blk1, d1) :: (blk1', d1') :: suf1)
    (hsib1 : Sibling blk1 blk1')
    (hl1' : l1 = pre1 ++ ((blk1.1, 2 * blk1.2), comb d1 d1') :: suf1)
    (pre2 suf2 : List (Block × D)) (blk2 : Block) (d2 : D) (blk2' : Block) (d2' : D)
    (hpos2 : blk2.2 > 0) (hl2 : l = pre2 ++ (blk2, d2) :: (blk2', d2') :: suf2)
    (hsib2 : Sibling blk2 blk2')
    (hl2' : l2 = pre2 ++ ((blk2.1, 2 * blk2.2), comb d2 d2') :: suf2)
    (hle : pre1.length ≤ pre2.length) :
    ∃ w, RTC (MergeStep comb) l1 w ∧ RTC (MergeStep comb) l2 w := by
  have heq : pre1 ++ (blk1, d1) :: (blk1', d1') :: suf1
      = pre2 ++ (blk2, d2) :: (blk2', d2') :: suf2 := by rw [← hl1, hl2]
  obtain ⟨mid, hmid1, hmid2⟩ := List.common_prefix_le heq hle
  rcases mid with _ | ⟨y1, _ | ⟨y2, mid'⟩⟩
  · -- mid = []: same redex
    simp only [List.nil_append] at hmid2
    injection hmid2 with e1 hmid2'
    injection hmid2' with e2 e3
    injection e1 with eb1 ed1
    injection e2 with eb1' ed1'
    have hpre2 : pre2 = pre1 := by rw [hmid1]; simp
    subst hpre2; subst eb1; subst ed1; subst eb1'; subst ed1'; subst e3
    have hl2eq1 : l2 = l1 := by rw [hl2', hl1']
    exact ⟨l1, RTC.refl l1, by rw [hl2eq1]; exact RTC.refl l1⟩
  · -- mid = [y1]: overlapping redexes, contradiction
    simp only [List.singleton_append] at hmid2
    injection hmid2 with e1 hmid2'
    injection hmid2' with e2 e3
    injection e2 with eb2 ed2
    exfalso
    apply sibling_not_both blk1 blk1' blk2' hpos1 hsib1
    rw [eb2]
    exact hsib2
  · -- mid = y1 :: y2 :: mid': disjoint redexes, join in one step each
    simp only [List.cons_append] at hmid2
    injection hmid2 with e1 hmid2'
    injection hmid2' with e2 e3
    subst e1; subst e2
    have hpre2eq : pre2 = pre1 ++ (blk1, d1) :: (blk1', d1') :: mid' := by rw [hmid1]
    refine ⟨(pre1 ++ ((blk1.1, 2 * blk1.2), comb d1 d1') :: mid') ++
      (((blk2.1, 2 * blk2.2), comb d2 d2') :: suf2), RTC.single ?_, RTC.single ?_⟩
    · refine ⟨pre1 ++ ((blk1.1, 2 * blk1.2), comb d1 d1') :: mid', suf2, blk2, d2, blk2', d2',
        hpos2, ?_, hsib2, rfl⟩
      rw [hl1', e3]; simp
    · refine ⟨pre1, mid' ++ ((blk2.1, 2 * blk2.2), comb d2 d2') :: suf2, blk1, d1, blk1', d1',
        hpos1, ?_, hsib1, ?_⟩
      · rw [hl2', hpre2eq]; simp
      · simp

/-- **The diamond property.** Two steps out of the same list always join —
    `mergeStep_diamond_le`, case-split on which redex's prefix is shorter. -/
theorem mergeStep_diamond {l l1 l2 : List (Block × D)} (h1 : MergeStep comb l l1)
    (h2 : MergeStep comb l l2) : ∃ w, RTC (MergeStep comb) l1 w ∧ RTC (MergeStep comb) l2 w := by
  obtain ⟨pre1, suf1, blk1, d1, blk1', d1', hpos1, hl1, hsib1, hl1'⟩ := h1
  obtain ⟨pre2, suf2, blk2, d2, blk2', d2', hpos2, hl2, hsib2, hl2'⟩ := h2
  rcases Nat.le_total pre1.length pre2.length with hle | hle
  · exact mergeStep_diamond_le comb pre1 suf1 blk1 d1 blk1' d1' hpos1 hl1 hsib1 hl1'
      pre2 suf2 blk2 d2 blk2' d2' hpos2 hl2 hsib2 hl2' hle
  · obtain ⟨w, hw2, hw1⟩ := mergeStep_diamond_le comb pre2 suf2 blk2 d2 blk2' d2' hpos2 hl2 hsib2
      hl2' pre1 suf1 blk1 d1 blk1' d1' hpos1 hl1 hsib1 hl1' hle
    exact ⟨w, hw1, hw2⟩

/-- **`MergeStep` is confluent.** `confluence` (Newman's Lemma) applied to
    the length measure (`MergeStep.length_lt`) and the diamond property. -/
theorem mergeStep_confluent : ∀ {l l1 l2 : List (Block × D)},
    RTC (MergeStep comb) l l1 → RTC (MergeStep comb) l l2 →
      ∃ w, RTC (MergeStep comb) l1 w ∧ RTC (MergeStep comb) l2 w :=
  confluence (MergeStep comb) List.length (fun _ _ => MergeStep.length_lt comb)
    (fun h1 h2 => mergeStep_diamond comb h1 h2)

/-! ### `merge` reaches the confluent normal form

`insertMerge_reaches`/`foldInsertMerge_reaches` show `merge`'s own
computation *is* a genuine `RTC (MergeStep comb)` reduction from the raw
concatenation; `mergeStep_irreducible` shows a normal list admits no
further step; together with `mergeStep_confluent` and context-closure
(`RTC.append_left`/`RTC.append_right`, list `++` unaffected) they give
`merge`'s associativity: both association orders reach the same
irreducible normal form from `x ++ y ++ z`. -/

theorem MergeStep.append_right {l l' : List (Block × D)} (h : MergeStep comb l l')
    (suf : List (Block × D)) : MergeStep comb (l ++ suf) (l' ++ suf) := by
  obtain ⟨pre0, suf0, blk1, d1, blk2, d2, hpos, hl, hsib, hl'⟩ := h
  refine ⟨pre0, suf0 ++ suf, blk1, d1, blk2, d2, hpos, ?_, hsib, ?_⟩
  · rw [hl]; simp
  · rw [hl']; simp

theorem RTC.append_right {l l' : List (Block × D)} (h : RTC (MergeStep comb) l l')
    (suf : List (Block × D)) : RTC (MergeStep comb) (l ++ suf) (l' ++ suf) := by
  induction h with
  | refl x => exact RTC.refl _
  | head hxy _ ih => exact RTC.head (MergeStep.append_right comb hxy suf) ih

theorem MergeStep.append_left {l l' : List (Block × D)} (h : MergeStep comb l l')
    (pre : List (Block × D)) : MergeStep comb (pre ++ l) (pre ++ l') := by
  obtain ⟨pre0, suf0, blk1, d1, blk2, d2, hpos, hl, hsib, hl'⟩ := h
  refine ⟨pre ++ pre0, suf0, blk1, d1, blk2, d2, hpos, ?_, hsib, ?_⟩
  · rw [hl]; simp
  · rw [hl']; simp

theorem RTC.append_left {l l' : List (Block × D)} (h : RTC (MergeStep comb) l l')
    (pre : List (Block × D)) : RTC (MergeStep comb) (pre ++ l) (pre ++ l') := by
  induction h with
  | refl x => exact RTC.refl _
  | head hxy _ ih => exact RTC.head (MergeStep.append_left comb hxy pre) ih

/-- **A single insertion is an `RTC` reduction.** Either it pushes (no
    step) or it merges — exactly one `MergeStep`, exposing the stack's own
    top and the new item as the redex, then no more (the merged block is
    the whole result). -/
theorem insertMerge_reaches (s : List (Block × D)) (hspos : ∀ blk ∈ s.map Prod.fst, blk.2 > 0)
    (item : Block × D) :
    RTC (MergeStep comb) (s.reverse ++ [item]) (insertMerge comb s item).reverse := by
  induction s generalizing item with
  | nil => exact RTC.refl _
  | cons hd rest ih =>
    obtain ⟨blk0, d0⟩ := hd
    have hpos0 : blk0.2 > 0 := hspos blk0 (by simp)
    have hspos' : ∀ blk ∈ rest.map Prod.fst, blk.2 > 0 :=
      fun blk hblk => hspos blk (List.mem_cons_of_mem _ hblk)
    by_cases hsib : Sibling blk0 item.1
    · have hstep : insertMerge comb ((blk0, d0) :: rest) item
          = insertMerge comb rest ((blk0.1, 2 * blk0.2), comb d0 item.2) := by
        show (if Sibling blk0 item.1 then _ else _) = _
        rw [if_pos hsib]
      rw [hstep]
      have hms : MergeStep comb (rest.reverse ++ (blk0, d0) :: [item])
          (rest.reverse ++ ((blk0.1, 2 * blk0.2), comb d0 item.2) :: []) := by
        refine ⟨rest.reverse, [], blk0, d0, item.1, item.2, hpos0, ?_, hsib, ?_⟩
        · simp
        · obtain ⟨ib, id⟩ := item; simp
      have hlist : (((blk0, d0) :: rest : List (Block × D)).reverse ++ [item])
          = rest.reverse ++ (blk0, d0) :: [item] := by simp
      rw [hlist]
      refine RTC.head hms ?_
      have := ih hspos' (item := ((blk0.1, 2 * blk0.2), comb d0 item.2))
      simpa using this
    · have hstep : insertMerge comb ((blk0, d0) :: rest) item = item :: (blk0, d0) :: rest := by
        show (if Sibling blk0 item.1 then _ else _) = _
        rw [if_neg hsib]
      rw [hstep]
      have hrev : (item :: (blk0, d0) :: rest : List (Block × D)).reverse
          = ((blk0, d0) :: rest : List (Block × D)).reverse ++ [item] := by simp
      rw [hrev]
      exact RTC.refl _

/-- **The fold-level reduction.** Inserting a list of positive peaks into a
    normal stack is a genuine `RTC (MergeStep comb)` reduction from the raw
    concatenation. -/
theorem foldInsertMerge_reaches :
    ∀ (l2 s : List (Block × D)), Normal s.reverse → (∀ blk ∈ l2.map Prod.fst, blk.2 > 0) →
      RTC (MergeStep comb) (s.reverse ++ l2) (l2.foldl (insertMerge comb) s).reverse
  | [], s, _, _ => by simpa using RTC.refl (s.reverse)
  | (blk, d) :: tl, s, hs, hpos => by
      have hsposb : ∀ blk ∈ s.map Prod.fst, blk.2 > 0 := by
        intro blk' hblk'
        exact hs.1 blk' (by rw [List.map_reverse, List.mem_reverse]; exact hblk')
      have hstep1 := insertMerge_reaches comb s hsposb (blk, d)
      have hstep1' : RTC (MergeStep comb) (s.reverse ++ [(blk, d)] ++ tl)
          ((insertMerge comb s (blk, d)).reverse ++ tl) := by
        simpa using RTC.append_right comb hstep1 tl
      have hs2 := insertMerge_normal comb s (blk, d) hs (hpos blk (by simp))
      have hstep2 := foldInsertMerge_reaches tl (insertMerge comb s (blk, d)) hs2
        (fun blk' h => hpos blk' (by simp only [List.map_cons]; exact List.mem_cons_of_mem _ h))
      have hchain := RTC.trans hstep1' hstep2
      have hlisteq : s.reverse ++ [(blk, d)] ++ tl = s.reverse ++ ((blk, d) :: tl) := by simp
      rw [hlisteq] at hchain
      simpa [List.foldl_cons] using hchain

/-- **`merge` reaches from the raw concatenation.** -/
theorem merge_reaches {l l' : List (Block × D)} (h : Normal l) (h' : Normal l') :
    RTC (MergeStep comb) (l ++ l') (merge comb l l') := by
  have := foldInsertMerge_reaches comb l' l.reverse (by rw [List.reverse_reverse]; exact h) h'.1
  simpa using this

/-- **A `MergeStep` never applies to a sibling-free list.** `NoAdjacentSiblings`
    rules out the exposed redex at *every* position (`NoAdjacentSiblings_adjacent_pair`). -/
theorem mergeStep_irreducible {l : List (Block × D)} (h : NoAdjacentSiblings (l.map Prod.fst)) :
    ∀ w, ¬ MergeStep comb l w := by
  rintro w ⟨pre, suf, blk1, d1, blk2, d2, _, hl, hsib, _⟩
  have hmap : l.map Prod.fst = pre.map Prod.fst ++ blk1 :: blk2 :: suf.map Prod.fst := by
    rw [hl]; simp
  rw [hmap] at h
  exact NoAdjacentSiblings_adjacent_pair (pre.map Prod.fst) blk1 blk2 (suf.map Prod.fst) h hsib

/-- **`RTC` from an irreducible list only reaches itself.** -/
theorem RTC_irreducible_eq {l w : List (Block × D)}
    (hirr : ∀ w, ¬ MergeStep comb l w) (h : RTC (MergeStep comb) l w) : w = l := by
  cases h with
  | refl => rfl
  | head hstep _ => exact absurd hstep (hirr _)

/-- **`merge` is associative on normal lists.** Both association orders
    reach a normal, hence irreducible, list from the same concatenation
    `x ++ y ++ z` (`merge_reaches`, with context closure on one side), so
    `mergeStep_confluent` forces them equal. -/
theorem merge_assoc {x y z : List (Block × D)} (hx : Normal x) (hy : Normal y) (hz : Normal z) :
    merge comb (merge comb x y) z = merge comb x (merge comb y z) := by
  have hxy := merge_normal comb hx hy
  have hyz := merge_normal comb hy hz
  have hleft : RTC (MergeStep comb) (x ++ y ++ z) (merge comb (merge comb x y) z) :=
    RTC.trans (RTC.append_right comb (merge_reaches comb hx hy) z) (merge_reaches comb hxy hz)
  have hright : RTC (MergeStep comb) (x ++ y ++ z) (merge comb x (merge comb y z)) := by
    have := RTC.trans (RTC.append_left comb (merge_reaches comb hy hz) x)
      (merge_reaches comb hx hyz)
    simpa [List.append_assoc] using this
  obtain ⟨w, hw1, hw2⟩ := mergeStep_confluent comb hleft hright
  have he1 := RTC_irreducible_eq comb (mergeStep_irreducible comb (merge_normal comb hxy hz).2) hw1
  have he2 := RTC_irreducible_eq comb (mergeStep_irreducible comb (merge_normal comb hx hyz).2) hw2
  rw [← he1, he2]

/-! ## The monoid, and the fold

The carrier is the normal peak lists (`Peaks`), the unit the empty list. An
entry `e` at index `i` is the one-peak list `[((i, 1), leafOf e)]`
(`compactMeasure`), and every window folds to its compact range
(`compactFold_valid`). -/

/-- Peak lists in normal form, digests of type `D`. -/
abbrev Peaks (D : Type) := {l : List (Block × D) // Normal l}

/-- **The compact range's monoid.** Normal peak lists under `merge`, with the
    empty list its unit; the identity laws are `foldl_insertMerge_self` and
    the empty fold, associativity is `merge_assoc`. -/
def compactMonoid (comb : D → D → D) : FoldMonoid (Peaks D) where
  op x y := ⟨merge comb x.1 y.1, merge_normal comb x.2 y.2⟩
  e := ⟨[], fun _ h => by simp at h, trivial⟩
  assoc x y z := Subtype.ext (merge_assoc comb x.2 y.2 z.2)
  id_left y := Subtype.ext (by
    show (y.1.foldl (insertMerge comb) ([] : List (Block × D)).reverse).reverse = y.1
    rw [List.reverse_nil, foldl_insertMerge_self comb y.1 y.2.2, List.reverse_reverse])
  id_right x := Subtype.ext (by
    show (([] : List (Block × D)).foldl (insertMerge comb) x.1.reverse).reverse = x.1
    rw [List.foldl_nil, List.reverse_reverse])

/-- One peak of size one at `i` is the compact range of `[i, i + 1)`. -/
theorem ValidCompact.single (i : Nat) (d : D) : ValidCompact [((i, 1), d)] i (i + 1) := by
  have hcons : Consecutive (([((i, 1), d)] : List (Block × D)).map Prod.fst) i := ⟨rfl, trivial⟩
  have hsum : ((([((i, 1), d)] : List (Block × D)).map Prod.fst).map Prod.snd).sum
      = (i + 1) - i := by simp
  have hpos : ∀ blk ∈ (([((i, 1), d)] : List (Block × D)).map Prod.fst), blk.2 > 0 := by
    intro blk hblk; simp at hblk; subst hblk; omega
  have halign : ∀ blk ∈ (([((i, 1), d)] : List (Block × D)).map Prod.fst), Aligned blk := by
    intro blk hblk; simp at hblk; subst hblk; exact Or.inr ⟨0, i, by simp⟩
  exact ⟨Nat.le_succ i, hcons, hsum, hpos, halign, trivial⟩

/-- The measure placing an entry's digest at its own index, as one peak of
    size one. It reads the index: that is what the compact range needs and a
    fold over raw entries cannot supply (`peak_count_not_flat`). -/
def compactMeasure (leafOf : Entry → D) : Entry × Nat → Peaks D :=
  fun p => ⟨[((p.2, 1), leafOf p.1)], (ValidCompact.single p.2 (leafOf p.1)).normal⟩

theorem compactFold_valid_aux (leafOf : Entry → D) (w : Record Entry) (a : Nat) :
    ∀ n, a + n ≤ w.length →
      ValidCompact (indexedFold (compactMonoid comb) (compactMeasure leafOf) w a (a + n)).1 a (a + n)
  | 0, _ => by
      show ValidCompact (indexedFold (compactMonoid comb) (compactMeasure leafOf) w a a).1 a a
      rw [indexedFold_self]
      exact ValidCompact.nil a
  | n + 1, hb => by
      show ValidCompact (indexedFold (compactMonoid comb) (compactMeasure leafOf) w a (a + n + 1)).1
        a (a + n + 1)
      rw [indexedFold_succ _ _ w (Nat.le_add_right a n) (by omega)]
      exact ValidCompact.merge comb (compactFold_valid_aux leafOf w a n (by omega))
        (ValidCompact.single (a + n) _)

/-- **Every window folds to its compact range.** -/
theorem compactFold_valid (leafOf : Entry → D) (w : Record Entry) {a b : Nat} (hab : a ≤ b)
    (hb : b ≤ w.length) :
    ValidCompact (indexedFold (compactMonoid comb) (compactMeasure leafOf) w a b).1 a b := by
  obtain ⟨n, rfl⟩ := Nat.le.dest hab
  exact compactFold_valid_aux comb leafOf w a n hb

/-! ### Why a compact summary reads positions: translation invariance

A fold over a monoid of raw entries gives two windows holding the same
entries the same summary, wherever the windows sit. The compact range does
not: its peaks are the aligned dyadic blocks tiling the window's absolute
positions. The windows `[0, 2)` and `[1, 3)` of `[false, false, false]` hold
the same two entries, but the first is one aligned block of size two, one
peak, and the second starts at an odd position, two peaks of size one. So no
monoid, measure and finalizer over raw entries yields even the number of
peaks of a window's compact range (`peak_count_not_flat`), whatever operation
merges them. That is why entries carry their index. -/

/-- `[0, 2)` of `[false, false, false]` is one aligned block: one peak. -/
theorem compact_peaks_0_2 :
    (indexedFold (compactMonoid Bool.xor) (compactMeasure id) ([false, false, false] : Record Bool)
      0 2).1.length = 1 := by
  decide +kernel

/-- `[1, 3)` of `[false, false, false]` starts at an odd position: two peaks. -/
theorem compact_peaks_1_3 :
    (indexedFold (compactMonoid Bool.xor) (compactMeasure id) ([false, false, false] : Record Bool)
      1 3).1.length = 2 := by
  decide +kernel

/-- **No fold over raw entries determines the compact range's peak count.**
    There is no monoid `Γm`, measure `μ` on raw entries, and finalizer `f`
    whose fold over a window's entries gives the number of peaks of that
    window's compact range: `[0, 2)` and `[1, 3)` of `[false, false, false]`
    hold the same entries and have one peak and two. -/
theorem peak_count_not_flat :
    ¬ ∃ (M : Type) (Γm : Log.FoldMonoid M) (μ : Bool → M) (f : M → Nat),
        ∀ (w : Record Bool) (a b : Nat) (_hab : a ≤ b) (_hb : b ≤ w.length),
          f (Log.foldAll Γm μ (slice w a b)) =
            (indexedFold (compactMonoid Bool.xor) (compactMeasure id) w a b).1.length := by
  rintro ⟨M, Γm, μ, f, h⟩
  have h1 := h [false, false, false] 0 2 (by decide) (by decide)
  have h2 := h [false, false, false] 1 3 (by decide) (by decide)
  rw [compact_peaks_0_2] at h1
  rw [compact_peaks_1_3] at h2
  have hs : slice ([false, false, false] : Record Bool) 0 2 = slice [false, false, false] 1 3 := by
    decide
  rw [hs] at h1
  omega

/-! ## The compact range's size bound

`ValidCompact` forces a *mountain*: block sizes strictly ascend from the
window's start, meet at most one equal pair at the summit, and strictly
descend to its end. Two alignment facts drive it, both reading real offsets
(`Sibling`'s own alignment clause):
- **Descent persists.** A block smaller than its predecessor starts at a
  multiple of *twice* its own size (the predecessor's offset and size are
  both multiples of it), and a block so placed is the *left* child of a
  dyadic node — its successor cannot equal it (`NoAdjacentSiblings`) and
  cannot exceed it (the successor's alignment would then divide the block's
  own size), so it is smaller (`next_smaller_of_even`).
- **An equal pair descends.** Two adjacent equal blocks that are *not*
  siblings have an odd left offset (in units of their size), so the right
  one is even-aligned and the same argument applies.

So the sizes after the first descent are a strictly decreasing run of
powers of two, of length at most the leading block's exponent plus one
(`desc_two_pow_le`); the ascent contributes at most one block per exponent
below the summit. `compact_count_aux` carries the leading block's exponent `i` as a
credit — `length + i ≤ 2 · log₂(width) + 1` — which is exactly what makes
the ascending step close under `log2_mono` alone.

**The bound is `2 · Nat.log2 (b - a) + 1`, the `+1`-form
`Log.Window.greedyAux_length_bound` proves for the greedy cover**
(`binaryCover.count` pads it to `+ 2`). It is NOT the prefix form
`Nat.log2 (b - a) + 1`: `compact_count_not_prefix_form` exhibits `[1, 15)`
with six peaks against `Nat.log2 14 + 1 = 4`. The prefix form does hold at
`a = 0` (`ValidCompact.prefix_length_le`, matching `binaryCover_prefix_bound`),
because a block at offset `0` is even-aligned and the whole range descends.
The true maximum for `b - a ≥ 2` is `2 · Nat.log2 (b - a)` (attained by
`[1, 2^k - 1)`), one below what is proved here; closing that unit needs a
finer credit than the head exponent and is not attempted. -/

/-- Sizes strictly decrease along adjacent blocks. -/
def SizesDesc : List Block → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => y.2 < x.2 ∧ SizesDesc (y :: rest)

/-- A positive `Aligned` block's size is a power of two. -/
theorem Aligned.size_two_pow {blk : Block} (h : Aligned blk) (hpos : blk.2 > 0) :
    ∃ j, blk.2 = 2 ^ j := by
  rcases h with h0 | ⟨j, _, heq⟩
  · omega
  · exact ⟨j, congrArg Prod.snd heq⟩

/-- A positive `Aligned` block's size divides its offset. -/
theorem Aligned.size_dvd_offset {blk : Block} (h : Aligned blk) (hpos : blk.2 > 0) :
    blk.2 ∣ blk.1 := by
  rcases h with h0 | ⟨j, k, heq⟩
  · omega
  · rw [congrArg Prod.fst heq, congrArg Prod.snd heq]
    exact Nat.dvd_mul_left _ _

/-- A smaller power of two, doubled, still divides a larger one. -/
theorem two_mul_two_pow_dvd {i j : Nat} (h : 2 ^ i < 2 ^ j) : 2 * 2 ^ i ∣ 2 ^ j := by
  have hij : i < j := (Nat.pow_lt_pow_iff_right (by decide)).mp h
  have : 2 ^ (i + 1) ∣ 2 ^ j := Nat.pow_dvd_pow 2 hij
  rwa [Nat.pow_succ, Nat.mul_comm] at this

/-- **A left child's successor is smaller.** A positive aligned block `y`
    whose offset is a multiple of twice its size, followed consecutively by
    a positive aligned block `z` that is not its sibling, is strictly larger
    than `z`: equality would make them siblings, and a larger `z` would be
    aligned to a multiple of `2 · y.2` that also divides `y.1`, forcing
    `2 · y.2 ∣ y.2`. -/
theorem next_smaller_of_even {y z : Block} (hy : Aligned y) (hypos : y.2 > 0) (hz : Aligned z)
    (hzpos : z.2 > 0) (hadj : z.1 = y.1 + y.2) (heven : 2 * y.2 ∣ y.1) (hns : ¬ Sibling y z) :
    z.2 < y.2 := by
  rcases (show z.2 < y.2 ∨ z.2 = y.2 ∨ y.2 < z.2 by omega) with hlt | heq | hgt
  · exact hlt
  · exact absurd ⟨heq.symm, hadj, Nat.mod_eq_zero_of_dvd heven⟩ hns
  · exfalso
    obtain ⟨jy, hjy⟩ := Aligned.size_two_pow hy hypos
    obtain ⟨jz, hjz⟩ := Aligned.size_two_pow hz hzpos
    have hdvd : 2 * y.2 ∣ z.2 := by
      rw [hjy, hjz]; exact two_mul_two_pow_dvd (by rw [← hjy, ← hjz]; exact hgt)
    have h1 : 2 * y.2 ∣ z.1 := Nat.dvd_trans hdvd (Aligned.size_dvd_offset hz hzpos)
    rw [hadj] at h1
    have h2 : 2 * y.2 ∣ y.2 := (Nat.dvd_add_right heven).mp h1
    have := Nat.le_of_dvd hypos h2
    omega

/-- **Descent persists.** A block smaller than its aligned predecessor sits
    at a multiple of twice its own size. -/
theorem even_of_smaller {x y : Block} (hx : Aligned x) (hxpos : x.2 > 0) (hy : Aligned y)
    (hypos : y.2 > 0) (hadj : y.1 = x.1 + x.2) (hlt : y.2 < x.2) : 2 * y.2 ∣ y.1 := by
  obtain ⟨jx, hjx⟩ := Aligned.size_two_pow hx hxpos
  obtain ⟨jy, hjy⟩ := Aligned.size_two_pow hy hypos
  have hdvd : 2 * y.2 ∣ x.2 := by
    rw [hjy, hjx]; exact two_mul_two_pow_dvd (by rw [← hjy, ← hjx]; exact hlt)
  rw [hadj]
  exact Nat.dvd_add (Nat.dvd_trans hdvd (Aligned.size_dvd_offset hx hxpos)) hdvd

/-- **An equal non-sibling pair descends.** Two adjacent equal-size aligned
    blocks that are not siblings have an odd left offset in units of their
    size, so the right one sits at a multiple of twice its size. -/
theorem even_of_equal_not_sibling {x y : Block} (hx : Aligned x) (hxpos : x.2 > 0)
    (hadj : y.1 = x.1 + x.2) (heq : y.2 = x.2) (hns : ¬ Sibling x y) : 2 * y.2 ∣ y.1 := by
  obtain ⟨q, hq⟩ := Aligned.size_dvd_offset hx hxpos
  have hnot : x.1 % (2 * x.2) ≠ 0 := fun h => hns ⟨heq.symm, hadj, h⟩
  have hmod : x.1 % (2 * x.2) = x.2 * (q % 2) := by
    rw [hq, Nat.mul_comm 2 x.2, Nat.mul_mod_mul_left]
  have hodd : q % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one q with h | h
    · exact absurd (by rw [hmod, h, Nat.mul_zero]) hnot
    · exact h
  have hy1 : y.1 = x.2 * (q + 1) := by rw [hadj, hq, Nat.mul_add, Nat.mul_one]
  have h2 : 2 ∣ q + 1 := Nat.dvd_of_mod_eq_zero (by omega)
  rw [hy1, heq, Nat.mul_comm 2 x.2]
  exact Nat.mul_dvd_mul_left x.2 h2

/-- The tail of a compact range whose head is even-aligned strictly
    descends — `next_smaller_of_even` at every step, each step re-supplying
    `even_of_smaller` for the next. -/
theorem sizesDesc_of_even :
    ∀ (l : List Block) (y : Block) (a : Nat), Consecutive (y :: l) a →
      (∀ blk ∈ y :: l, blk.2 > 0) → (∀ blk ∈ y :: l, Aligned blk) →
      NoAdjacentSiblings (y :: l) → 2 * y.2 ∣ y.1 → SizesDesc (y :: l)
  | [], _, _, _, _, _, _, _ => trivial
  | z :: l', y, a, hcons, hpos, halign, hns, heven => by
      have hypos := hpos y (by simp)
      have hzpos := hpos z (by simp)
      have hyal := halign y (by simp)
      have hzal := halign z (by simp)
      have hadj : z.1 = y.1 + y.2 := by
        obtain ⟨h1, h2, _⟩ := hcons
        omega
      have hlt := next_smaller_of_even hyal hypos hzal hzpos hadj heven hns.1
      refine ⟨hlt, sizesDesc_of_even l' z (a + y.2) hcons.2 ?_ ?_ hns.2
        (even_of_smaller hyal hypos hzal hzpos hadj hlt)⟩
      · intro blk hblk; exact hpos blk (List.mem_cons_of_mem _ hblk)
      · intro blk hblk; exact halign blk (List.mem_cons_of_mem _ hblk)

/-- A strictly descending run of positive powers of two, `l` long past its
    head `x`, has `2 ^ l.length ≤ x.2`: each step at least halves. -/
theorem desc_two_pow_le :
    ∀ (l : List Block) (x : Block), SizesDesc (x :: l) →
      (∀ blk ∈ x :: l, blk.2 > 0) → (∀ blk ∈ x :: l, Aligned blk) → 2 ^ l.length ≤ x.2
  | [], x, _, hpos, _ => hpos x (by simp)
  | y :: l', x, hdesc, hpos, halign => by
      obtain ⟨hlt, hdesc'⟩ := hdesc
      have hpos' : ∀ blk ∈ y :: l', blk.2 > 0 := fun blk h => hpos blk (List.mem_cons_of_mem _ h)
      have halign' : ∀ blk ∈ y :: l', Aligned blk := fun blk h => halign blk (List.mem_cons_of_mem _ h)
      have ih := desc_two_pow_le l' y hdesc' hpos' halign'
      obtain ⟨jx, hjx⟩ := Aligned.size_two_pow (halign x (by simp)) (hpos x (by simp))
      obtain ⟨jy, hjy⟩ := Aligned.size_two_pow (halign y (by simp)) (hpos y (by simp))
      have hdvd : 2 * y.2 ∣ x.2 := by
        rw [hjy, hjx]; exact two_mul_two_pow_dvd (by rw [← hjy, ← hjx]; exact hlt)
      have hle : 2 * y.2 ≤ x.2 := Nat.le_of_dvd (hpos x (by simp)) hdvd
      show 2 ^ (l'.length + 1) ≤ x.2
      rw [Nat.pow_succ]
      omega

/-- **The count, with the leading block's exponent as credit.** For a compact range
    headed by a block of size `2 ^ i`, `length + i ≤ 2 · log₂(width) + 1`.
    Three cases on the second block: smaller (the whole range descends,
    `desc_two_pow_le` caps the tail at `i`, and `2 ^ i ≤ width` gives
    `i ≤ log₂ width`); equal (the tail past the pair descends and the width
    is at least `2 ^ (i + 1)`); larger (its exponent exceeds `i`, and the
    induction hypothesis on the tail, read under `log2_mono`, already pays
    for the extra block). -/
theorem compact_count_aux :
    ∀ (l : List Block) (x : Block) (a i : Nat), Consecutive (x :: l) a →
      (∀ blk ∈ x :: l, blk.2 > 0) → (∀ blk ∈ x :: l, Aligned blk) →
      NoAdjacentSiblings (x :: l) → x.2 = 2 ^ i →
      (x :: l).length + i ≤ 2 * Nat.log2 (((x :: l).map Prod.snd).sum) + 1
  | [], x, _, i, _, _, _, _, hx => by
      simp only [List.length_singleton, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Nat.add_zero, hx, Nat.log2_two_pow]
      omega
  | y :: l', x, a, i, hcons, hpos, halign, hns, hx => by
      have hxpos := hpos x (by simp)
      have hypos := hpos y (by simp)
      have hxal := halign x (by simp)
      have hyal := halign y (by simp)
      have hadj : y.1 = x.1 + x.2 := by
        obtain ⟨h1, h2, _⟩ := hcons
        omega
      have hpos' : ∀ blk ∈ y :: l', blk.2 > 0 := fun blk h => hpos blk (List.mem_cons_of_mem _ h)
      have halign' : ∀ blk ∈ y :: l', Aligned blk :=
        fun blk h => halign blk (List.mem_cons_of_mem _ h)
      have hsum : ((x :: y :: l').map Prod.snd).sum = x.2 + ((y :: l').map Prod.snd).sum := by
        simp
      have hsumpos : ((x :: y :: l').map Prod.snd).sum ≠ 0 := by rw [hsum]; omega
      rcases (show y.2 < x.2 ∨ y.2 = x.2 ∨ x.2 < y.2 by omega) with hlt | heq | hgt
      · have heven := even_of_smaller hxal hxpos hyal hypos hadj hlt
        have hdesc : SizesDesc (x :: y :: l') :=
          ⟨hlt, sizesDesc_of_even l' y (a + x.2) hcons.2 hpos' halign' hns.2 heven⟩
        have hpow := desc_two_pow_le (y :: l') x hdesc hpos halign
        rw [hx] at hpow
        have hlen : (y :: l').length ≤ i := (Nat.pow_le_pow_iff_right (by decide)).mp hpow
        have hi : i ≤ Nat.log2 (((x :: y :: l').map Prod.snd).sum) :=
          (Nat.le_log2 hsumpos).mpr (by rw [hsum, ← hx]; omega)
        simp only [List.length_cons] at hlen ⊢
        omega
      · have heven := even_of_equal_not_sibling hxal hxpos hadj heq hns.1
        have hdesc : SizesDesc (y :: l') :=
          sizesDesc_of_even l' y (a + x.2) hcons.2 hpos' halign' hns.2 heven
        have hpow := desc_two_pow_le l' y hdesc hpos' halign'
        rw [heq, hx] at hpow
        have hlen : l'.length ≤ i := (Nat.pow_le_pow_iff_right (by decide)).mp hpow
        have hi : i + 1 ≤ Nat.log2 (((x :: y :: l').map Prod.snd).sum) :=
          (Nat.le_log2 hsumpos).mpr (by
            have hsum2 : ((y :: l').map Prod.snd).sum = y.2 + (l'.map Prod.snd).sum := by simp
            rw [hsum, hsum2, heq, hx, Nat.pow_succ]
            omega)
        simp only [List.length_cons]
        omega
      · obtain ⟨i', hi'⟩ := Aligned.size_two_pow hyal hypos
        have hii' : i < i' :=
          (Nat.pow_lt_pow_iff_right (a := 2) (by decide)).mp
            (show 2 ^ i < 2 ^ i' by rw [← hx, ← hi']; exact hgt)
        have ih := compact_count_aux l' y (a + x.2) i' hcons.2 hpos' halign' hns.2 hi'
        have hmono := Log.Window.log2_mono (n := ((y :: l').map Prod.snd).sum)
          (n' := ((x :: y :: l').map Prod.snd).sum) (by rw [hsum]; omega)
        simp only [List.length_cons] at ih ⊢
        omega

/-- **The compact range's peak count, `2 · log₂(b - a) + 1`** — the bound
    `Log.Window.greedyAux_length_bound` proves for the greedy cover,
    read side by side. -/
theorem ValidCompact.length_le {l : List (Block × D)} {a b : Nat} (h : ValidCompact l a b) :
    l.length ≤ 2 * Nat.log2 (b - a) + 1 := by
  obtain ⟨_, hcons, hsum, hpos, halign, hns⟩ := h
  have hlen : l.length = (l.map Prod.fst).length := by simp
  cases hl : l.map Prod.fst with
  | nil => rw [hl] at hlen; simp only [List.length_nil] at hlen; omega
  | cons x rest =>
    rw [hl] at hcons hsum hpos halign hns hlen
    obtain ⟨i, hi⟩ := Aligned.size_two_pow (halign x (by simp)) (hpos x (by simp))
    have := compact_count_aux rest x a i hcons hpos halign hns hi
    rw [hsum] at this
    omega

/-- **The prefix form, at `a = 0`: `log₂ b + 1`**, matching
    `Log.Window.binaryCover_prefix_bound`. A block at offset `0` is
    even-aligned, so the whole range descends from its head. -/
theorem ValidCompact.prefix_length_le {l : List (Block × D)} {b : Nat} (h : ValidCompact l 0 b) :
    l.length ≤ Nat.log2 b + 1 := by
  obtain ⟨_, hcons, hsum, hpos, halign, hns⟩ := h
  have hlen : l.length = (l.map Prod.fst).length := by simp
  cases hl : l.map Prod.fst with
  | nil => rw [hl] at hlen; simp only [List.length_nil] at hlen; omega
  | cons y rest =>
    rw [hl] at hcons hsum hpos halign hns hlen
    have heven : 2 * y.2 ∣ y.1 := by rw [hcons.1]; exact Nat.dvd_zero _
    have hpow := desc_two_pow_le rest y (sizesDesc_of_even rest y 0 hcons hpos halign hns heven)
      hpos halign
    have hsum' : b - 0 = y.2 + (rest.map Prod.snd).sum := by rw [← hsum]; simp
    have hb0 : b ≠ 0 := by have := hpos y (by simp); omega
    have : rest.length ≤ Nat.log2 b := (Nat.le_log2 hb0).mpr (by omega)
    simp only [List.length_cons] at hlen
    omega

/-- **The prefix form fails for arbitrary windows.** `[1, 15)`'s compact
    range — `1, 2, 4` ascending, `4, 2, 1` descending — has six peaks, and
    `Nat.log2 14 + 1 = 4`. So `log₂(b - a) + 1` is the *prefix* bound only;
    the general bound is genuinely `2 · log₂(b - a)`-shaped. -/
theorem compact_count_not_prefix_form :
    ∃ l : List (Block × Unit), ValidCompact l 1 15 ∧ l.length = 6 ∧ Nat.log2 (15 - 1) + 1 < 6 := by
  have hlog : Nat.log2 (15 - 1) = 3 := (Nat.log2_eq_iff (by decide)).mpr ⟨by decide, by decide⟩
  refine ⟨[((1, 1), ()), ((2, 2), ()), ((4, 4), ()), ((8, 4), ()), ((12, 2), ()), ((14, 1), ())],
    ⟨by decide, ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩, by decide, by decide, ?_, ?_⟩, rfl,
    by omega⟩
  · intro blk hblk
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hblk
    rcases hblk with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr ⟨0, 1, by decide⟩
    · exact Or.inr ⟨1, 1, by decide⟩
    · exact Or.inr ⟨2, 1, by decide⟩
    · exact Or.inr ⟨2, 2, by decide⟩
    · exact Or.inr ⟨1, 6, by decide⟩
    · exact Or.inr ⟨0, 14, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide, trivial⟩

/-! ## Block-list uniqueness

`ValidCompact` is a canonical decomposition, not merely *a* valid one: no
two lists satisfy it for the same `[a, b)` unless they agree block-for-
block. The argument turns on one fact about the head: a compact range's
first block's size is forced, `Aligned`/divisibility ruling out anything
larger and `NoAdjacentSiblings`, read through `sizesDesc_of_even`, ruling
out anything smaller — a smaller head would force the *whole* range into a
strictly descending run of sizes, and `sizesDesc_sum_lt` (below, mirroring
`desc_two_pow_le`'s own induction) bounds that run's total width under
twice the head, short of the other list's own (necessarily larger) head
alone. Symmetric in the two lists, so neither head can be the smaller;
equal, the tails recurse on a strictly smaller span (`b - a` itself, the
well-founded measure). -/

/-- **A strictly descending run of positive powers of two sums to less than
    twice its own head.** Mirrors `desc_two_pow_le`'s own induction: each
    step at least halves (the same divisibility fact), so the tail's own
    sum is bounded by the size of the head, and adding the head keeps the
    total under twice it. -/
theorem sizesDesc_sum_lt :
    ∀ (l : List Block) (x : Block), SizesDesc (x :: l) →
      (∀ blk ∈ x :: l, blk.2 > 0) → (∀ blk ∈ x :: l, Aligned blk) →
      ((x :: l).map Prod.snd).sum < 2 * x.2
  | [], x, _, hpos, _ => by
      have hxpos := hpos x (by simp)
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      omega
  | y :: l', x, hdesc, hpos, halign => by
      obtain ⟨hlt, hdesc'⟩ := hdesc
      have hpos' : ∀ blk ∈ y :: l', blk.2 > 0 := fun blk h => hpos blk (List.mem_cons_of_mem _ h)
      have halign' : ∀ blk ∈ y :: l', Aligned blk := fun blk h => halign blk (List.mem_cons_of_mem _ h)
      have ih := sizesDesc_sum_lt l' y hdesc' hpos' halign'
      obtain ⟨jx, hjx⟩ := Aligned.size_two_pow (halign x (by simp)) (hpos x (by simp))
      obtain ⟨jy, hjy⟩ := Aligned.size_two_pow (halign y (by simp)) (hpos y (by simp))
      have hpow : (2 : Nat) ^ jy < 2 ^ jx := by rw [← hjy, ← hjx]; exact hlt
      have hdvd : 2 * y.2 ∣ x.2 := by rw [hjy, hjx]; exact two_mul_two_pow_dvd hpow
      have hle : 2 * y.2 ≤ x.2 := Nat.le_of_dvd (hpos x (by simp)) hdvd
      have hsum : ((x :: y :: l').map Prod.snd).sum = x.2 + ((y :: l').map Prod.snd).sum := by
        simp
      rw [hsum]
      omega

/-- **A smaller head is impossible.** Two compact ranges of the same
    `[a, b)`: if the first's head block is strictly smaller than the
    second's, `Aligned` puts the first's own size (a power of two,
    `Aligned.size_two_pow`) as a divisor of the second's (`two_mul_two_pow_dvd`
    on the exponents), which divides the shared offset `a`
    (`Aligned.size_dvd_offset` on the second) — so the first's own head sits
    at a multiple of *twice* its size, and `sizesDesc_of_even` forces the
    whole first range's sizes to strictly descend from there.
    `sizesDesc_sum_lt` then bounds the first range's own total width under
    `2 * blk1.2 ≤ blk2.2 ≤ b - a`, contradicting the first range's actual
    width `b - a`. -/
theorem ValidCompact.head_lt_false {blk1 blk2 : Block} {d1 d2 : D} {tl1 tl2 : List (Block × D)}
    {a b : Nat} (h₁ : ValidCompact ((blk1, d1) :: tl1) a b)
    (h₂ : ValidCompact ((blk2, d2) :: tl2) a b) (hlt : blk1.2 < blk2.2) : False := by
  obtain ⟨hoff1, hpos1, halign1, _⟩ := ValidCompact_cons_inv h₁
  obtain ⟨hoff2, hpos2, halign2, _⟩ := ValidCompact_cons_inv h₂
  obtain ⟨j1, hj1⟩ := Aligned.size_two_pow halign1 hpos1
  obtain ⟨j2, hj2⟩ := Aligned.size_two_pow halign2 hpos2
  have hpow : (2 : Nat) ^ j1 < 2 ^ j2 := by rw [← hj1, ← hj2]; exact hlt
  have hdvd12 : 2 * blk1.2 ∣ blk2.2 := by rw [hj1, hj2]; exact two_mul_two_pow_dvd hpow
  have hdvd2a : blk2.2 ∣ blk2.1 := Aligned.size_dvd_offset halign2 hpos2
  have heven1 : 2 * blk1.2 ∣ blk1.1 := by
    rw [hoff1, ← hoff2]; exact Nat.dvd_trans hdvd12 hdvd2a
  obtain ⟨_, hcons1, hsum1, hposAll1, halignAll1, hns1⟩ := h₁
  simp only [List.map_cons] at hcons1 hposAll1 halignAll1 hns1
  simp only [List.map_cons, List.sum_cons] at hsum1
  have hdesc1 : SizesDesc (blk1 :: tl1.map Prod.fst) :=
    sizesDesc_of_even (tl1.map Prod.fst) blk1 a hcons1 hposAll1 halignAll1 hns1 heven1
  have hsumlt : ((blk1 :: tl1.map Prod.fst).map Prod.snd).sum < 2 * blk1.2 :=
    sizesDesc_sum_lt (tl1.map Prod.fst) blk1 hdesc1 hposAll1 halignAll1
  simp only [List.map_cons, List.sum_cons] at hsumlt
  obtain ⟨_, _, hsum2, _, _, _⟩ := h₂
  simp only [List.map_cons, List.sum_cons] at hsum2
  have hge12 : 2 * blk1.2 ≤ blk2.2 := Nat.le_of_dvd hpos2 hdvd12
  omega

/-- **`ValidCompact` determines its own block list.** Two compact ranges of
    the same `[a, b)` share the same blocks (offsets and lengths; digests
    may still differ) — the canonical-decomposition property
    `RootInjective`'s satisfiability rests on (`Log.Consistency`):
    without it, no combiner's `bagPeaks` could ever recover a compact range
    from its bagged root, since two *different* block lists could always be
    built to bag to the same value regardless of `comb`. Strong induction on
    `b - a`: the heads agree (`head_lt_false` rules out either being
    smaller), and the tails recurse on the strictly smaller span left after
    removing the shared head. -/
theorem ValidCompact.blocks_unique {l₁ l₂ : List (Block × D)} {a b : Nat}
    (h₁ : ValidCompact l₁ a b) (h₂ : ValidCompact l₂ a b) :
    l₁.map Prod.fst = l₂.map Prod.fst := by
  have H : ∀ n : Nat, ∀ (a b : Nat) (l₁ l₂ : List (Block × D)), b - a = n →
      ValidCompact l₁ a b → ValidCompact l₂ a b → l₁.map Prod.fst = l₂.map Prod.fst := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro a b l₁ l₂ hn h₁ h₂
      cases l₁ with
      | nil =>
        cases l₂ with
        | nil => rfl
        | cons p₂ tl2 =>
          obtain ⟨blk2, d2⟩ := p₂
          exfalso
          obtain ⟨_, _, hsum1, _, _, _⟩ := h₁
          obtain ⟨_, hpos2, _, htl2⟩ := ValidCompact_cons_inv h₂
          have hle2 : a + blk2.2 ≤ b := htl2.1
          simp only [List.map_nil, List.sum_nil] at hsum1
          omega
      | cons p₁ tl1 =>
        obtain ⟨blk1, d1⟩ := p₁
        cases l₂ with
        | nil =>
          exfalso
          obtain ⟨_, _, hsum2, _, _, _⟩ := h₂
          obtain ⟨_, hpos1, _, htl1⟩ := ValidCompact_cons_inv h₁
          have hle1 : a + blk1.2 ≤ b := htl1.1
          simp only [List.map_nil, List.sum_nil] at hsum2
          omega
        | cons p₂ tl2 =>
          obtain ⟨blk2, d2⟩ := p₂
          obtain ⟨hoff1, hpos1, _, htl1⟩ := ValidCompact_cons_inv h₁
          obtain ⟨hoff2, hpos2, _, htl2⟩ := ValidCompact_cons_inv h₂
          have hsize : blk1.2 = blk2.2 := by
            rcases (show blk1.2 < blk2.2 ∨ blk1.2 = blk2.2 ∨ blk2.2 < blk1.2 by omega) with hlt | heq | hgt
            · exact (ValidCompact.head_lt_false h₁ h₂ hlt).elim
            · exact heq
            · exact (ValidCompact.head_lt_false h₂ h₁ hgt).elim
          have hle1 : a + blk1.2 ≤ b := htl1.1
          have hn' : b - (a + blk1.2) < n := by omega
          have htl2adj : ValidCompact tl2 (a + blk1.2) b := by rw [hsize]; exact htl2
          have hrec := ih (b - (a + blk1.2)) hn' (a + blk1.2) b tl1 tl2 rfl htl1 htl2adj
          have hblk1eq : blk1 = blk2 := by
            obtain ⟨o1, s1⟩ := blk1
            obtain ⟨o2, s2⟩ := blk2
            simp only [Prod.mk.injEq]
            exact ⟨hoff1.trans hoff2.symm, hsize⟩
          simp only [List.map_cons, hblk1eq, hrec]
  exact H (b - a) a b l₁ l₂ rfl h₁ h₂

end Log.CompactRange
