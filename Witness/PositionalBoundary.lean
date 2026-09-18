import Witness.Positional

/-!
# Witness.PositionalBoundary — strictness, the compact range, and the boundary theorem

Three obligations from `.ledger/state/positional-model.md` [PM11] (the "and
no more" formulation), [PM4].3 (strictness), and [PM19]/[PM20] (a genuinely
window-varying carrier of the compact-range shape), against the composer's
ruling of 2026-09-17: recombination is **definitional** in the scheme shape
below (not a hypothesis bolted onto an arbitrary verifier), and the
over-revealing condition (`NonOverRevealing`) is a **named property** of
schemes, stated and used exactly where the proof needs it, never hidden in a
side condition. The compact-range obligation is **not discharged**: "The
compact range: why 'merging with carrying' cannot be a positional monoid"
below is a mechanized counterexample, not a construction, and the module doc
there states precisely what it refutes and what it leaves open. Stage 4's
third obligation ([PM20] (2), an instance of this shape) is likewise **not
discharged**, and not for the reason [PM20] posed it: `sound_unsatisfiable`,
just after `Sound`'s own definition, shows `Sound` cannot be proved by *any*
scheme — the empty certificate accepts window `[a, a)` for every `a`, not
only `a ≤ w.length` — so `representation`/`representation_fold` (PM18),
while individually still valid, can never actually be applied. That is
found and reported, not fixed: the fix reaches into PM18's already-landed
proof and sits outside this stage's surface.

## Strictness ([PM4].3)

`.ledger/state/positional-model.md` [PM13]'s own correction to the spike
already identifies the axis that separates the positional class from the
flat one: **translation invariance**. `Witness.Positional`'s own module doc
(the "Conservativity" section) states it directly — "a list homomorphism's
window summaries are translation-invariant … its measure is the same at
every position. A local positional homomorphism may carry a different
monoid at every position **and a measure that reads the position**." The
witness below takes the *second* route: the carrier is the plainest one
available (`xorMonoid`, itself exactly `flat` of the boolean-xor
`FoldMonoid` in every field), and the positional content lives entirely in
the measure, which reads the absolute position and nothing else
(`parityMeasure`). That is enough: **"no monoid homomorphism induces it"**
is made precise as "no injective relabeling into any list-homomorphic
`h' : Record → M'` agrees with it," and `parity` fails this because two
windows holding the *same entry* at *different positions* — `[true]`'s
`[0, 1)` and `[true, true]`'s `[1, 2)` — get different summaries, while any
`ofListHom h'` (translation-invariant by construction, `positionalFold_flat`
+ `rangeFold_eq_foldAll_slice`) cannot tell them apart. Injectivity of the
relabeling is the only thing asked of a hypothetical "monoid homomorphism
induces `parity`" reading: without it, a comparison could paper over the
very distinction `parity` is built to exhibit, which would prove nothing.
This is the "smaller witness" the brief allows in place of the compact-range
carrier: it establishes the class inclusion is strict — some local
positional homomorphism is not a monoid homomorphism in disguise — without
claiming any particular real scheme (compact ranges included) lives in the
gap.

## The boundary theorem ([PM11])

The scheme shape, following the ruling: a certificate is a `Cert M` — a list
of *opened ranges*, each an offset/length block paired with its own
position-typed summary (`Σ blk : Block, M blk.1 (blk.1 + blk.2)`, the same
shape `Instance.PositionalWindow`'s own certificate entry uses) — and
acceptance (`Verify`) is defined, not hypothesized, to factor through `Γm`'s
own `op`/`e` recombining the tiling: a scheme not of this shape is the kind
`EonEalm.no_uniform_soundness_over_bool` already covers (it buys its bound
from a hardness assumption, not from recombining summaries). `recombine`
threads the tiling's target endpoint as an explicit parameter, discharged by
`omega` at each step, rather than computing it as `a + sumLen c` and casting
into place afterward (`Instance.PositionalWindow.recombine`'s own shape) —
the same content, reshaped so `recombine_append` composes by plain `op`
with no `Nat.add_assoc` transport visible in any statement.

`NonOverRevealing` is the one further, *named* hypothesis: the verifier's
decision is exactly what its summaries carry, so two summaries of the *same
window* that the finalizer cannot tell apart really are the same summary.
Under it — plus `Sound`/`Complete` (soundness and completeness against an
externally given, window-local query `q`, exactly [PM11]'s "a verifier is
any predicate of the commitment and that list; soundness holds over every
record" and the scheme's own definition of "a window query") —
`representation` extracts a genuine `Summary M Entry` from `q` alone (via
`Classical.choose` over completeness) and shows it is a local positional
homomorphism whose finalization *is* `q`. Stage 1's `IsLocalPositionalHom.
of_localAtOne` is used exactly as [PM11] anticipates: only width-one
locality is established from `NonOverRevealing`, and the general law comes
for free. Combined with `isLocalHom_iff_fold` (stage 1), `representation_fold`
restates the conclusion as [PM11] itself phrases it: the query is a
finalized positional fold.

No third hypothesis was needed: `QueryLocal` is not an addition either — it
is what "a window query" already means (the closing section of
`Witness/Positional.lean`, which this module mechanizes), not a fact about
the extraction.
-/

namespace Witness
namespace PositionalBoundary

open EonEalm
open Instance.Window (Block Consecutive)
open Witness.Positional

/-! ## Strictness -/

/-- The measure that reads only the absolute position, ignoring the entry
    entirely: `parityMeasure i e` is the parity of `i`. -/
def parityMeasure : PositionalMeasure (fun _ _ => Bool) Bool := fun i _ => decide (i % 2 = 1)

/-- **The strictness witness.** A genuine local positional homomorphism
    (`positionalFold_isLocalHom`, no new proof needed) over the plainest
    positional monoid available — `xorMonoid`, itself exactly `flat` of the
    boolean-xor `FoldMonoid` — whose measure reads the absolute position. -/
def parity : Summary (fun _ _ => Bool) Bool := fun a b w hab hb =>
  positionalFold xorMonoid parityMeasure w a b hab hb

theorem parity_isLocalHom : IsLocalPositionalHom xorMonoid parity :=
  positionalFold_isLocalHom xorMonoid parityMeasure

theorem parity_at_0 : parity 0 1 [true] (by decide) (by decide) = false := by
  show positionalFold xorMonoid parityMeasure [true] 0 1 _ _ = false
  rw [positionalFold_one xorMonoid parityMeasure [true] 0 (by decide)]
  rfl

theorem parity_at_1 : parity 1 2 [true, true] (by decide) (by decide) = true := by
  show positionalFold xorMonoid parityMeasure [true, true] 1 2 _ _ = true
  rw [positionalFold_one xorMonoid parityMeasure [true, true] 1 (by decide)]
  rfl

/-- **No monoid homomorphism induces `parity`.** There is no type `M'`, no
    list homomorphism `h' : Record Bool → M'` (`Witness.Coverage.IsListHom`,
    the position-free target class), and no *injective* relabeling
    `f : Bool → M'` agreeing with `parity` through it: injectivity is what
    keeps the comparison from papering over the very distinction the witness
    exhibits; a non-injective `f` could always collapse `parity`'s two
    values and "agree" with a translation-invariant `h'` vacuously. -/
theorem parity_not_induced :
    ¬ ∃ (M' : Type) (h' : Record Bool → M') (f : Bool → M'),
        Witness.Coverage.IsListHom h' ∧ (∀ x y : Bool, f x = f y → x = y) ∧
          ∀ (a b : Nat) (w : Record Bool) (hab : a ≤ b) (hb : b ≤ w.length),
            f (parity a b w hab hb) = ofListHom h' a b w hab hb := by
  rintro ⟨M', h', f, _hlh, hinj, hagree⟩
  have h0 := hagree 0 1 [true] (by decide) (by decide)
  have h1 := hagree 1 2 [true, true] (by decide) (by decide)
  have hslice : slice ([true, true] : Record Bool) 1 2 = slice ([true] : Record Bool) 0 1 := by
    show (([true, true] : Record Bool).take 2).drop 1 = (([true] : Record Bool).take 1).drop 0
    decide
  have hofeq : ofListHom h' 0 1 ([true] : Record Bool) (by decide) (by decide)
      = ofListHom h' 1 2 ([true, true] : Record Bool) (by decide) (by decide) := by
    show h' (slice ([true] : Record Bool) 0 1) = h' (slice ([true, true] : Record Bool) 1 2)
    rw [hslice]
  have heqf : f (parity 0 1 [true] (by decide) (by decide))
      = f (parity 1 2 [true, true] (by decide) (by decide)) := by
    rw [h0, h1, hofeq]
  have hval := hinj _ _ heqf
  rw [parity_at_0, parity_at_1] at hval
  exact Bool.false_ne_true hval

/-! ## The compact range: why "merging with carrying" cannot be a positional monoid

`.ledger/state/positional-model.md` [PM19]/[PM20] ask for a carrier that
genuinely varies with the window, of the compact-range shape: "a summary of
`[a,b)` is a list of at most `log(b-a)+1` digests (the peaks of the perfect
subtrees tiling that range), composed by merging with carrying." That is the
Merkle Mountain Range construction — a peak's *size* is a power of two, and
composing two peak lists ripples a carry through equal-size peaks exactly as
binary addition does, so the peak *sizes* after composing always match the
binary representation of the combined width. The obstruction is not there:
`Nat` addition is associative, so the sizes alone would compose fine. It is
in *which entries end up paired*, which is where the construction is asked
to do more than count.

Three single-entry windows are enough. Composing `[0, 1)` then `[1, 2)`
carries their two size-one peaks into one size-two peak covering both
entries, leaving nothing over; composing that with `[2, 3)` then leaves
entry `2` as the odd size-one peak out (`entry_two_survives`). Composing
`[1, 2)` and `[2, 3)` first instead carries *them* together, leaving entry
`0` as the odd one out (`entry_zero_survives`). Both composition orders
answer the same window `[0, 3)`, both correctly report peak sizes `{2, 1}`
(binary `11`), and yet they disagree on which entry the surviving size-one
peak names — a disagreement `mergePeaks_not_assoc` reaches without ever
using a property of `comb` (here `PeakTree.node`, chosen only to keep the
two groupings visibly distinct): the two peak lists differ in their
*leftover*, before any question of how the *combined* peaks were built.
`mergePeaks_not_positional_op` restates this against `PositionalMonoid.assoc`
itself, at the ordered indices `0 ≤ 1 ≤ 2 ≤ 3` — so this module's own fix
(scoping the laws to ordered positions) buys nothing here: the composition
this obligation asks for is not associative even under the scoped law.

So "merging with carrying" answers the sizes correctly for *prefix growth*
— appending one entry at a time, which is what a Merkle Mountain Range and
Certificate Transparency's own tree actually do — but for arbitrary window
composition, the one shape a `PositionalMonoid` must supply
(`[PM10]`/`[PM3]`'s "the recombination is associative with the empty range
as identity" is exactly `[PM2]`'s derivation of the vocabulary from
answering *arbitrary* windows), it is not associative. This is the first
result this stage found rather than confirmed: **[PM20]'s obligation (1) is
open**, and the paper cannot claim the compact-range summary of [PM19]
answers arbitrary windows as one of the calculus's positional monoids. What
remains true and available is the narrower claim [PM2] already named: a
compact range answering *prefix-relative* windows, where recombination
follows CT's own fixed tree shape rather than being forced by
`PositionalMonoid`'s laws at all. -/

/-- A binary tree, used only to distinguish *which* leaves a "carrying"
    merge paired: `PeakTree.node` remembers the pairing that produced it, so
    two different groupings of the same three leaves are told apart by which
    tree they build, not by any algebraic property `comb` would need. -/
inductive PeakTree where
  | leaf : Nat → PeakTree
  | node : PeakTree → PeakTree → PeakTree
  deriving DecidableEq

/-- A peak: its size (a power of two in a genuine cover, though nothing
    below needs that invariant) paired with its digest, ordered ascending by
    size — the direction a ripple carry propagates, least-significant
    first. -/
abbrev Peak := Nat × PeakTree

/-- One entry's own peak: size one, digest its own leaf. -/
def peakOf (i : Nat) : Peak := (1, PeakTree.leaf i)

/-- Ripple-carry merge of two ascending-by-size peak lists: equal leading
    sizes combine via `PeakTree.node` and the carry continues into the
    combined peak against the shorter list's remainder; unequal leading
    sizes let the smaller stand, since (once sorted) sizes only grow apart
    from there. `fuel` only bounds the recursion — every step strictly
    shrinks the pair (an emptied list, or one fewer element overall when no
    carry fires) — and is ample below for the depth-two carries three
    width-one peaks can ever need. -/
def mergePeaksFuel : Nat → List Peak → List Peak → List Peak
  | _, [], ys => ys
  | _, xs, [] => xs
  | 0, xs, ys => xs ++ ys
  | fuel + 1, (sx, dx) :: xs, (sy, dy) :: ys =>
      if sx < sy then (sx, dx) :: mergePeaksFuel fuel xs ((sy, dy) :: ys)
      else if sy < sx then (sy, dy) :: mergePeaksFuel fuel ((sx, dx) :: xs) ys
      else mergePeaksFuel fuel ((2 * sx, PeakTree.node dx dy) :: xs) ys

/-- The candidate composition, `op`'s would-be definition: merge with fuel
    ample for every call in this section. -/
def mergePeaks (x y : List Peak) : List Peak := mergePeaksFuel 4 x y

/-- Composing left-first: entries `0` and `1` carry together, leaving `2`
    the surviving size-one peak. -/
theorem entry_two_survives :
    mergePeaks (mergePeaks [peakOf 0] [peakOf 1]) [peakOf 2]
      = [(1, PeakTree.leaf 2), (2, PeakTree.node (PeakTree.leaf 0) (PeakTree.leaf 1))] := by
  decide

/-- Composing right-first: entries `1` and `2` carry together, leaving `0`
    the surviving size-one peak — the *same* window `[0, 3)`, a different
    survivor. -/
theorem entry_zero_survives :
    mergePeaks [peakOf 0] (mergePeaks [peakOf 1] [peakOf 2])
      = [(1, PeakTree.leaf 0), (2, PeakTree.node (PeakTree.leaf 1) (PeakTree.leaf 2))] := by
  decide

/-- **The compact range's own merge is not associative.** Already at three
    entries, and before any property of `PeakTree.node` is used: the two
    groupings disagree on which leaf survives unpaired. -/
theorem mergePeaks_not_assoc :
    mergePeaks (mergePeaks [peakOf 0] [peakOf 1]) [peakOf 2]
      ≠ mergePeaks [peakOf 0] (mergePeaks [peakOf 1] [peakOf 2]) := by
  rw [entry_two_survives, entry_zero_survives]
  decide

/-- **The obstruction, stated against the scoped law itself.** `0 ≤ 1 ≤ 2 ≤
    3`: the windows above are already ordered, so this module's own fix
    (scoping `PositionalMonoid`'s laws to ordered positions) changes
    nothing here. No `PositionalMonoid` over a position-forgetting carrier
    can take `mergePeaks` as its `op`, because `assoc`'s conclusion at
    exactly these indices is the equation `mergePeaks_not_assoc` refutes. -/
theorem mergePeaks_not_positional_op :
    ¬ ∃ Γ : PositionalMonoid (fun _ _ => List Peak),
        ∀ {a b c : Nat} (x y : List Peak), Γ.op (a := a) (b := b) (c := c) x y = mergePeaks x y := by
  rintro ⟨Γ, hop⟩
  apply mergePeaks_not_assoc
  have h := Γ.assoc (a := 0) (b := 1) (c := 2) (d := 3) (by omega) (by omega) (by omega)
    [peakOf 0] [peakOf 1] [peakOf 2]
  rwa [hop, hop, hop, hop] at h

/-! ## The boundary theorem -/

variable {Entry Comm Val : Type}
variable {M : Nat → Nat → Type}

/-- A certificate: a list of opened ranges, each paired with its own
    position-typed summary. -/
abbrev Cert (M : Nat → Nat → Type) := List (Σ blk : Block, M blk.1 (blk.1 + blk.2))

/-- The lengths of a certificate's blocks, summed. -/
def sumLen (c : Cert M) : Nat := (c.map (fun p => p.1.2)).sum

theorem sumLen_nil : sumLen ([] : Cert M) = 0 := rfl

theorem sumLen_cons (blk : Block) (m : M blk.1 (blk.1 + blk.2)) (rest : Cert M) :
    sumLen (⟨blk, m⟩ :: rest : Cert M) = blk.2 + sumLen rest := rfl

theorem sumLen_append (c1 c2 : Cert M) : sumLen (c1 ++ c2) = sumLen c1 + sumLen c2 := by
  unfold sumLen; rw [List.map_append, List.sum_append]

/-- Recombine a certificate into the summary of the range its lengths sum
    to, the target endpoint threaded explicitly (rather than computed as
    `a + sumLen c` and cast into place afterward) so that concatenation
    composes by plain `op` (`recombine_append`), every arithmetic
    obligation discharged by `omega` at the point it is needed instead of
    carried as a named cast through the induction. -/
def recombine (Γm : PositionalMonoid M) :
    (c : Cert M) → (a b : Nat) → Consecutive (c.map Sigma.fst) a → a + sumLen c = b → M a b
  | [], a, b, _, heq => castEnd (by simpa [sumLen_nil] using heq) (Γm.e a)
  | ⟨blk, m⟩ :: rest, a, b, hcons, heq =>
      Γm.op (hcons.1 ▸ m : M a (a + blk.2))
        (recombine Γm rest (a + blk.2) b hcons.2 (by
          have hs := sumLen_cons blk m rest; omega))

/-- **Concatenating certificates recombines by `op`.** The certificate-level
    analogue of `positionalFold_split`, needed to build, from two accepted
    certificates for `[a, b)` and `[b, c)`, an accepted certificate for
    `[a, c)` whose recombination is `op` of the two — exactly what turns
    soundness at two adjacent windows plus soundness at their union into the
    split law of `IsLocalPositionalHom`. -/
theorem recombine_append (Γm : PositionalMonoid M) :
    ∀ (c1 c2 : Cert M) (a b c : Nat) (hcons1 : Consecutive (c1.map Sigma.fst) a)
      (heq1 : a + sumLen c1 = b) (hcons2 : Consecutive (c2.map Sigma.fst) b)
      (heq2 : b + sumLen c2 = c) (hconsApp : Consecutive ((c1 ++ c2).map Sigma.fst) a)
      (heqApp : a + sumLen (c1 ++ c2) = c),
      recombine Γm (c1 ++ c2) a c hconsApp heqApp
        = Γm.op (recombine Γm c1 a b hcons1 heq1) (recombine Γm c2 b c hcons2 heq2)
  | [], c2, a, b, c, _hcons1, heq1, hcons2, heq2, hconsApp, heqApp => by
      have hab : a = b := by simpa [sumLen_nil] using heq1
      subst hab
      show recombine Γm c2 a c hconsApp heqApp = Γm.op (Γm.e a) (recombine Γm c2 a c hcons2 heq2)
      rw [Γm.id_left (by omega)]
  | ⟨blk, m⟩ :: rest, c2, a, b, c, hcons1, heq1, hcons2, heq2, hconsApp, heqApp => by
      obtain ⟨hoff, hrest1⟩ := hcons1
      subst hoff
      have hconsAppEq : ((⟨blk, m⟩ :: rest : Cert M) ++ c2).map Sigma.fst
          = blk :: (rest.map Sigma.fst ++ c2.map Sigma.fst) := by
        simp [List.map_append]
      rw [hconsAppEq] at hconsApp
      obtain ⟨_, hrestAppRaw⟩ := hconsApp
      have hrestApp : Consecutive ((rest ++ c2).map Sigma.fst) (blk.1 + blk.2) := by
        rw [List.map_append]; exact hrestAppRaw
      have hs1 := sumLen_cons blk m rest
      have heq1' : blk.1 + blk.2 + sumLen rest = b := by omega
      have hs2 : sumLen ((⟨blk, m⟩ :: rest : Cert M) ++ c2) = blk.2 + sumLen (rest ++ c2) := by
        show sumLen (⟨blk, m⟩ :: (rest ++ c2)) = blk.2 + sumLen (rest ++ c2)
        rfl
      have heqRest : blk.1 + blk.2 + sumLen (rest ++ c2) = c := by omega
      have ih := recombine_append Γm rest c2 (blk.1 + blk.2) b c hrest1 heq1' hcons2 heq2
        hrestApp heqRest
      show Γm.op (m : M blk.1 (blk.1 + blk.2))
          (recombine Γm (rest ++ c2) (blk.1 + blk.2) c hrestApp heqRest)
        = Γm.op (Γm.op (m : M blk.1 (blk.1 + blk.2))
            (recombine Γm rest (blk.1 + blk.2) b hrest1 heq1'))
            (recombine Γm c2 b c hcons2 heq2)
      rw [ih, ← Γm.assoc (Nat.le_add_right blk.1 blk.2) (by omega) (by omega)]

theorem sumLen_eq (c : Cert M) : sumLen c = ((c.map Sigma.fst).map Prod.snd).sum := by
  unfold sumLen; rw [List.map_map]; rfl

/-- Two `Consecutive`-laid-out block lists concatenate to a
    `Consecutive`-laid-out one — the block-level (position/length only, no
    `M`) fact `recombine_append`'s own `Consecutive` side condition reduces
    to. -/
theorem consecutive_append :
    ∀ (l1 l2 : List Block) (a : Nat), Consecutive l1 a →
      Consecutive l2 (a + (l1.map Prod.snd).sum) → Consecutive (l1 ++ l2) a
  | [], l2, a, _, h2 => by simpa using h2
  | blk :: rest, l2, a, h1, h2 => by
      obtain ⟨hoff, hrest⟩ := h1
      subst hoff
      refine ⟨rfl, ?_⟩
      have hsum : ((blk :: rest).map Prod.snd).sum = blk.2 + (rest.map Prod.snd).sum := rfl
      rw [hsum, ← Nat.add_assoc] at h2
      exact consecutive_append rest l2 (blk.1 + blk.2) hrest h2

/-- **The verifier, recombination definitional.** Acceptance of a
    certificate for `[a, b)` is not an arbitrary predicate constrained by a
    further hypothesis: it *is* — by this definition — a tiling whose blocks
    all open against the commitment, recombined through `Γm`'s own `op`/`e`,
    and finalized. A scheme whose acceptance does not factor this way is not
    excluded by fiat; it is the kind `EonEalm.no_uniform_soundness_over_bool`
    already covers. -/
def Verify (Γm : PositionalMonoid M)
    (Op : Comm → (blk : Block) → M blk.1 (blk.1 + blk.2) → Prop)
    (finalize : ∀ {a b : Nat}, M a b → Val) (h : Comm) (a b : Nat) (c : Cert M) (v : Val) : Prop :=
  ∃ (hcons : Consecutive (c.map Sigma.fst) a) (heq : a + sumLen c = b),
    (∀ p ∈ c, Op h p.1 p.2) ∧ finalize (recombine Γm c a b hcons heq) = v

/-- **A window query.** Local in its window, by definition of what a window
    query *is* — not a hypothesis the extraction adds. -/
def QueryLocal (q : (a b : Nat) → (w : Record Entry) → a ≤ b → b ≤ w.length → Val) : Prop :=
  ∀ (a b : Nat) (w w' : Record Entry) (hab : a ≤ b) (hb : b ≤ w.length) (hb' : b ≤ w'.length),
    slice w a b = slice w' a b → q a b w hab hb = q a b w' hab hb'

/-- **Soundness**, over every record: every accepted certificate's finalized
    value is the query's own. -/
def Sound (Γm : PositionalMonoid M) (Γ : Commitment Entry Comm)
    (Op : Comm → (blk : Block) → M blk.1 (blk.1 + blk.2) → Prop)
    (finalize : ∀ {a b : Nat}, M a b → Val)
    (q : (a b : Nat) → (w : Record Entry) → a ≤ b → b ≤ w.length → Val) : Prop :=
  ∀ (w : Record Entry) (a b : Nat) (c : Cert M) (v : Val),
    Verify Γm Op finalize (Γ.C w) a b c v → ∃ (hab : a ≤ b) (hb : b ≤ w.length), v = q a b w hab hb

/-- **`Sound` is unconditionally unsatisfiable — no scheme, of any shape,
    can ever prove it.** Found while attempting stage 4's third obligation
    ([PM20] (2), `Instance.PositionalWindow` an instance of this module's
    shape): the empty certificate `[]` `Verify`s window `[a, a)` — trivially,
    since `Consecutive [] a` and `a + sumLen [] = a` hold for *every* `a`,
    with no block to open and `recombine`'s nil case never touching `w` —
    for *any* `a` whatsoever, not only `a ≤ w.length`. `Sound`'s conclusion
    then owes a proof of `b ≤ w.length` it cannot always have: take `w := []`
    and `a := b := 1`, where `Verify` holds at `v := finalize (Γm.e 1)`
    (`hv` below) but no `1 ≤ ([] : Record Entry).length` proof exists. This
    is not a property of any particular `Op`/`finalize`/`q`; the refutation
    below never inspects them.

    **What this means for stage 4's third obligation.** `representation`/
    `representation_fold` remain individually valid theorems — their proofs
    are unaffected — but their hypotheses can never be jointly discharged by
    *any* concrete scheme, `Instance.PositionalWindow`'s included: whatever
    is built to satisfy `Sound` fails here before the question of matching
    `Verify`'s certificate shape (the mismatch [PM20] actually anticipated —
    raw vs. filtered recombination, [PM20]'s own concern) is ever reached.
    Obligation (2) is therefore blocked earlier and more fundamentally than
    [PM20] posed it: not by a shape mismatch between the two `recombine`s
    (this module gained the machinery for that bridge regardless —
    `Instance.PositionalWindow.boundaryRecombine_eq` — and it is sound and
    reusable), but by `Sound` itself. Fixing `Sound` — scoping its outer
    quantifier, or adding `b ≤ w.length` as a hypothesis rather than asking
    the conclusion to manufacture it — reaches into stage 3's already-landed
    `representation`/`representation_fold` (PM18) and is outside this stage's
    surface; it is reported here rather than attempted, per this stage's own
    instruction to stop and report a result that decides what the paper may
    claim. -/
theorem sound_unsatisfiable (Γm : PositionalMonoid M) (Γ : Commitment Entry Comm)
    (Op : Comm → (blk : Block) → M blk.1 (blk.1 + blk.2) → Prop)
    (finalize : ∀ {a b : Nat}, M a b → Val)
    (q : (a b : Nat) → (w : Record Entry) → a ≤ b → b ≤ w.length → Val) :
    ¬ Sound Γm Γ Op finalize q := by
  intro hsound
  have hv : Verify Γm Op finalize (Γ.C ([] : Record Entry)) 1 1 [] (finalize (Γm.e 1)) :=
    ⟨trivial, by simp [sumLen_nil], fun p hp => by simp at hp, rfl⟩
  obtain ⟨_, hb, _⟩ := hsound [] 1 1 [] (finalize (Γm.e 1)) hv
  simp at hb

/-- **Completeness**, over arbitrary windows: every window the record has
    has an accepting certificate for the query's own value. -/
def Complete (Γm : PositionalMonoid M) (Γ : Commitment Entry Comm)
    (Op : Comm → (blk : Block) → M blk.1 (blk.1 + blk.2) → Prop)
    (finalize : ∀ {a b : Nat}, M a b → Val)
    (q : (a b : Nat) → (w : Record Entry) → a ≤ b → b ≤ w.length → Val) : Prop :=
  ∀ (w : Record Entry) (a b : Nat) (hab : a ≤ b) (hb : b ≤ w.length),
    ∃ c : Cert M, Verify Γm Op finalize (Γ.C w) a b c (q a b w hab hb)

/-- A summary that arises as *some* accepted opening's recombination, over
    *some* record — the raw material `NonOverRevealing` compares. -/
def Realized (Γm : PositionalMonoid M) (Γ : Commitment Entry Comm)
    (Op : Comm → (blk : Block) → M blk.1 (blk.1 + blk.2) → Prop)
    {a b : Nat} (m : M a b) : Prop :=
  ∃ (w : Record Entry) (c : Cert M) (hcons : Consecutive (c.map Sigma.fst) a)
    (heq : a + sumLen c = b), (∀ p ∈ c, Op (Γ.C w) p.1 p.2) ∧ recombine Γm c a b hcons heq = m

/-- **The named property ([PM14].2, the over-revealing condition).** The
    verifier's decision is exactly what its summaries are: two realized
    summaries of the *same* window that the finalizer cannot distinguish
    really are the same summary. A scheme whose finalizer hides genuine
    structure the verifier compares fails this, and is excluded — named,
    stated once, used exactly where the extraction needs it (the empty,
    split, and width-one locality laws below), never hidden. -/
def NonOverRevealing (Γm : PositionalMonoid M) (Γ : Commitment Entry Comm)
    (Op : Comm → (blk : Block) → M blk.1 (blk.1 + blk.2) → Prop)
    (finalize : ∀ {a b : Nat}, M a b → Val) : Prop :=
  ∀ (a b : Nat) (m m' : M a b), Realized Γm Γ Op m → Realized Γm Γ Op m' →
    finalize m = finalize m' → m = m'

section Extraction

variable (Γm : PositionalMonoid M) (Γ : Commitment Entry Comm)
variable (Op : Comm → (blk : Block) → M blk.1 (blk.1 + blk.2) → Prop)
variable (finalize : ∀ {a b : Nat}, M a b → Val)
variable (q : (a b : Nat) → (w : Record Entry) → a ≤ b → b ≤ w.length → Val)

/-- **The extracted summary.** `h a b w` is *some* accepted certificate's
    recombined value for `[a, b)` of `w` — completeness supplies one, and
    `Classical.choose` picks it; `NonOverRevealing` (below) is what makes the
    choice not matter. -/
noncomputable def h (hcomp : Complete Γm Γ Op finalize q) (a b : Nat) (w : Record Entry)
    (hab : a ≤ b) (hb : b ≤ w.length) : M a b :=
  let c := Classical.choose (hcomp w a b hab hb)
  let hV := Classical.choose_spec (hcomp w a b hab hb)
  let hcons := Classical.choose hV
  let hV2 := Classical.choose_spec hV
  let heq := Classical.choose hV2
  recombine Γm c a b hcons heq

/-- **`h`'s own certificate**, over the *same* record `w` its argument
    names — the fact `h_empty`/`h_split` build on, distinct from the more
    general (any-record) `Realized` that width-one locality needs. -/
theorem h_spec (hcomp : Complete Γm Γ Op finalize q) (a b : Nat) (w : Record Entry)
    (hab : a ≤ b) (hb : b ≤ w.length) :
    ∃ (c : Cert M) (hcons : Consecutive (c.map Sigma.fst) a) (heq : a + sumLen c = b),
      (∀ p ∈ c, Op (Γ.C w) p.1 p.2) ∧
        recombine Γm c a b hcons heq = h Γm Γ Op finalize q hcomp a b w hab hb :=
  ⟨Classical.choose (hcomp w a b hab hb),
   Classical.choose (Classical.choose_spec (hcomp w a b hab hb)),
   Classical.choose (Classical.choose_spec (Classical.choose_spec (hcomp w a b hab hb))),
   (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hcomp w a b hab hb)))).1,
   rfl⟩

theorem h_realized (hcomp : Complete Γm Γ Op finalize q) (a b : Nat) (w : Record Entry)
    (hab : a ≤ b) (hb : b ≤ w.length) :
    Realized Γm Γ Op (h Γm Γ Op finalize q hcomp a b w hab hb) := by
  obtain ⟨c, hcons, heq, hopen, hval⟩ := h_spec Γm Γ Op finalize q hcomp a b w hab hb
  exact ⟨w, c, hcons, heq, hopen, hval⟩

theorem h_finalize (hcomp : Complete Γm Γ Op finalize q) (a b : Nat) (w : Record Entry)
    (hab : a ≤ b) (hb : b ≤ w.length) :
    finalize (h Γm Γ Op finalize q hcomp a b w hab hb) = q a b w hab hb :=
  (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (hcomp w a b hab hb)))).2

/-- The empty window's certificate `[]`: trivially accepted at any window
    `[a, a)` of any commitment, recombining to `Γm.e a`. Combined with
    `Sound`, this is *soundness alone* forcing `finalize (Γm.e a) = q a a w`
    — no completeness needed for this fact. -/
theorem verify_nil (a : Nat) (w : Record Entry) :
    Verify Γm Op finalize (Γ.C w) a a [] (finalize (Γm.e a)) := by
  refine ⟨trivial, by simp [sumLen_nil], ?_, ?_⟩
  · intro p hp; simp at hp
  · rfl

theorem e_realized (a : Nat) (w : Record Entry) : Realized Γm Γ Op (Γm.e a) := by
  refine ⟨w, [], trivial, by simp [sumLen_nil], ?_, ?_⟩
  · intro p hp; simp at hp
  · rfl

/-- **The empty law.** *Soundness* at the trivial `[]` certificate gives
    `finalize (Γm.e a) = q a a w`; `h`'s own certificate gives the same
    equation for `h`'s value; `NonOverRevealing` (both are `Realized`)
    identifies the two raw values. -/
theorem h_empty (hsound : Sound Γm Γ Op finalize q) (hcomp : Complete Γm Γ Op finalize q)
    (hfaithful : NonOverRevealing Γm Γ Op finalize) (a : Nat) (w : Record Entry)
    (ha : a ≤ w.length) : h Γm Γ Op finalize q hcomp a a w (Nat.le_refl a) ha = Γm.e a := by
  obtain ⟨_, _, hnil⟩ := hsound w a a [] (finalize (Γm.e a)) (verify_nil Γm Γ Op finalize a w)
  have hhq : finalize (h Γm Γ Op finalize q hcomp a a w (Nat.le_refl a) ha)
      = q a a w (Nat.le_refl a) ha := h_finalize Γm Γ Op finalize q hcomp a a w (Nat.le_refl a) ha
  exact (hfaithful a a _ _ (e_realized Γm Γ Op a w)
    (h_realized Γm Γ Op finalize q hcomp a a w (Nat.le_refl a) ha) (hnil.trans hhq.symm)).symm

/-- **The split law.** Built by concatenating the two certificates `h_spec`
    supplies for `[a, b)` and `[b, c)` of the *same* `w`; `recombine_append`
    shows the concatenation opens for `[a, c)` and recombines to `op` of the
    two, soundness identifies its finalized value with `q a c w`, and
    `NonOverRevealing` identifies the raw value with `h`'s own at `[a, c)`. -/
theorem h_split (hsound : Sound Γm Γ Op finalize q) (hcomp : Complete Γm Γ Op finalize q)
    (hfaithful : NonOverRevealing Γm Γ Op finalize) (a b c : Nat) (w : Record Entry)
    (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ w.length) :
    h Γm Γ Op finalize q hcomp a c w (Nat.le_trans hab hbc) hc
      = Γm.op (h Γm Γ Op finalize q hcomp a b w hab (Nat.le_trans hbc hc))
          (h Γm Γ Op finalize q hcomp b c w hbc hc) := by
  obtain ⟨c1, hcons1, heq1, hopen1, hval1⟩ :=
    h_spec Γm Γ Op finalize q hcomp a b w hab (Nat.le_trans hbc hc)
  obtain ⟨c2, hcons2, heq2, hopen2, hval2⟩ := h_spec Γm Γ Op finalize q hcomp b c w hbc hc
  have hconsBlk : Consecutive (c1.map Sigma.fst ++ c2.map Sigma.fst) a :=
    consecutive_append (c1.map Sigma.fst) (c2.map Sigma.fst) a hcons1 (by
      rw [← sumLen_eq, heq1]; exact hcons2)
  have hconsApp : Consecutive ((c1 ++ c2).map Sigma.fst) a := by
    rw [List.map_append]; exact hconsBlk
  have heqApp : a + sumLen (c1 ++ c2) = c := by rw [sumLen_append]; omega
  have hopenApp : ∀ p ∈ c1 ++ c2, Op (Γ.C w) p.1 p.2 := by
    intro p hp
    rcases List.mem_append.mp hp with hp' | hp'
    · exact hopen1 p hp'
    · exact hopen2 p hp'
  have hrec : recombine Γm (c1 ++ c2) a c hconsApp heqApp
      = Γm.op (h Γm Γ Op finalize q hcomp a b w hab (Nat.le_trans hbc hc))
          (h Γm Γ Op finalize q hcomp b c w hbc hc) := by
    rw [recombine_append Γm c1 c2 a b c hcons1 heq1 hcons2 heq2 hconsApp heqApp, hval1, hval2]
  have hopRealized : Realized Γm Γ Op
      (Γm.op (h Γm Γ Op finalize q hcomp a b w hab (Nat.le_trans hbc hc))
        (h Γm Γ Op finalize q hcomp b c w hbc hc)) :=
    ⟨w, c1 ++ c2, hconsApp, heqApp, hopenApp, hrec⟩
  have hVerifyApp : Verify Γm Op finalize (Γ.C w) a c (c1 ++ c2)
      (finalize (Γm.op (h Γm Γ Op finalize q hcomp a b w hab (Nat.le_trans hbc hc))
        (h Γm Γ Op finalize q hcomp b c w hbc hc))) :=
    ⟨hconsApp, heqApp, hopenApp, by rw [hrec]⟩
  obtain ⟨_, _, hqeq⟩ := hsound w a c (c1 ++ c2) _ hVerifyApp
  have hhq : finalize (h Γm Γ Op finalize q hcomp a c w (Nat.le_trans hab hbc) hc)
      = q a c w (Nat.le_trans hab hbc) hc :=
    h_finalize Γm Γ Op finalize q hcomp a c w (Nat.le_trans hab hbc) hc
  exact hfaithful a c _ _ (h_realized Γm Γ Op finalize q hcomp a c w
    (Nat.le_trans hab hbc) hc) hopRealized (hhq.trans hqeq.symm)

/-- **Width-one locality.** Two records agreeing on `w[i]` both finalize
    `h`'s value at `[i, i+1)` to `q i (i+1) w`'s own — the same value, by
    `q`'s own locality — so `NonOverRevealing` identifies the two raw
    values, genuinely across two different records (unlike `h_empty`/
    `h_split`, which never leave `w`). Needs no `Sound` — completeness,
    `QueryLocal`, and `NonOverRevealing` alone suffice. -/
theorem h_localAtOne (hcomp : Complete Γm Γ Op finalize q)
    (hfaithful : NonOverRevealing Γm Γ Op finalize) (hloc : QueryLocal q) :
    LocalAtOne (h Γm Γ Op finalize q hcomp) := by
  intro i w w' hw hw' he
  have hqeq : q i (i + 1) w (Nat.le_succ i) hw = q i (i + 1) w' (Nat.le_succ i) hw' :=
    hloc i (i + 1) w w' (Nat.le_succ i) hw hw' (by rw [slice_one w hw, slice_one w' hw', he])
  have h1 : finalize (h Γm Γ Op finalize q hcomp i (i + 1) w (Nat.le_succ i) hw)
      = q i (i + 1) w (Nat.le_succ i) hw := h_finalize Γm Γ Op finalize q hcomp i (i + 1) w _ hw
  have h2 : finalize (h Γm Γ Op finalize q hcomp i (i + 1) w' (Nat.le_succ i) hw')
      = q i (i + 1) w' (Nat.le_succ i) hw' := h_finalize Γm Γ Op finalize q hcomp i (i + 1) w' _ hw'
  exact hfaithful i (i + 1) _ _ (h_realized Γm Γ Op finalize q hcomp i (i + 1) w (Nat.le_succ i) hw)
    (h_realized Γm Γ Op finalize q hcomp i (i + 1) w' (Nat.le_succ i) hw') (h1.trans (hqeq.trans h2.symm))

/-- **`h` is a local positional homomorphism.** Only width-one locality is
    established (`h_localAtOne`); `IsLocalPositionalHom.of_localAtOne`
    (stage 1) derives the rest, exactly as [PM11] anticipates. -/
theorem h_isLocalHom (hloc : QueryLocal q) (hsound : Sound Γm Γ Op finalize q)
    (hcomp : Complete Γm Γ Op finalize q) (hfaithful : NonOverRevealing Γm Γ Op finalize) :
    IsLocalPositionalHom Γm (h Γm Γ Op finalize q hcomp) :=
  IsLocalPositionalHom.of_localAtOne Γm _
    (h_empty Γm Γ Op finalize q hsound hcomp hfaithful)
    (h_split Γm Γ Op finalize q hsound hcomp hfaithful)
    (h_localAtOne Γm Γ Op finalize q hcomp hfaithful hloc)

/-- **The boundary theorem ([PM11]).** From any scheme of this shape — a
    query, sound and complete over arbitrary windows against certificates
    whose acceptance is definitionally a recombination, and not
    over-revealing — the summaries (`h`) form a local positional
    homomorphism, and the query is its finalization. -/
theorem representation (hloc : QueryLocal q) (hsound : Sound Γm Γ Op finalize q)
    (hcomp : Complete Γm Γ Op finalize q) (hfaithful : NonOverRevealing Γm Γ Op finalize) :
    ∃ hh : Summary M Entry, IsLocalPositionalHom Γm hh ∧
      ∀ (w : Record Entry) (a b : Nat) (hab : a ≤ b) (hb : b ≤ w.length),
        q a b w hab hb = finalize (hh a b w hab hb) :=
  ⟨h Γm Γ Op finalize q hcomp, h_isLocalHom Γm Γ Op finalize q hloc hsound hcomp hfaithful,
    fun w a b hab hb => (h_finalize Γm Γ Op finalize q hcomp a b w hab hb).symm⟩

/-- **[PM11] as it is phrased**: the query is a *finalized positional fold*
    — `representation` plus stage 1's `isLocalHom_iff_fold`. -/
theorem representation_fold (hloc : QueryLocal q) (hsound : Sound Γm Γ Op finalize q)
    (hcomp : Complete Γm Γ Op finalize q) (hfaithful : NonOverRevealing Γm Γ Op finalize) :
    ∃ μ : PositionalMeasure M Entry, ∀ (w : Record Entry) (a b : Nat) (hab : a ≤ b)
      (hb : b ≤ w.length), q a b w hab hb = finalize (positionalFold Γm μ w a b hab hb) := by
  obtain ⟨hh, hhh, hq⟩ := representation Γm Γ Op finalize q hloc hsound hcomp hfaithful
  obtain ⟨μ, hμ⟩ := (isLocalHom_iff_fold Γm hh).mp hhh
  exact ⟨μ, fun w a b hab hb => by rw [hq, ← hμ w a b hab hb]⟩

end Extraction

end PositionalBoundary
end Witness
