import Log.Positional

/-!
# Log.PositionalBoundary — strictness, the compact range, and the boundary theorem

Four obligations drive this module: the "and no more" formulation of the
boundary theorem, extracting a local positional homomorphism from any
sound, complete, non-over-revealing scheme over arbitrary windows;
strictness, one local positional homomorphism that no monoid homomorphism
induces; a carrier of the compact-range shape whose type genuinely varies
with the window; and scoping `Sound` to windows a scheme can actually
answer for. Recombination is **definitional** in the scheme shape below
(not a hypothesis bolted onto an arbitrary verifier), and the
over-revealing condition (`NonOverRevealing`) is a **named property** of
schemes, stated and used exactly where the proof needs it, never hidden in a
side condition.

`Sound` takes `a ≤ b` and `b ≤ w.length` as hypotheses rather than asking its
conclusion to manufacture them; `sound_unsatisfiable`, stated against the
existential alternative, is why — that shape holds for no scheme at all, the
empty certificate accepting window `[a, a)` for every `a` regardless of
`w.length`. `representation`/`representation_fold` are stated over this
`Sound`, so they are applicable, not merely valid in isolation — and
applied: `Log.PositionalWindow.sound_of_openingSound` discharges
`Sound` for that module's construction from its `OpeningSound`
alone, `complete_of_openingCompleteOn` its `Complete`, and
`compactWindow_representation` there instantiates the theorem at
`compactMonoid`, so it covers an exhibited construction.

The compact-range obligation **is discharged**, positionally: `mergePeaksFuel`
("The compact range: why a size-driven carry cannot be a positional
monoid", below) refutes a merge that reads only peak SIZES, and the
refutation stands, for that one operation. Why every compact summary must
read positions is translation invariance: no fold over raw entries, over any
monoid, determines even a window's peak count (`peak_count_not_flat`). So
`Sibling`/`insertMerge`/`compactMonoid` (further
below, "The position-aware compact range") build the merge that reads real
POSITIONS instead, and it *is* a `PositionalMonoid`: `compactOp_assoc`
closes associativity via confluence of the underlying rewrite system
(Newman's Lemma, proved from scratch), `compactOp_id_left`/`_id_right` close
the identity laws, and `compactRange_shape_varies` exhibits strictness in
the sense proper to a carrier whose own *type* varies with the window (as
opposed to `parity`'s carrier, whose type is flat and whose *value* varies).
Its summary is small: `compactRange_length_le` bounds a compact range of
`[a, b)` at `2 * Nat.log2 (b - a) + 1` peaks — the bound
`Log.Window.greedyAux_length_bound` proves for the greedy cover — and
`compactRange_prefix_le` recovers the prefix form `Nat.log2 b + 1` at
`a = 0`, matching `Log.Window.binaryCover_prefix_bound`
("The compact range's size bound", below).

## Strictness

The axis that separates the positional class from the flat one is
**translation invariance**. `Log.Positional`'s own module doc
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
It is a smaller witness than a compact-range carrier would be: it establishes the class inclusion is strict — some local
positional homomorphism is not a monoid homomorphism in disguise — without
claiming any particular real scheme (compact ranges included) lives in the
gap.

## The boundary theorem

The scheme shape: a certificate is a `Cert M` — a list
of *opened ranges*, each an offset/length block paired with its own
position-typed summary (`Σ blk : Block, M blk.1 (blk.1 + blk.2)`, the same
shape `Log.PositionalWindow`'s own certificate entry uses) — and
acceptance (`Verify`) is defined, not hypothesized, to factor through `Γm`'s
own `op`/`e` recombining the tiling: a scheme not of this shape is the kind
`Factoring.no_uniform_soundness_over_bool` already covers (it buys its bound
from a hardness assumption, not from recombining summaries). `recombine`
threads the tiling's target endpoint as an explicit parameter, discharged by
`omega` at each step, rather than computing it as `a + sumLen c` and casting
into place afterward (`Log.PositionalWindow.recombine`'s own shape) —
the same content, reshaped so `recombine_append` composes by plain `op`
with no `Nat.add_assoc` transport visible in any statement.

`NonOverRevealing` is the one further, *named* hypothesis: the verifier's
decision is exactly what its summaries carry, so two summaries of the *same
window* that the finalizer cannot tell apart really are the same summary.
Under it — plus `Sound`/`Complete` (soundness and completeness against an
externally given, window-local query `q`, exactly the "and no more"
formulation's own reading, "a verifier is any predicate of the commitment
and that list; soundness holds over every record," and the scheme's own
definition of "a window query") — `representation` extracts a genuine
`Summary M Entry` from `q` alone (via `Classical.choose` over completeness)
and shows it is a local positional homomorphism whose finalization *is* `q`.
`Log.Positional`'s `IsLocalPositionalHom.of_localAtOne` is used exactly
as this formulation calls for: only width-one locality is established from
`NonOverRevealing`, and the general law comes for free. Combined with
`Log.Positional.isLocalHom_iff_fold`, `representation_fold` restates the
conclusion in that formulation's own phrasing: the query is a finalized
positional fold.

No third hypothesis is needed: `QueryLocal` is not an addition either — it
is what "a window query" already means (the closing section of
`Log/Positional.lean`, which this module mechanizes), not a fact about
the extraction.

At a monoid that forgets positions, a query that reads only its window's
contents is a finalized flat fold (`representation_flat`), once the
finalizer also tells apart the summaries of one-entry windows at different
positions (`UnitNonOverRevealing`): the same-window `NonOverRevealing` never
compares a one-entry window at one position with one at another, which is
what makes the extracted measure position-blind.
-/

namespace Log
namespace PositionalBoundary

open Factoring
open Log.Window (Block Consecutive Aligned)
open Log.Positional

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
    list homomorphism `h' : Record Bool → M'` (`Log.Positional.IsListHom`,
    the position-free target class), and no *injective* relabeling
    `f : Bool → M'` agreeing with `parity` through it: injectivity is what
    keeps the comparison from papering over the very distinction the witness
    exhibits; a non-injective `f` could always collapse `parity`'s two
    values and "agree" with a translation-invariant `h'` vacuously. -/
theorem parity_not_induced :
    ¬ ∃ (M' : Type) (h' : Record Bool → M') (f : Bool → M'),
        Log.Positional.IsListHom h' ∧ (∀ x y : Bool, f x = f y → x = y) ∧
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

/-! ## The compact range: why a size-driven carry cannot be a positional monoid

The obligation asks for a carrier that genuinely varies with the window,
of the compact-range shape: "a summary of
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
composition, the one shape a `PositionalMonoid` must supply (associativity,
with the empty range as identity — forced by requiring the recombination to
answer every way of splitting an arbitrary window), it is not associative
when the merge reads only sizes. This refutes only the position-blind carry
above (`mergePeaksFuel`), one operation among the position-blind ones; the
obstruction for all of them is translation invariance (`peak_count_not_flat`,
below). The merge that reads real positions instead of
sizes alone — `Sibling`/`insertMerge`/`compactMonoid`, further below — is
associative and *is* a `PositionalMonoid`, so the compact range does answer
arbitrary windows as one of the calculus's positional monoids. -/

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

/-- **The size-driven carry, refuted against the scoped law itself.** `0 ≤
    1 ≤ 2 ≤ 3`: the windows above are already ordered, so this module's
    scoping of `PositionalMonoid`'s laws to ordered positions changes
    nothing here. No `PositionalMonoid` over a position-forgetting carrier
    can take `mergePeaks` as its `op`, because `assoc`'s conclusion at
    exactly these indices is the equation `mergePeaks_not_assoc` refutes.
    This is one operation. Other position-blind merges are not ruled out,
    and one is associative by the following argument, which nothing here
    constructs: `PeakTree.node` keeps its leaves, so a peak list read from
    offset 0 determines its leaf sequence, and "decode both, concatenate,
    re-peak" is then associative because concatenation is. What no
    position-blind summary escapes is translation invariance
    (`peak_count_not_flat`). -/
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
    excluded by fiat; it is the kind `Factoring.no_uniform_soundness_over_bool`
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

/-- **Soundness**, scoped to windows that lie inside the record: `hab`/`hb`
    are hypotheses the caller supplies, not an existential the conclusion
    must produce. `sound_unsatisfiable` (below) is why: asking the
    conclusion to manufacture them is unconditionally unsatisfiable, by
    *any* scheme. -/
def Sound (Γm : PositionalMonoid M) (Γ : Factoring.Commitment (prefixGrowth Entry) Comm)
    (Op : Comm → (blk : Block) → M blk.1 (blk.1 + blk.2) → Prop)
    (finalize : ∀ {a b : Nat}, M a b → Val)
    (q : (a b : Nat) → (w : Record Entry) → a ≤ b → b ≤ w.length → Val) : Prop :=
  ∀ (w : Record Entry) (a b : Nat) (hab : a ≤ b) (hb : b ≤ w.length) (c : Cert M) (v : Val),
    Verify Γm Op finalize (Γ.C w) a b c v → v = q a b w hab hb

/-- **The shape that does not work: asking the conclusion to manufacture
    `a ≤ b` and `b ≤ w.length` is unconditionally unsatisfiable — no scheme,
    of any shape, can ever prove it.** The empty certificate `[]` `Verify`s
    window `[a, a)` — trivially, since `Consecutive [] a` and `a + sumLen []
    = a` hold for *every* `a`, with no block to open and `recombine`'s nil
    case never touching `w` — for *any* `a` whatsoever, not only `a ≤
    w.length`. Take `w := []` and `a := b := 1`: `Verify` holds at `v :=
    finalize (Γm.e 1)` (`hv` below), but no `1 ≤ ([] : Record Entry).length`
    proof exists for the conclusion to produce. This is not a property of
    any particular `Op`/`finalize`/`q`; the refutation never inspects them.
    It is why `Sound` above takes `hab`/`hb` as hypotheses instead. -/
theorem sound_unsatisfiable (Γm : PositionalMonoid M) (Γ : Factoring.Commitment (prefixGrowth Entry) Comm)
    (Op : Comm → (blk : Block) → M blk.1 (blk.1 + blk.2) → Prop)
    (finalize : ∀ {a b : Nat}, M a b → Val)
    (q : (a b : Nat) → (w : Record Entry) → a ≤ b → b ≤ w.length → Val) :
    ¬ (∀ (w : Record Entry) (a b : Nat) (c : Cert M) (v : Val),
        Verify Γm Op finalize (Γ.C w) a b c v →
          ∃ (hab : a ≤ b) (hb : b ≤ w.length), v = q a b w hab hb) := by
  intro hsound
  have hv : Verify Γm Op finalize (Γ.C ([] : Record Entry)) 1 1 [] (finalize (Γm.e 1)) :=
    ⟨trivial, by simp [sumLen_nil], fun p hp => by simp at hp, rfl⟩
  obtain ⟨_, hb, _⟩ := hsound [] 1 1 [] (finalize (Γm.e 1)) hv
  simp at hb

/-- **Completeness**, over arbitrary windows: every window the record has
    has an accepting certificate for the query's own value. -/
def Complete (Γm : PositionalMonoid M) (Γ : Factoring.Commitment (prefixGrowth Entry) Comm)
    (Op : Comm → (blk : Block) → M blk.1 (blk.1 + blk.2) → Prop)
    (finalize : ∀ {a b : Nat}, M a b → Val)
    (q : (a b : Nat) → (w : Record Entry) → a ≤ b → b ≤ w.length → Val) : Prop :=
  ∀ (w : Record Entry) (a b : Nat) (hab : a ≤ b) (hb : b ≤ w.length),
    ∃ c : Cert M, Verify Γm Op finalize (Γ.C w) a b c (q a b w hab hb)

/-- A summary that arises as *some* accepted opening's recombination, over
    *some* record — the raw material `NonOverRevealing` compares. -/
def Realized (Γm : PositionalMonoid M) (Γ : Factoring.Commitment (prefixGrowth Entry) Comm)
    (Op : Comm → (blk : Block) → M blk.1 (blk.1 + blk.2) → Prop)
    {a b : Nat} (m : M a b) : Prop :=
  ∃ (w : Record Entry) (c : Cert M) (hcons : Consecutive (c.map Sigma.fst) a)
    (heq : a + sumLen c = b), (∀ p ∈ c, Op (Γ.C w) p.1 p.2) ∧ recombine Γm c a b hcons heq = m

/-- **The named property (the over-revealing condition).** The
    verifier's decision is exactly what its summaries are: two realized
    summaries of the *same* window that the finalizer cannot distinguish
    really are the same summary. A scheme whose finalizer hides genuine
    structure the verifier compares fails this, and is excluded — named,
    stated once, used exactly where the extraction needs it (the empty,
    split, and width-one locality laws below), never hidden. -/
def NonOverRevealing (Γm : PositionalMonoid M) (Γ : Factoring.Commitment (prefixGrowth Entry) Comm)
    (Op : Comm → (blk : Block) → M blk.1 (blk.1 + blk.2) → Prop)
    (finalize : ∀ {a b : Nat}, M a b → Val) : Prop :=
  ∀ (a b : Nat) (m m' : M a b), Realized Γm Γ Op m → Realized Γm Γ Op m' →
    finalize m = finalize m' → m = m'

/-- A finalizer injective at every window is non-over-revealing outright —
    the `Realized` restriction is slack it never needs. This is the case of
    a verifier that compares the summaries themselves (the compact range's
    peak list, `Log.PositionalWindow.compactFinalize`). -/
theorem nonOverRevealing_of_injective (Γm : PositionalMonoid M) (Γ : Factoring.Commitment (prefixGrowth Entry) Comm)
    (Op : Comm → (blk : Block) → M blk.1 (blk.1 + blk.2) → Prop)
    (finalize : ∀ {a b : Nat}, M a b → Val)
    (hinj : ∀ {a b : Nat} (m m' : M a b), finalize m = finalize m' → m = m') :
    NonOverRevealing Γm Γ Op finalize :=
  fun _ _ m m' _ _ h => hinj m m' h

section Extraction

variable (Γm : PositionalMonoid M) (Γ : Factoring.Commitment (prefixGrowth Entry) Comm)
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
  have hnil := hsound w a a (Nat.le_refl a) ha [] (finalize (Γm.e a))
    (verify_nil Γm Γ Op finalize a w)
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
  have hqeq := hsound w a c (Nat.le_trans hab hbc) hc (c1 ++ c2) _ hVerifyApp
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
    (`Log.Positional`) derives the rest, exactly as the boundary theorem's shape
    calls for. -/
theorem h_isLocalHom (hloc : QueryLocal q) (hsound : Sound Γm Γ Op finalize q)
    (hcomp : Complete Γm Γ Op finalize q) (hfaithful : NonOverRevealing Γm Γ Op finalize) :
    IsLocalPositionalHom Γm (h Γm Γ Op finalize q hcomp) :=
  IsLocalPositionalHom.of_localAtOne Γm _
    (h_empty Γm Γ Op finalize q hsound hcomp hfaithful)
    (h_split Γm Γ Op finalize q hsound hcomp hfaithful)
    (h_localAtOne Γm Γ Op finalize q hcomp hfaithful hloc)

/-- **The boundary theorem.** From any scheme of this shape — a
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

/-- **The boundary theorem, as a fold**: the query is a
    *finalized positional fold* — `representation` plus
    `Log.Positional.isLocalHom_iff_fold`. -/
theorem representation_fold (hloc : QueryLocal q) (hsound : Sound Γm Γ Op finalize q)
    (hcomp : Complete Γm Γ Op finalize q) (hfaithful : NonOverRevealing Γm Γ Op finalize) :
    ∃ μ : PositionalMeasure M Entry, ∀ (w : Record Entry) (a b : Nat) (hab : a ≤ b)
      (hb : b ≤ w.length), q a b w hab hb = finalize (positionalFold Γm μ w a b hab hb) := by
  obtain ⟨hh, hhh, hq⟩ := representation Γm Γ Op finalize q hloc hsound hcomp hfaithful
  obtain ⟨μ, hμ⟩ := (isLocalHom_iff_fold Γm hh).mp hhh
  exact ⟨μ, fun w a b hab hb => by rw [hq, ← hμ w a b hab hb]⟩

end Extraction

/-! ## The boundary at the flat monoid

At a monoid that forgets positions every window's summary has one type, so
the finalizer can be asked to tell apart the summaries of one-entry windows
at different positions (`UnitNonOverRevealing`). Under that and the
boundary theorem's own `NonOverRevealing`, a scheme whose query reads only
its window's contents is a finalized flat fold: one measure, the same at
every position (`representation_flat`). The same-window `NonOverRevealing`
does not suffice alone: it never compares a one-entry window at position `i`
with one at position `0`, which is the comparison that makes the extracted
measure position-blind. Some such comparison is needed, since the
conclusion fixes the scheme's own monoid and finalizer: summaries that carry
positions the finalizer discards need not be a flat fold over that monoid. -/

section Flat

variable {M' : Type}

/-- **Non-over-revealing across one-entry windows.** Two realized summaries
    of one-entry windows, at any two positions, that the finalizer cannot
    tell apart are the same summary: the summaries of single entries do not
    hide where those entries sit. -/
def UnitNonOverRevealing (Γflat : FoldMonoid M') (Γ : Factoring.Commitment (prefixGrowth Entry) Comm)
    (Op : Comm → (blk : Block) → M' → Prop) (finalize : ∀ {_ _ : Nat}, M' → Val) : Prop :=
  ∀ (i j : Nat) (m m' : M'), @Realized _ _ (fun _ _ => M') (flat Γflat) Γ Op i (i + 1) m →
    @Realized _ _ (fun _ _ => M') (flat Γflat) Γ Op j (j + 1) m' →
    @finalize i (i + 1) m = @finalize j (j + 1) m' → m = m'

/-- **The boundary theorem at the flat monoid.** A scheme of the boundary
    theorem's shape over a monoid that forgets positions, whose query reads
    only its window's contents (`hblind`), not over-revealing, and whose
    finalizer tells apart the summaries of one-entry windows at any two
    positions, has a query that is a finalized flat fold. The measure is the
    extracted summary of a one-entry record; the one-entry hypothesis
    identifies it with the extracted summary of the same entry at any
    position. -/
theorem representation_flat (Γflat : FoldMonoid M') (Γ : Factoring.Commitment (prefixGrowth Entry) Comm)
    (Op : Comm → (blk : Block) → M' → Prop) (finalize : ∀ {_ _ : Nat}, M' → Val)
    (q : (a b : Nat) → (w : Record Entry) → a ≤ b → b ≤ w.length → Val)
    (hblind : ∀ (a b a' b' : Nat) (w w' : Record Entry) (hab : a ≤ b) (hb : b ≤ w.length)
      (hab' : a' ≤ b') (hb' : b' ≤ w'.length), slice w a b = slice w' a' b' →
        q a b w hab hb = q a' b' w' hab' hb')
    (hsound : Sound (flat Γflat) Γ Op @finalize q) (hcomp : Complete (flat Γflat) Γ Op @finalize q)
    (hfaithful : NonOverRevealing (flat Γflat) Γ Op @finalize)
    (hunit : UnitNonOverRevealing Γflat Γ Op @finalize) :
    ∃ μ' : Entry → M', ∀ (w : Record Entry) (a b : Nat) (hab : a ≤ b) (hb : b ≤ w.length),
      q a b w hab hb = @finalize a b (rangeFold Γflat μ' w a b) := by
  have hloc : QueryLocal q := fun a b w w' hab hb hb' hs => hblind a b a b w w' hab hb hab hb' hs
  let hh := h (flat Γflat) Γ Op @finalize q hcomp
  have hhom : IsLocalPositionalHom (flat Γflat) hh :=
    h_isLocalHom (flat Γflat) Γ Op @finalize q hloc hsound hcomp hfaithful
  refine ⟨fun e => hh 0 1 [e] (Nat.zero_le 1) (Nat.le_refl 1), fun w a b hab hb => ?_⟩
  have hμ : measureOf hh = fun _ e => hh 0 1 [e] (Nat.zero_le 1) (Nat.le_refl 1) := by
    funext i e
    have hr : i + 1 ≤ (List.replicate (i + 1) e).length := by simp
    refine hunit i 0 _ _
      (h_realized (flat Γflat) Γ Op @finalize q hcomp i (i + 1) _ (Nat.le_succ i) hr)
      (h_realized (flat Γflat) Γ Op @finalize q hcomp 0 1 [e] (Nat.zero_le 1) (Nat.le_refl 1)) ?_
    show @finalize i (i + 1) (hh i (i + 1) _ (Nat.le_succ i) hr)
      = @finalize 0 1 (hh 0 1 [e] (Nat.zero_le 1) (Nat.le_refl 1))
    rw [h_finalize (flat Γflat) Γ Op @finalize q hcomp i (i + 1) _ (Nat.le_succ i) hr,
      h_finalize (flat Γflat) Γ Op @finalize q hcomp 0 1 [e] (Nat.zero_le 1) (Nat.le_refl 1)]
    apply hblind
    rw [slice_one _ hr, slice_one [e] (Nat.le_refl 1)]
    simp
  rw [← positionalFold_flat Γflat _ w hab hb, ← hμ, positionalFold_measureOf (flat Γflat) hhom,
    h_finalize (flat Γflat) Γ Op @finalize q hcomp a b w hab hb]

end Flat

/-! ## The position-aware compact range

`mergePeaksFuel` above refutes a merge that reads only peak SIZES. Here the
merge reads real POSITIONS: `Sibling` checks genuine dyadic alignment (using
a peak's own recorded offset) before combining two peaks, not size alone.
The resulting structure *is* a `PositionalMonoid`: `compactMonoid` below
constructs it, generic in a digest type and a combine function, and
`compactRange_shape_varies` exhibits a genuinely window-varying witness of
the compact-range shape (unlike `parity`, whose carrier ignores the window
entirely). `NoAdjacentSiblings` rules out the *obvious* way to blow up the
summary (no run of same-size adjacent peaks survives uncombined); the count
itself is bounded in the section after this one, "The compact range's size
bound", at `2 * Nat.log2 (b - a) + 1` peaks.

Associativity is the genuine content: `op x y`'s "carry" from adjacent
same-size aligned peaks can cascade — combining `x`'s tail with `y`'s head
may create a new peak that is itself a sibling of `x`'s *next* peak, and so
on — and two different association orders run this cascade against
differently-shaped intermediate lists. The two orders provably reach the
same final answer, but *why* is a genuine fact about the rewrite system
"merge an adjacent sibling pair," not a bookkeeping identity: at most one
merge is ever available at a given adjacent position (parity rules out two
overlapping redexes, `sibling_not_both`), so any two ways of applying
available merges to the same starting list commute and converge to the same
irreducible result — confluence, proved below from scratch (`confluence`)
since this Mathlib-free codebase carries no general rewriting library, then
specialized to the merge step (`MergeStep`) and used to close `assoc`. -/

/-- Two blocks are **siblings**: adjacent, equal size, and the pair's own
    combined start is aligned to twice that size — exactly the two children
    of the next dyadic level's node, the pair `mergePeaksFuel` merged on
    size alone without ever checking this. -/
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
    the fact `mergeStep_disjoint` below builds on. -/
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
    — what `mergePeaksFuel` lacks: a real alignment check (`Sibling`,
    using the blocks' own recorded offsets), not a size match. -/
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

/-- `Consecutive` un-appends: the inverse of `consecutive_append`. -/
theorem consecutive_append_inv : ∀ (l1 l2 : List Block) (a : Nat), Consecutive (l1 ++ l2) a →
    Consecutive l1 a ∧ Consecutive l2 (a + (l1.map Prod.snd).sum)
  | [], l2, a, h => ⟨trivial, by simpa using h⟩
  | blk :: rest, l2, a, h => by
      obtain ⟨hoff, hrest⟩ := h
      obtain ⟨ih1, ih2⟩ := consecutive_append_inv rest l2 (a + blk.2) hrest
      refine ⟨⟨hoff, ih1⟩, ?_⟩
      have hsum : a + ((blk :: rest).map Prod.snd).sum = (a + blk.2) + (rest.map Prod.snd).sum := by
        simp only [List.map_cons, List.sum_cons]; omega
      rwa [hsum]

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

/-- A compact range of `[a, b)`, carrying a digest of type `D` at each
    peak: `ValidCompact`'s own witness type. -/
abbrev CompactRange (D : Type) (a b : Nat) := {l : List (Block × D) // ValidCompact l a b}

/-- The empty compact range, of the empty window `[a, a)`. -/
def compactE (D : Type) (a : Nat) : CompactRange D a a := ⟨[], ValidCompact.nil a⟩

/-- **The compact range's own composition.** Reverse `x` into a stack ending
    at `b`, insert `y`'s blocks one at a time — `insertMerge` carries where
    alignment permits, `foldInsertMerge_preserves` is why the result is a
    genuine compact range of `[a, c)`. -/
def compactOp (comb : D → D → D) {a b c : Nat} (x : CompactRange D a b) (y : CompactRange D b c) :
    CompactRange D a c :=
  ⟨(y.1.foldl (insertMerge comb) x.1.reverse).reverse,
    foldInsertMerge_preserves comb y.1 (s := x.1.reverse) (a := a) (y := b) (c := c)
      (by rw [List.reverse_reverse]; exact x.2) y.2⟩

theorem compactOp_id_left (comb : D → D → D) {a b : Nat} (y : CompactRange D a b) :
    compactOp comb (compactE D a) y = y := by
  apply Subtype.ext
  show (y.1.foldl (insertMerge comb) ([] : List (Block × D)).reverse).reverse = y.1
  rw [List.reverse_nil]
  obtain ⟨_, _, _, _, _, hns⟩ := y.2
  rw [foldl_insertMerge_self comb y.1 hns, List.reverse_reverse]

theorem compactOp_id_right (comb : D → D → D) {a b : Nat} (x : CompactRange D a b) :
    compactOp comb x (compactE D b) = x := by
  apply Subtype.ext
  show (([] : List (Block × D)).foldl (insertMerge comb) x.1.reverse).reverse = x.1
  rw [List.foldl_nil, List.reverse_reverse]

/-! ### Associativity, via confluence

`compactOp`'s two association orders run the merge cascade against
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

/-! ### `compactOp` reaches the confluent normal form

`insertMerge_reaches`/`foldInsertMerge_reaches` show `compactOp`'s own
computation *is* a genuine `RTC (MergeStep comb)` reduction from the raw
concatenation; `mergeStep_irreducible` shows a `ValidCompact` list admits no
further step; together with `mergeStep_confluent` and context-closure
(`RTC.append_left`/`RTC.append_right`, list `++` unaffected) they give
`compactOp`'s associativity: both association orders reach the same
irreducible normal form from `x.1 ++ y.1 ++ z.1`. -/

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

/-- **The fold-level reduction.** `compactOp`'s own computation — the
    `insertMerge` cascade folded over the second range's blocks — is a
    genuine `RTC (MergeStep comb)` reduction from the raw concatenation of
    the two ranges' block lists. -/
theorem foldInsertMerge_reaches :
    ∀ (l2 s : List (Block × D)) {a y c : Nat}, ValidCompact s.reverse a y → ValidCompact l2 y c →
      RTC (MergeStep comb) (s.reverse ++ l2) (l2.foldl (insertMerge comb) s).reverse
  | [], s, a, y, c, _, _ => by simpa using RTC.refl (s.reverse)
  | (blk, d) :: tl, s, a, y, c, hs, hl2 => by
      obtain ⟨hoff, hpos, halign, htl⟩ := ValidCompact_cons_inv hl2
      have hsposb : ∀ blk ∈ s.map Prod.fst, blk.2 > 0 := by
        intro blk' hblk'
        exact hs.2.2.2.1 blk' (by rw [List.map_reverse, List.mem_reverse]; exact hblk')
      have hstep1 := insertMerge_reaches comb s hsposb (blk, d)
      have hstep1' : RTC (MergeStep comb) (s.reverse ++ [(blk, d)] ++ tl)
          ((insertMerge comb s (blk, d)).reverse ++ tl) := by
        simpa using RTC.append_right comb hstep1 tl
      have hs2 := insertMerge_preserves comb s (d := d) hs hpos halign hoff
      have hstep2 := foldInsertMerge_reaches tl (insertMerge comb s (blk, d)) hs2 htl
      have hchain := RTC.trans hstep1' hstep2
      have hlisteq : s.reverse ++ [(blk, d)] ++ tl = s.reverse ++ ((blk, d) :: tl) := by simp
      rw [hlisteq] at hchain
      simpa [List.foldl_cons] using hchain

/-- **`compactOp` reaches from the raw concatenation.** `x.1 ++ y.1` reduces
    to `(compactOp comb x y).1` by a genuine `RTC (MergeStep comb)` chain. -/
theorem compactOp_reaches {a b c : Nat} (x : CompactRange D a b) (y : CompactRange D b c) :
    RTC (MergeStep comb) (x.1 ++ y.1) (compactOp comb x y).1 := by
  have := foldInsertMerge_reaches comb y.1 x.1.reverse (a := a) (y := b) (c := c)
    (by rw [List.reverse_reverse]; exact x.2) y.2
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

/-- **`compactOp` is associative.** Both association orders reach an
    irreducible list from the same starting concatenation `x.1 ++ y.1 ++
    z.1` — `compactOp_reaches` chained with context-closure on one side,
    `foldInsertMerge_preserves`'s own `NoAdjacentSiblings` making both ends
    irreducible — so `mergeStep_confluent` forces them equal. -/
theorem compactOp_assoc {a b c d : Nat} (x : CompactRange D a b) (y : CompactRange D b c)
    (z : CompactRange D c d) :
    compactOp comb (compactOp comb x y) z = compactOp comb x (compactOp comb y z) := by
  apply Subtype.ext
  have hleft : RTC (MergeStep comb) (x.1 ++ y.1 ++ z.1) (compactOp comb (compactOp comb x y) z).1 := by
    have h1 : RTC (MergeStep comb) (x.1 ++ y.1) (compactOp comb x y).1 := compactOp_reaches comb x y
    have h2 : RTC (MergeStep comb) ((x.1 ++ y.1) ++ z.1) ((compactOp comb x y).1 ++ z.1) :=
      RTC.append_right comb h1 z.1
    have h3 : RTC (MergeStep comb) ((compactOp comb x y).1 ++ z.1) (compactOp comb (compactOp comb x y) z).1 :=
      compactOp_reaches comb (compactOp comb x y) z
    have := RTC.trans h2 h3
    simpa [List.append_assoc] using this
  have hright : RTC (MergeStep comb) (x.1 ++ y.1 ++ z.1) (compactOp comb x (compactOp comb y z)).1 := by
    have h1 : RTC (MergeStep comb) (y.1 ++ z.1) (compactOp comb y z).1 := compactOp_reaches comb y z
    have h2 : RTC (MergeStep comb) (x.1 ++ (y.1 ++ z.1)) (x.1 ++ (compactOp comb y z).1) :=
      RTC.append_left comb h1 x.1
    have h3 : RTC (MergeStep comb) (x.1 ++ (compactOp comb y z).1) (compactOp comb x (compactOp comb y z)).1 :=
      compactOp_reaches comb x (compactOp comb y z)
    have := RTC.trans h2 h3
    simpa [List.append_assoc] using this
  obtain ⟨_, _, _, _, _, hnsLeft⟩ := (compactOp comb (compactOp comb x y) z).2
  obtain ⟨_, _, _, _, _, hnsRight⟩ := (compactOp comb x (compactOp comb y z)).2
  obtain ⟨w, hw1, hw2⟩ := mergeStep_confluent comb hleft hright
  have he1 := RTC_irreducible_eq comb (mergeStep_irreducible comb hnsLeft) hw1
  have he2 := RTC_irreducible_eq comb (mergeStep_irreducible comb hnsRight) hw2
  rw [← he1, he2]

/-- **The compact range is a `PositionalMonoid`.** `compactOp`'s
    associativity and `compactE`'s identity laws, assembled — the
    obligation a genuinely window-varying carrier posed, discharged over the
    ordered-position scoping this module's own `PositionalMonoid` already
    carries. -/
def compactMonoid (comb : D → D → D) : PositionalMonoid (CompactRange D) where
  op := compactOp comb
  e := compactE D
  assoc := fun _ _ _ x y z => compactOp_assoc comb x y z
  id_left := fun _ x => compactOp_id_left comb x
  id_right := fun _ x => compactOp_id_right comb x

/-- The measure placing one entry's own digest at its own position, as a
    singleton compact range — the generating arrows `compactMonoid`'s own
    fold recombines. -/
def compactMeasure (leafOf : Entry → D) : PositionalMeasure (CompactRange D) Entry :=
  fun i e => ⟨[((i, 1), leafOf e)], by
    have hcons : Consecutive (([((i, 1), leafOf e)] : List (Block × D)).map Prod.fst) i :=
      ⟨rfl, trivial⟩
    have hsum : ((([((i, 1), leafOf e)] : List (Block × D)).map Prod.fst).map Prod.snd).sum
        = (i + 1) - i := by simp
    have hpos : ∀ blk ∈ (([((i, 1), leafOf e)] : List (Block × D)).map Prod.fst), blk.2 > 0 := by
      intro blk hblk; simp at hblk; subst hblk; omega
    have halign : ∀ blk ∈ (([((i, 1), leafOf e)] : List (Block × D)).map Prod.fst), Aligned blk := by
      intro blk hblk; simp at hblk; subst hblk; exact Or.inr ⟨0, i, by simp⟩
    exact ⟨Nat.le_succ i, hcons, hsum, hpos, halign, trivial⟩⟩

/-- **Strictness, the shape a genuinely window-varying carrier takes.**
    `parity_not_induced`'s witness varies its *value* with position over a
    carrier that is still `flat` (the same type at every window);
    `compactMonoid`'s carrier varies its *shape*: the type `CompactRange
    Bool a b` itself is not the same at every window, so no single
    `FoldMonoid` — whose own carrier `flat` always sets to one fixed type —
    could ever stand in for it. Two adjacent windows exhibit it concretely,
    with the same record and the same combine, `Bool.xor`: `[0, 3)`'s fold
    carries two peaks (`2` and `1` do not merge, `1` odd), `[0, 4)`'s
    carries one (the merge cascades all the way up) — a fact about the
    *carrier itself*, checked by `decide` on the underlying lists' own
    lengths, not about any particular digest values. -/
theorem compactRange_shape_varies (w : Record Bool) (hw : 4 ≤ w.length) :
    (positionalFold (compactMonoid Bool.xor) (compactMeasure id) w 0 3 (by omega)
        (by omega)).1.length = 2 ∧
    (positionalFold (compactMonoid Bool.xor) (compactMeasure id) w 0 4 (by omega)
        hw).1.length = 1 := by
  have h3 : positionalFold (compactMonoid Bool.xor) (compactMeasure id) w 0 3 (by omega) (by omega)
      = compactOp Bool.xor (compactOp Bool.xor (compactMeasure id 0 (w[0]'(by omega)))
          (compactMeasure id 1 (w[1]'(by omega)))) (compactMeasure id 2 (w[2]'(by omega))) := by
    rw [positionalFold_eq_aux (n := 3)]
    show positionalFoldAux (compactMonoid Bool.xor) (compactMeasure id) w 0 3 _ = _
    rfl
  have h4 : positionalFold (compactMonoid Bool.xor) (compactMeasure id) w 0 4 (by omega) hw
      = compactOp Bool.xor (compactOp Bool.xor (compactOp Bool.xor
          (compactMeasure id 0 (w[0]'(by omega))) (compactMeasure id 1 (w[1]'(by omega))))
          (compactMeasure id 2 (w[2]'(by omega)))) (compactMeasure id 3 (w[3]'(by omega))) := by
    rw [positionalFold_eq_aux (n := 4)]
    show positionalFoldAux (compactMonoid Bool.xor) (compactMeasure id) w 0 4 _ = _
    rfl
  constructor
  · rw [h3]; cases w[0]'(by omega) <;> cases w[1]'(by omega) <;> cases w[2]'(by omega) <;> decide
  · rw [h4]
    cases w[0]'(by omega) <;> cases w[1]'(by omega) <;> cases w[2]'(by omega) <;>
      cases w[3]'(by omega) <;> decide

/-! ### Why a compact summary reads positions: translation invariance

A fold over a monoid of raw entries gives two windows holding the same
entries the same summary, wherever the windows sit. The compact range does
not: its peaks are the aligned dyadic blocks tiling the window's absolute
positions. The windows `[0, 2)` and `[1, 3)` of `[false, false, false]` hold
the same two entries, but the first is one aligned block of size two, one
peak, and the second starts at an odd position, two peaks of size one. So no
monoid, measure and finalizer over raw entries yields even the number of
peaks of a window's compact range (`peak_count_not_flat`), whatever operation
merges them. -/

/-- `[0, 2)` of `[false, false, false]` is one aligned block: one peak. -/
theorem compact_peaks_0_2 :
    (positionalFold (compactMonoid Bool.xor) (compactMeasure id) ([false, false, false] : Record Bool)
      0 2 (by decide) (by decide)).1.length = 1 := by
  rw [positionalFold_eq_aux (n := 2)]
  decide +kernel

/-- `[1, 3)` of `[false, false, false]` starts at an odd position: two peaks. -/
theorem compact_peaks_1_3 :
    (positionalFold (compactMonoid Bool.xor) (compactMeasure id) ([false, false, false] : Record Bool)
      1 3 (by decide) (by decide)).1.length = 2 := by
  rw [positionalFold_eq_aux (a := 1) (n := 2)]
  decide +kernel

/-- **No position-blind fold determines the compact range's peak count.**
    There is no monoid `Γm`, measure `μ` on raw entries, and finalizer `f`
    whose fold over a window's entries gives the number of peaks of that
    window's compact range: `[0, 2)` and `[1, 3)` of `[false, false, false]`
    hold the same entries and have one peak and two. -/
theorem peak_count_not_flat :
    ¬ ∃ (M : Type) (Γm : Log.FoldMonoid M) (μ : Bool → M) (f : M → Nat),
        ∀ (w : Record Bool) (a b : Nat) (hab : a ≤ b) (hb : b ≤ w.length),
          f (Log.foldAll Γm μ (slice w a b)) =
            (positionalFold (compactMonoid Bool.xor) (compactMeasure id) w a b hab hb).1.length := by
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
(`Sibling`'s own alignment clause is the fact `mergePeaksFuel` lacked):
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
powers of two, of length at most the head's exponent plus one
(`desc_two_pow_le`); the ascent contributes at most one block per exponent
below the summit. `compact_count_aux` carries the head's exponent `i` as a
credit — `length + i ≤ 2 · log₂(width) + 1` — which is exactly what makes
the ascending step close under `log2_mono` alone.

**The bound is `2 · Nat.log2 (b - a) + 1`, the `+1`-form
`Log.Window.greedyAux_length_bound` proves for the greedy cover**
(`binaryCover.count` pads it to `+ 2`). It is NOT the prefix form
`Nat.log2 (b - a) + 1`: `compact_count_not_prefix_form` exhibits `[1, 15)`
with six peaks against `Nat.log2 14 + 1 = 4`. The prefix form does hold at
`a = 0` (`compactRange_prefix_le`, matching `binaryCover_prefix_bound`),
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
  rcases Nat.lt_trichotomy z.2 y.2 with hlt | heq | hgt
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

/-- **The count, with the head's exponent as credit.** For a compact range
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
      rcases Nat.lt_trichotomy y.2 x.2 with hlt | heq | hgt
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

theorem compactRange_length_le {a b : Nat} (x : CompactRange D a b) :
    x.1.length ≤ 2 * Nat.log2 (b - a) + 1 :=
  x.2.length_le

/-- **The prefix form, at `a = 0`: `log₂ b + 1`**, matching
    `Log.Window.binaryCover_prefix_bound`. A block at offset `0` is
    even-aligned, so the whole range descends from its head. -/
theorem compactRange_prefix_le {b : Nat} (x : CompactRange D 0 b) :
    x.1.length ≤ Nat.log2 b + 1 := by
  obtain ⟨_, hcons, hsum, hpos, halign, hns⟩ := x.2
  have hlen : x.1.length = (x.1.map Prod.fst).length := by simp
  cases hl : x.1.map Prod.fst with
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
    sum is bounded by the head's own size, and adding the head keeps the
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
            rcases Nat.lt_trichotomy blk1.2 blk2.2 with hlt | heq | hgt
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

end PositionalBoundary
end Log
