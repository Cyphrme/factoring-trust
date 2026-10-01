import Log.CompactRange

/-!
# Log.PositionalBoundary — strictness and the boundary theorem

The positional class is strictly wider than the flat one, and the boundary
theorem says how wide it is: any sound, complete, non-over-revealing scheme
over arbitrary windows answers a query that is a finalized local positional
homomorphism (`representation`). Recombination is **definitional** in the
scheme shape below, not a hypothesis on an arbitrary verifier, and the
over-revealing condition (`NonOverRevealing`) is a **named property** of
schemes, used exactly where the proof needs it.

`Sound` takes `a ≤ b` and `b ≤ w.length` as hypotheses rather than asking its
conclusion to manufacture them; `sound_unsatisfiable`, stated against the
existential alternative, is why: that shape holds for no scheme at all, the
empty certificate accepting window `[a, a)` for every `a` regardless of
`w.length`. `representation` is stated over this `Sound`, and it applies:
`Log.PositionalWindow.sound_of_openingSound` discharges `Sound` for that
module's construction from its `OpeningSound` alone,
`complete_of_openingCompleteOn` its `Complete`, and
`compactWindow_representation` there instantiates the theorem at
`compactMonoid` (`Log.CompactRange`).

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
It is the smallest witness that the inclusion is strict: some local
positional homomorphism is not a monoid homomorphism in disguise. That a
real summary lives in the gap is `peak_count_not_flat` (`Log.CompactRange`):
no flat fold determines a compact range's peak count.

## The boundary theorem

The scheme shape: a certificate is a `Cert M` — a list
of *opened ranges*, each an offset/length block paired with its own
position-typed summary (`Σ blk : Block, M blk.1 (blk.1 + blk.2)`, the same
shape `Log.PositionalWindow`'s own certificate entry uses) — and
acceptance (`Verify`) is defined, not hypothesized, to factor through `Γm`'s
own `op`/`e` recombining the tiling. The theorem concerns schemes whose
acceptance recombines the opened summaries through the positional monoid
(`Verify`); a scheme whose acceptance has another shape, such as a succinct
argument checked against the root, is outside it, and nothing here
constrains it. `recombine`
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
`NonOverRevealing`, and the general law comes for free. Read through
`Log.Positional.isLocalHom_iff_fold`, the conclusion is that formulation's
own phrasing: the query is a finalized positional fold.

No third hypothesis is needed: `QueryLocal` is not an addition either. It
is what "a window query" means, a query whose answer on `[a, b)` reads only
the entries in that window, not a fact about the extraction.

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

/-- **The verifier, recombination definitional.** Acceptance of a
    certificate for `[a, b)` is not an arbitrary predicate constrained by a
    further hypothesis: it *is* — by this definition — a tiling whose blocks
    all open against the commitment, recombined through `Γm`'s own `op`/`e`,
    and finalized. The theorem concerns schemes whose acceptance recombines
    the opened summaries through the positional monoid; a scheme whose
    acceptance has another shape, such as a succinct argument checked
    against the root, is outside it, and nothing here constrains it. -/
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

end PositionalBoundary
end Log
