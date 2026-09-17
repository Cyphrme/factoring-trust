import Witness.Coverage
import Instance.Window

/-!
# Witness.Positional — the positional generalization, spiked

`.ledger/state/positional-model.md` fixes the vocabulary ([PM3]/[PM3b]) and the
obligations ([PM4]) this file spikes against — read it before this module.
Time-boxed spike per `.scratch/reframe/prompts/X33-positional-spike.md`:
obligation 1 (Positional Bird, [PM4].1) is mechanized below; obligation 2
(Representation, [PM4].4) is stated precisely and reported blocked, with the
obstruction named in its own section.

## Obligation 1 — Positional Bird

`PositionalMonoid`, `PositionalMeasure` and `positionalFold` mechanize [PM3]'s
vocabulary directly: `M : Nat → Nat → Type` indexed by *absolute* start/end
positions (not merely width — [PM2]'s category has objects `Nat` and morphisms
typed by their endpoints, and a real block opening genuinely depends on where
it sits, not only on how wide it is). `positionalFoldAux` folds by peeling one
entry off the *right* of the window at a time (`a` fixed, the width `n`
increasing): this is not a stylistic choice but the only shape under which the
recursive step's type is definitionally the one the next case needs — `a + (n
+ 1)` unfolds, by `Nat.add`'s own recursion on its second argument, to
`(a + n) + 1` outright, so the composed value's type lines up with no
transport. Peeling from the *left* (as `Witness.Coverage`'s list induction
does) does not have this property here: `(a + 1) + n` and `a + (n + 1)` agree
only propositionally (`Nat.succ_add`), not by `rfl`, once the type of the
folded value is indexed by *both* endpoints rather than by a single
position-free `M`. This is the one place indices genuinely bite, and it is
squarely inside `positionalFoldAux`'s own definition, not in the theorem
below.

**The indexing detail, confirmed rather than assumed ([PM3b]).** A positional
homomorphism `h`'s width-one values `h i (i+1) w` are evaluated against a
*specific* `w` — unlike `Witness.Coverage.IsListHom`, whose defining equation
ranges over *every* record (`∀ xs ys`), so a fresh singleton `[e]` can always
be substituted in to isolate `e`'s own contribution. `h`'s own identity and
composition laws, taken alone, do **not** force `h i (i+1) w` to factor
through `w`'s entry at position `i` and nothing else — `h a b w :=
f (b) `op`⁻¹ f (a)`, for any `f : Nat → M` into an abelian group `(M, op,
e)`, satisfies both laws for every `w` while depending on no entry of `w` at
all (see `positional_hom_can_ignore_entries` below, mechanized as the
`XOR`-valued instance since it is the sharpest witness available without
assuming `M` has inverses in general). So the theorem below reconstructs `h`
from `fun i _ => h i (i+1) w` — a `PositionalMeasure` only in the sense that
its *type* is `Nat → Entry → M i (i+1)`, obtained by having it ignore the
`Entry` argument and close over `w` instead. That this measure need not be
sensitive to the entry it is handed is exactly the fact the counterexample
demonstrates, and it is what [PM3b]'s vocabulary should say plainly: **a
positional homomorphism is the fold of its own width-one values relative to
one fixed `w`; recovering a `w`-independent per-entry measure (one honest
readers would expect the vocabulary's `Entry → M` typing to promise) needs an
extra locality hypothesis this development does not have a use for and does
not assume.**

## Obligation 2 — Representation ([PM4].4)

Stated and reported blocked in its own section below, with the precise
obstruction: `Instance.Window.BlockOpener`/`OpeningSound` are typed over a
*position-free* `M : Type` (one summary type shared by every block,
regardless of where it sits), so no genuinely positional `M : Nat → Nat →
Type` can be extracted from an opening at all — the interface itself carries
no position-indexed codomain to extract *into*. The only positional structure
obtainable from the current interface is the degenerate one ([PM4].2's own
territory, explicitly out of scope for this spike), which the obstruction
section names without proving (per the dispatch's own "nothing else" scope).
-/

namespace Witness
namespace Positional

open EonEalm

variable {Entry : Type}

/-! ## The positional monoid ([PM3]) -/

/-- A *positional monoid*: `M : Nat → Nat → Type`, composition typed by shared
    endpoints, an identity at every position, and associativity/identity laws
    stated only where the types already agree — no relabeling needed, since
    `op (op x y) z` and `op x (op y z)` share the type `M a d` outright. -/
structure PositionalMonoid (M : Nat → Nat → Type) where
  /-- The composition `op : M a b → M b c → M a c`. -/
  op : {a b c : Nat} → M a b → M b c → M a c
  /-- The identity `e a : M a a`. -/
  e : (a : Nat) → M a a
  assoc : ∀ {a b c d : Nat} (x : M a b) (y : M b c) (z : M c d),
      op (op x y) z = op x (op y z)
  id_left : ∀ {a b : Nat} (x : M a b), op (e a) x = x
  id_right : ∀ {a b : Nat} (x : M a b), op x (e b) = x

variable {M : Nat → Nat → Type} (Γm : PositionalMonoid M)

/-- A *positional measure*: an entry's summary at its own position ([PM3]). -/
abbrev PositionalMeasure (M : Nat → Nat → Type) (Entry : Type) :=
  (i : Nat) → Entry → M i (i + 1)

/-! ## The positional fold ([PM3])

Folds by peeling entries off the *right*, one at a time, widening `n` rather
than shifting the left endpoint `a` — see the module doc for why that
direction is the one whose types line up by `rfl`. The bound `a + n ≤
w.length` is threaded explicitly (rather than defaulted at an out-of-range
position) precisely because there is no way to manufacture a junk value of
`M i (i + 1)` from a bare `PositionalMonoid` alone — unlike `Instance.
QueryProof.foldAll`'s position-free case, a positional codomain has no
"identity-shaped" filler at an arbitrary pair of positions. -/

/-- The positional fold over `[a, a + n)` of `w`, via `μ` — [PM3]'s positional
    fold, parameterized by width `n` rather than the raw endpoint so the
    recursive step's type is exactly the one `Nat.add`'s own unfolding
    supplies. -/
def positionalFoldAux (Γm : PositionalMonoid M) (μ : PositionalMeasure M Entry)
    (w : Record Entry) : (a n : Nat) → a + n ≤ w.length → M a (a + n)
  | a, 0, _ => Γm.e a
  | a, n + 1, hbound =>
      Γm.op (positionalFoldAux Γm μ w a n (by omega))
        (μ (a + n) (w.get ⟨a + n, by omega⟩))

/-- The positional fold over the window `[a, b)` of `w`, via `μ` — [PM3]'s
    `positionalFold`, in the `(a, b)` shape the vocabulary states it. -/
def positionalFold (Γm : PositionalMonoid M) (μ : PositionalMeasure M Entry)
    (w : Record Entry) (a b : Nat) (hab : a ≤ b) (hb : b ≤ w.length) : M a b :=
  (show a + (b - a) = b by omega) ▸
    positionalFoldAux Γm μ w a (b - a) (by omega)

/-! ## Positional homomorphisms ([PM3]) -/

/-- A *positional homomorphism*: `h`'s diagonal values are the identity, and
    `h` splits over any `a ≤ b ≤ c` the same way `op` does — [PM3]'s
    definition, stated for **every** `w`, exactly as `Witness.Coverage.
    IsListHom` states its own two equations for every pair of records. -/
def IsPositionalHom (h : (a b : Nat) → Record Entry → M a b) : Prop :=
  (∀ a w, h a a w = Γm.e a) ∧
    ∀ a b c w, a ≤ b → b ≤ c → h a c w = Γm.op (h a b w) (h b c w)

/-- **Positional Bird ([PM4].1), the width-indexed form.** A positional
    homomorphism `h`, evaluated at one fixed `w`, is the positional fold of
    its own width-one values relative to that `w` — the induction `Witness.
    Coverage.foldAll_eq_of_isListHom` runs, with the index `a` threaded
    through unchanged at every step and the width `n` playing the role that
    file's list-length induction plays. No entry-locality hypothesis is used
    or needed for this form; see the module doc for why one would be needed
    only to promote the resulting measure to a genuinely `w`-independent one,
    which this theorem does not claim. -/
theorem positionalFoldAux_eq_of_isPositionalHom
    (h : (a b : Nat) → Record Entry → M a b)
    (h0 : ∀ a w, h a a w = Γm.e a)
    (happ : ∀ a b c w, a ≤ b → b ≤ c → h a c w = Γm.op (h a b w) (h b c w))
    (w : Record Entry) (a n : Nat) (hbound : a + n ≤ w.length) :
    positionalFoldAux Γm (fun i (_ : Entry) => h i (i + 1) w) w a n hbound = h a (a + n) w := by
  induction n with
  | zero => exact (h0 a w).symm
  | succ n ih =>
      show Γm.op (positionalFoldAux Γm _ w a n (by omega)) (h (a + n) (a + n + 1) w)
        = h a (a + n + 1) w
      rw [ih (by omega)]
      exact (happ a (a + n) (a + n + 1) w (by omega) (by omega)).symm

/-- Transport of a `positionalFoldAux` value along a propositional width
    identification is inert: two calls at provably-equal widths agree
    regardless of which bound proof each carries (proof irrelevance) — the
    fact `positionalFold`'s own `(a, b)` cast needs, isolated as its own
    lemma so the `subst` it needs (on the *plain* variables `n`, `n'`, never
    on a compound `b - a`) is unproblematic. -/
theorem positionalFoldAux_width_cast (μ : PositionalMeasure M Entry) (w : Record Entry)
    (a n n' : Nat) (hnn' : n = n') (hbound : a + n ≤ w.length) (hbound' : a + n' ≤ w.length) :
    (congrArg (a + ·) hnn') ▸ positionalFoldAux Γm μ w a n hbound
      = positionalFoldAux Γm μ w a n' hbound' := by
  subst hnn'
  rfl

/-- **Positional Bird ([PM4].1), in `positionalFold`'s own `(a, b)` shape.**
    A direct corollary of `positionalFoldAux_eq_of_isPositionalHom`, transported
    along `a + (b - a) = b` via `positionalFoldAux_width_cast` — the one place
    this file inserts a propositional (not definitional) identification of
    endpoints, isolated to the wrapper rather than threaded through the
    induction itself. -/
theorem positionalFold_eq_of_isPositionalHom
    (h : (a b : Nat) → Record Entry → M a b)
    (h0 : ∀ a w, h a a w = Γm.e a)
    (happ : ∀ a b c w, a ≤ b → b ≤ c → h a c w = Γm.op (h a b w) (h b c w))
    (w : Record Entry) (a b : Nat) (hab : a ≤ b) (hb : b ≤ w.length) :
    positionalFold Γm (fun i (_ : Entry) => h i (i + 1) w) w a b hab hb = h a b w := by
  obtain ⟨n, rfl⟩ := Nat.le.dest hab
  exact (positionalFoldAux_width_cast Γm _ w a (a + n - a) n (Nat.add_sub_cancel_left a n)
        (by omega) (by omega)).trans
      (positionalFoldAux_eq_of_isPositionalHom Γm h h0 happ w a n (by omega))

/-! ## The indexing detail, mechanized: locality is not free

The XOR-valued instance below realizes the counterexample the module doc
names: a positional homomorphism whose width-one values ignore every entry of
`w`, over a two-element group so inverses (hence a clean closed form) are
available without assuming anything of a general `PositionalMonoid`. -/

/-- The two-element group `(Bool, xor, false)` — the position-free monoid the
    counterexample below erases positions into. -/
def xorMonoid : PositionalMonoid (fun _ _ => Bool) where
  op := fun x y => Bool.xor x y
  e := fun _ => false
  assoc := by intro _ _ _ _ x y z; simp
  id_left := by intro _ _ x; simp
  id_right := by intro _ _ x; simp

/-- **The counterexample.** For any `f : Nat → Bool`, `h a b w := f a xor f b`
    is a positional homomorphism (telescoping cancels `f b`'s two
    occurrences), regardless of `w` — so `h`'s width-one values never depend
    on any entry of `w`, and a positional homomorphism's defining laws alone
    do not force the locality [PM3]'s `Entry → M` typing would otherwise
    suggest. -/
theorem positional_hom_can_ignore_entries (f : Nat → Bool) :
    IsPositionalHom xorMonoid (fun a b (_ : Record Entry) => Bool.xor (f a) (f b)) := by
  constructor
  · intro a _; simp [xorMonoid]
  · intro a b c _ _ _
    show Bool.xor (f a) (f c) = Bool.xor (Bool.xor (f a) (f b)) (Bool.xor (f b) (f c))
    cases f a <;> cases f b <;> cases f c <;> rfl

/-! ## Obligation 2 — Representation ([PM4].4), stated and reported blocked

**The target, made precise.** From a scheme answering arbitrary windows
soundly through opened block summaries — `Instance.Window.BlockOpener`,
`Instance.Window.OpeningSound` (`:301`, `:286`) — extract a `PositionalMonoid`
`M` and an `h` with `IsPositionalHom Γm h`, so that every such scheme is one
of ours: its accepted certificate value at `[a, b)` equals `positionalFold Γm
μ w a b` for that `h`'s own single-entry measure. That is the theorem this
section would need to state and prove.

**Obstruction 1 — the interface's codomain carries no position.**
`Instance.Window.BlockOpener (Comm M : Type)`'s one field,
`openBlock : Comm → Block → M → Prop` (`:286`), types the opened value by a
single, ordinary `M : Type` — the *same* type for a block at offset `0` and
one at offset `10^9`. `OpeningSound` (`:301`) and `blockFold` (`:164`) inherit
this: nowhere in the interface does a block's own bounds select *which
type* its summary lives in. So there is nothing in `M` for a positional
extraction to read a position-indexed codomain *out of* — the only
`PositionalMonoid` constructible from this data is the one that forgets
positions entirely, `flatPositionalMonoid` below, which is [PM4].2's
territory (excluded from this spike) rather than a genuine instance of
[PM4].4's target. Closing [PM4].4 for real needs `Instance.Window` itself
generalized first — `BlockOpener`/`OpeningSound`/`blockFold` retyped over a
positional `M : Nat → Nat → Type` — which is a change to a file outside this
spike's surface, not a proof this file could carry regardless of effort.

**Obstruction 2 — [PM3]'s `h` is total where the fold is partial.** Even
granting a hypothetically-positional opener, [PM4].4 wants to *exhibit* a
positional homomorphism — a **total** `h : (a b : Nat) → Record Entry → M a
b`, per [PM3]'s own definition and `IsPositionalHom` above, with no side
condition on `a`, `b`, or `w`. The natural witness is `positionalFold`, but
`positionalFold` is not total: it is only ever defined given `a ≤ b` **and**
`b ≤ w.length` (`positionalFold`'s own two hypotheses above), because — as
`positionalFoldAux`'s own module doc already notes — a bare `PositionalMonoid`
supplies no junk value of `M a b` to fall back on when `a > b` or the window
runs past `w`. So even with a positional opener in hand, "extract a
positional homomorphism" cannot land on [PM3]'s literal total-`h` shape
without either (a) inventing junk values `M a b` has no obligation to supply,
or (b) relaxing `IsPositionalHom` itself to a partial notion, scoped to `a ≤
b ≤ w.length`, which is the more honest fix but is a correction to [PM3],
not a proof carried out against it. Positional Bird ([PM4].1) above never hit
this: it only ever *consumes* a total `h` handed to it, never *produces* one. -/

/-- **The only positional monoid extractable from the current interface.**
    Positions forgotten, `M' a b := M` for every `a b`, `op`/`e` inherited
    unchanged from the given `Instance.QueryProof.FoldMonoid` — exactly
    Obstruction 1's own witness that the degenerate embedding is the
    *ceiling* of what `Instance.Window.BlockOpener`'s position-free codomain
    can supply, not a step toward [PM4].4's genuine positional target. This is
    the one artifact of [PM4].2's shape this file states — a bridging
    construction, not a restatement of any of [PM4].2's own corollaries,
    which stay out of scope per the dispatch. -/
def flatPositionalMonoid {M : Type} (Γflat : Instance.QueryProof.FoldMonoid M) :
    PositionalMonoid (fun _ _ => M) where
  op := Γflat.op
  e := fun _ => Γflat.e
  assoc := fun x y z => Γflat.assoc x y z
  id_left := fun x => Γflat.id_left x
  id_right := fun x => Γflat.id_right x

end Positional
end Witness
