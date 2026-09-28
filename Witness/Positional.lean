import Witness.Coverage
import Instance.Window

/-!
# Witness.Positional — summaries typed by where they sit

The position-free development summarizes a window of a record by a value of
one type `M`, the same type wherever the window sits: `Instance.QueryProof.
FoldMonoid` supplies the combine, `foldAll`/`Witness.Grammar.rangeFold`/
`Instance.Window.blockFold` fold a measure `μ : Entry → M` over the window's
entries, and `Witness.Coverage.IsListHom` names the functions those folds
are — the monoid homomorphisms out of the free monoid `Record`. This module
types the summary by its endpoints instead: `M : Nat → Nat → Type`, with
`M a b` the summaries of the window `[a, b)`, and a composition `M a b → M b c
→ M a c` defined only for *adjacent* windows. A `FoldMonoid` is the case where
`M a b` does not depend on `a` or `b` (`flat`, below), so everything the
position-free development proves is recovered as a corollary (the
"Conservativity" section), and nothing it proves is changed.

**Why this structure and not another.** A bounded offline verifier that must
answer an *arbitrary* window `[a, c)` from summaries of blocks recombines them
under every way of splitting the window, so the recombination is associative
with the empty window as identity — but nothing forces the block at offset
`0` and the block at offset `10⁹` to carry summaries of the same type, and a
real scheme may well want them not to (a summary that carries its own
bounds, say). Associativity plus identity, with the endpoints kept in the
type, is exactly a category whose objects are positions and whose morphisms
are windows; forgetting the position collapses it to a monoid. That is
`PositionalMonoid`. Whether the wider class contains anything the monoid
case does not is a separate obligation this module neither claims nor
mechanizes.

## What is cited, what is proved, and what is this module's own

Three statements nest, and only the innermost is mechanized here.

1. **Bird's homomorphism lemma** (R.S. Bird, *An Introduction to the Theory of
   Lists*, PRG-56, 1986, §2.3, Lemma 1): a function on lists respecting `++`
   is a map then a reduce. It is the universal property of the free monoid
   — the one-object case of what follows — and `Witness.Coverage.
   foldAll_eq_of_isListHom` mechanizes it for this development's records.
2. **The categorical fact:** a functor out of a free category is determined by
   its values on the generating arrows. Standard mathematics, cited and not
   claimed; Bird's lemma is its one-object instance.
3. **This module's positional lemma** (`positionalFold_measureOf`): a local
   positional homomorphism is the positional fold of the per-entry measure it
   induces. It is an instance of (2) — the generating arrows are the
   width-one windows `[i, i + 1)`, one per position — strictly more general
   than (1), strictly less general than (2). It is mechanized *directly*, as
   the same induction `Witness.Coverage.foldAll_eq_of_isListHom` runs with the
   endpoints threaded through the types, rather than derived from (2): the
   derivation would need records-with-windows exhibited as that free
   category and a category-theory library imported into a package that
   deliberately stays Mathlib-free.

What *is* this module's own is not the lemma but two things around it: the
observation that (2)'s "determined by the generating arrows" does not come
for free once the summary may read the whole record — it needs the
**locality** condition, and the section "Locality is a condition, not a
consequence" mechanizes the separating witness — and the resulting
characterization: the local positional homomorphisms are *exactly* the
positional folds (`isLocalHom_iff_fold`), locality being necessary
(`positionalFold_isLocalHom`) as well as sufficient.

## Bounds-scoped, not total

A summary of `[a, b)` of `w` exists only when `a ≤ b ≤ w.length`. The
position-free fold never has to say so: `rangeFold` at an out-of-range window
silently folds a truncated slice, and `[]` folds to the identity `e`, which is
available at any window because there is only one type. A positional monoid
has no such junk value — there is no element of `M a b` a bare
`PositionalMonoid` is obliged to supply when `a > b`, nor of `M a b` for a `b`
past the record's end, and inventing one would put a value in the type that
no window has. So `Summary` takes the two bounds as arguments, `positionalFold`
is defined only under them, and every law in `IsLocalPositionalHom` is stated
under them. Two consequences are worth stating up front. A total `h : (a b :
Nat) → Record Entry → M a b` is *not* the right shape for a positional
homomorphism, because the fold — the canonical witness any representation
result has to exhibit — cannot be made total without junk. And in the window
construction, the presence side condition `blk.1 + blk.2 ≤ w.length` stops
being a conjunct alongside the summary's value and becomes the precondition
under which the summary has a type at all (see the interface sketch at the
end of the module).

## Where the indices bite, and where they do not

`positionalFoldAux` folds `[a, a + n)` by peeling entries off the *right*,
widening `n` with `a` fixed. This is the one direction whose recursive step
needs no transport: `a + (n + 1)` unfolds to `(a + n) + 1` by `Nat.add`'s own
recursion on its second argument, so the composed value's type is
definitionally the one the next case wants. Peeling from the left, as the
list induction of `Witness.Coverage` does, would put the value at `(a + 1) +
n` against a goal at `a + (n + 1)`, equal only propositionally. The
reconstruction lemma inherits this and needs no cast anywhere in its
induction. The indices bite by necessity in exactly one place: the fold's own
split law `positionalFoldAux_add`, whose two sides live at `a + (n + m)` and
`(a + n) + m`. `castEnd` names that transport; every lemma about it is
`subst` then `rfl`, and a cast along a proof whose two sides are already
definitionally equal reduces away by Lean's K-like reduction for `Eq`, which
is what lets `positionalFold_split` close with `rfl` after the rewrites.
-/

namespace Witness
namespace Positional

open EonEalm
open Instance.QueryProof
open Witness.Grammar

variable {Entry : Type}

/-! ## Slices

Locality has to say "the entries `[a, b)` covers", and the position-free
development already has two spellings of that list: `rangeFold` takes then
drops, `blockFold` drops then takes. `slice` fixes the first, so that
`rangeFold` is literally `foldAll` over a slice (`rangeFold_eq_foldAll_slice`,
by `rfl`), and `positionalFold_flat_blockFold` bridges to the second once. The
lemmas are the four facts about slices the rest of the module needs: an empty
window is `[]`, the whole record is one slice, adjacent slices concatenate,
and a window grows on the right by one entry. -/

/-- The entries of `w` in the window `[a, b)`, framed take-then-drop exactly as
    `Witness.Grammar.rangeFold` frames the entries it folds, so `rangeFold` is
    `foldAll` over a slice by `rfl` (`rangeFold_eq_foldAll_slice`). -/
def slice (w : Record Entry) (a b : Nat) : Record Entry := (w.take b).drop a

theorem rangeFold_eq_foldAll_slice {M : Type} (Γm : FoldMonoid M) (μ : Entry → M)
    (w : Record Entry) (a b : Nat) : rangeFold Γm μ w a b = foldAll Γm μ (slice w a b) := rfl

theorem slice_self (w : Record Entry) (a : Nat) : slice w a a = [] :=
  List.drop_eq_nil_of_le (by rw [List.length_take]; omega)

theorem slice_full (w : Record Entry) : slice w 0 w.length = w := by
  simp [slice]

theorem slice_append (w : Record Entry) {a b c : Nat} (hab : a ≤ b) (hbc : b ≤ c)
    (hc : c ≤ w.length) : slice w a c = slice w a b ++ slice w b c := by
  unfold slice
  have hsplit : w.take c = w.take b ++ (w.take c).drop b := by
    have := List.take_append_drop b (w.take c)
    rw [List.take_take, Nat.min_eq_left hbc] at this
    exact this.symm
  calc (w.take c).drop a = (w.take b ++ (w.take c).drop b).drop a := by rw [← hsplit]
    _ = (w.take b).drop a ++ (w.take c).drop b :=
        List.drop_append_of_le_length (by rw [List.length_take]; omega)

theorem slice_succ (w : Record Entry) {a b : Nat} (hab : a ≤ b) (hb : b < w.length) :
    slice w a (b + 1) = slice w a b ++ [w[b]] := by
  unfold slice
  rw [List.take_add_one, List.drop_append_of_le_length (by rw [List.length_take]; omega),
    List.getElem?_eq_getElem hb]
  rfl

theorem slice_one (w : Record Entry) {i : Nat} (h : i < w.length) : slice w i (i + 1) = [w[i]] := by
  rw [slice_succ w (Nat.le_refl i) h, slice_self, List.nil_append]

theorem slice_replicate_one (i : Nat) (e : Entry) :
    slice (List.replicate (i + 1) e) i (i + 1) = [e] := by
  rw [slice_one _ (by simp), List.getElem_replicate]

/-! ## The positional monoid, the positional measure, the window summary -/

/-- A *positional monoid*: `M : Nat → Nat → Type`, composition typed by shared
    endpoints, an identity at every position, and associativity/identity laws
    stated only where the types already agree *and the positions are
    ordered* — no relabeling needed for the types, since `op (op x y) z` and
    `op x (op y z)` share the type `M a d` outright, but the ordering
    hypotheses (`a ≤ b`, `b ≤ c`, `c ≤ d` for `assoc`; `a ≤ b` for the
    identity laws) are genuine extra content: `Nat`'s truncating subtraction
    means a carrier built from the *width* `b - a` (a counting or
    concatenation carrier, say) is not free to behave sensibly on a
    disordered window like `M 5 2`, where `2 - 5 = 0` collapses to the same
    width as the *empty* window `M 5 5`. Stating the laws unconditionally
    forces every such carrier to supply a value there anyway, and the
    identity laws (which the disordered case still has to satisfy) then pin
    that value down to a projection — the obstruction found trying to build
    a carrier that genuinely varies with the window. Scoping the laws to
    ordered positions
    removes the obligation to have any opinion on a window that is not one:
    the same stance `Summary`'s partiality already takes (module doc,
    "Bounds-scoped, not total"). Every existing use in this development
    composes only along windows that are already ordered by construction —
    `positionalFoldAux_add`'s three points are `a ≤ a + n ≤ a + (n + m)`, and
    every certificate concatenation in `Witness.PositionalBoundary` and
    `Instance.PositionalWindow` chains through `Consecutive`-laid-out
    ranges — so the hypotheses are supplied by `omega` from context at every
    call site and nothing proved over these laws is lost. A `FoldMonoid`
    is the instance whose carrier ignores both positions (`flat`, whose laws
    hold unconditionally and simply discard the new hypotheses); a genuinely
    positional instance may carry different summaries at different
    offsets. -/
structure PositionalMonoid (M : Nat → Nat → Type) where
  /-- The composition `op : M a b → M b c → M a c`. -/
  op : {a b c : Nat} → M a b → M b c → M a c
  /-- The identity `e a : M a a`. -/
  e : (a : Nat) → M a a
  assoc : ∀ {a b c d : Nat} (_hab : a ≤ b) (_hbc : b ≤ c) (_hcd : c ≤ d)
      (x : M a b) (y : M b c) (z : M c d), op (op x y) z = op x (op y z)
  id_left : ∀ {a b : Nat} (_hab : a ≤ b) (x : M a b), op (e a) x = x
  id_right : ∀ {a b : Nat} (_hab : a ≤ b) (x : M a b), op x (e b) = x

variable {M : Nat → Nat → Type} (Γm : PositionalMonoid M)

/-- A *positional measure*: an entry's summary at its own position — the
    values on the width-one windows `[i, i + 1)`, which are the generating
    arrows every other window's summary is composed from. -/
abbrev PositionalMeasure (M : Nat → Nat → Type) (Entry : Type) :=
  (i : Nat) → Entry → M i (i + 1)

/-- A *window summary*: a value of `M a b` for the window `[a, b)` of `w`,
    defined only where the window exists, `a ≤ b ≤ w.length`. The two bound
    proofs are arguments and not side conditions because a positional monoid
    supplies no value of `M a b` for a window the record does not have (see
    the module doc, "Bounds-scoped, not total"); proof irrelevance makes a
    summary's value independent of *which* proofs it is handed. -/
abbrev Summary (M : Nat → Nat → Type) (Entry : Type) :=
  (a b : Nat) → (w : Record Entry) → a ≤ b → b ≤ w.length → M a b

/-! ## Transport along the end index

The one piece of index plumbing the development needs. `castEnd` moves a
summary along a proof that two end indices agree; each lemma about it is
`subst` then `rfl`, and a `castEnd` along a proof whose sides are already
definitionally equal is definitionally the identity (K-like reduction for
`Eq`), which is what keeps the casts out of every statement a reader sees:
they appear only inside `positionalFold`'s definition and the width-form
lemmas that unfold it. -/

/-- Transport a summary along a propositional identification of its end index. -/
def castEnd {a b b' : Nat} (h : b = b') (x : M a b) : M a b' := h ▸ x

theorem castEnd_castEnd {a b b' b'' : Nat} (h : b = b') (h' : b' = b'') (x : M a b) :
    castEnd h' (castEnd (M := M) h x) = castEnd (h.trans h') x := by
  subst h; subst h'; rfl

theorem castEnd_op_right {a b c c' : Nat} (h : c = c') (x : M a b) (y : M b c) :
    castEnd h (Γm.op x y) = Γm.op x (castEnd h y) := by
  subst h; rfl

/-! ## The positional fold

`positionalFoldAux` is the fold in width form, `[a, a + n)`, the shape whose
recursion needs no transport (module doc, "Where the indices bite");
`positionalFold` is the same fold in the `[a, b)` shape the vocabulary states
it in, one `castEnd` away. The two lemmas after them are the fold's own
algebra — it splits at any interior position (`positionalFold_split`, the
positional `foldAll_append`) and it reads only the slice it covers
(`positionalFold_local`) — which together are exactly the three laws of
`IsLocalPositionalHom`, so the fold is a local positional homomorphism
(`positionalFold_isLocalHom`). That direction is what makes locality
*necessary*: a condition on homomorphisms that the fold itself failed would
carve out a class strictly smaller than the folds. -/

/-- The positional fold over `[a, a + n)` of `w`, peeling entries off the
    right: `a` is fixed and the width `n` grows, so the composed value's type
    `M a (a + n + 1)` is definitionally the one the case needs. The bound is
    threaded rather than defaulted because there is no value of `M i (i + 1)`
    to default to at a position the record does not have. -/
def positionalFoldAux (μ : PositionalMeasure M Entry) (w : Record Entry) :
    (a n : Nat) → a + n ≤ w.length → M a (a + n)
  | a, 0, _ => Γm.e a
  | a, n + 1, hbound =>
      Γm.op (positionalFoldAux μ w a n (by omega)) (μ (a + n) (w[a + n]'(by omega)))

/-- The positional fold over the window `[a, b)` of `w`, via `μ`: the
    composition, in order, of `μ i w[i]` for `a ≤ i < b`. Defined only for
    `a ≤ b ≤ w.length`. -/
def positionalFold (μ : PositionalMeasure M Entry) (w : Record Entry) (a b : Nat)
    (hab : a ≤ b) (hb : b ≤ w.length) : M a b :=
  castEnd (show a + (b - a) = b by omega) (positionalFoldAux Γm μ w a (b - a) (by omega))

theorem castEnd_positionalFoldAux (μ : PositionalMeasure M Entry) (w : Record Entry)
    {a n n' : Nat} (hnn' : n = n') (h : a + n = a + n')
    (hb : a + n ≤ w.length) (hb' : a + n' ≤ w.length) :
    castEnd h (positionalFoldAux Γm μ w a n hb) = positionalFoldAux Γm μ w a n' hb' := by
  subst hnn'; rfl

theorem positionalFold_eq_aux (μ : PositionalMeasure M Entry) (w : Record Entry) (a n : Nat)
    (hab : a ≤ a + n) (hb : a + n ≤ w.length) :
    positionalFold Γm μ w a (a + n) hab hb = positionalFoldAux Γm μ w a n hb :=
  castEnd_positionalFoldAux Γm μ w (Nat.add_sub_cancel_left a n) _ _ _

/-- The positional fold of a width-one window is exactly the measure's own
    value there — the base case any extraction reduces to (used by
    `Witness.PositionalBoundary`'s strictness witness). -/
theorem positionalFold_one (μ : PositionalMeasure M Entry) (w : Record Entry) (i : Nat)
    (hw : i < w.length) :
    positionalFold Γm μ w i (i + 1) (Nat.le_succ i) hw = μ i (w[i]'hw) := by
  rw [positionalFold_eq_aux Γm μ w i 1 (Nat.le_succ i) hw]
  exact Γm.id_left (Nat.le_succ i) _

theorem positionalFold_eq_castEnd_aux (μ : PositionalMeasure M Entry) (w : Record Entry)
    {a b : Nat} (hab : a ≤ b) (hb : b ≤ w.length) (n : Nat) (h : a + n = b) :
    positionalFold Γm μ w a b hab hb = castEnd h (positionalFoldAux Γm μ w a n (h ▸ hb)) := by
  subst h
  exact positionalFold_eq_aux Γm μ w a n hab hb

/-- Over the empty record every window is empty, so its positional fold is the
    same whatever the measure. -/
theorem positionalFold_nil (μ μ' : PositionalMeasure M Entry) {a b : Nat}
    (hab : a ≤ b) (hb : b ≤ ([] : Record Entry).length) :
    positionalFold Γm μ [] a b hab hb = positionalFold Γm μ' [] a b hab hb := by
  have h : a + 0 = b := by simp at hb; omega
  rw [positionalFold_eq_castEnd_aux Γm μ [] hab hb 0 h,
    positionalFold_eq_castEnd_aux Γm μ' [] hab hb 0 h]
  rfl

theorem castEnd_op_measure (μ : PositionalMeasure M Entry) (w : Record Entry) {a p q : Nat}
    (hpq : p = q) (x : M a p) (hp : p < w.length) (hq : q < w.length) :
    castEnd (congrArg (· + 1) hpq) (Γm.op x (μ p (w[p]'hp)))
      = Γm.op (castEnd hpq x) (μ q (w[q]'hq)) := by
  subst hpq; rfl

/-- The fold's split law in width form — the one statement in the module
    whose two sides genuinely live at different indices, `a + (n + m)` against
    `(a + n) + m`, hence the one `castEnd` a reader meets in a statement. -/
theorem positionalFoldAux_add (μ : PositionalMeasure M Entry) (w : Record Entry) (a n m : Nat)
    (hb : a + (n + m) ≤ w.length) :
    positionalFoldAux Γm μ w a (n + m) hb
      = castEnd (Nat.add_assoc a n m)
          (Γm.op (positionalFoldAux Γm μ w a n (by omega))
            (positionalFoldAux Γm μ w (a + n) m (by omega))) := by
  induction m with
  | zero =>
      show positionalFoldAux Γm μ w a n hb
        = Γm.op (positionalFoldAux Γm μ w a n hb) (Γm.e (a + n))
      exact (Γm.id_right (Nat.le_add_right a n) _).symm
  | succ m ih =>
      show Γm.op (positionalFoldAux Γm μ w a (n + m) (by omega))
          (μ (a + (n + m)) (w[a + (n + m)]'(by omega)))
        = castEnd (Nat.add_assoc a n (m + 1))
            (Γm.op (positionalFoldAux Γm μ w a n (by omega))
              (Γm.op (positionalFoldAux Γm μ w (a + n) m (by omega))
                (μ (a + n + m) (w[a + n + m]'(by omega)))))
      rw [ih (by omega), ← Γm.assoc (Nat.le_add_right a n) (Nat.le_add_right (a + n) m) (by omega)]
      exact (castEnd_op_measure Γm μ w (Nat.add_assoc a n m) _ _ _).symm

/-- **The fold splits at any interior position** — the positional
    `foldAll_append`. In the `[a, b)` shape both sides have type `M a c`
    outright, so the cast of `positionalFoldAux_add` is discharged inside the
    proof and never reaches the statement. -/
theorem positionalFold_split (μ : PositionalMeasure M Entry) (w : Record Entry) {a b c : Nat}
    (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ w.length) :
    positionalFold Γm μ w a c (Nat.le_trans hab hbc) hc
      = Γm.op (positionalFold Γm μ w a b hab (Nat.le_trans hbc hc))
          (positionalFold Γm μ w b c hbc hc) := by
  obtain ⟨n, rfl⟩ := Nat.le.dest hab
  obtain ⟨m, rfl⟩ := Nat.le.dest hbc
  rw [positionalFold_eq_castEnd_aux Γm μ w _ _ (n + m) (Nat.add_assoc a n m).symm,
    positionalFoldAux_add, castEnd_castEnd, positionalFold_eq_aux, positionalFold_eq_aux]
  rfl

theorem positionalFoldAux_local (μ : PositionalMeasure M Entry) (w w' : Record Entry)
    (a n : Nat) (hb : a + n ≤ w.length) (hb' : a + n ≤ w'.length)
    (hs : slice w a (a + n) = slice w' a (a + n)) :
    positionalFoldAux Γm μ w a n hb = positionalFoldAux Γm μ w' a n hb' := by
  induction n with
  | zero => rfl
  | succ n ih =>
      have hs1 : slice w a (a + n + 1) = slice w' a (a + n + 1) := hs
      rw [slice_succ w (Nat.le_add_right a n) (by omega),
        slice_succ w' (Nat.le_add_right a n) (by omega)] at hs1
      obtain ⟨hs', he⟩ := List.append_inj' hs1 rfl
      show Γm.op (positionalFoldAux Γm μ w a n (by omega)) (μ (a + n) (w[a + n]'(by omega)))
        = Γm.op (positionalFoldAux Γm μ w' a n (by omega)) (μ (a + n) (w'[a + n]'(by omega)))
      rw [ih (by omega) (by omega) hs', List.singleton_inj.mp he]

/-- **The fold is local:** two records agreeing on `[a, b)` fold to the same
    summary there. Locality's necessity, in the form `isLocalHom_iff_fold`
    uses. -/
theorem positionalFold_local (μ : PositionalMeasure M Entry) (w w' : Record Entry) {a b : Nat}
    (hab : a ≤ b) (hb : b ≤ w.length) (hb' : b ≤ w'.length)
    (hs : slice w a b = slice w' a b) :
    positionalFold Γm μ w a b hab hb = positionalFold Γm μ w' a b hab hb' := by
  obtain ⟨n, rfl⟩ := Nat.le.dest hab
  rw [positionalFold_eq_aux, positionalFold_eq_aux]
  exact positionalFoldAux_local Γm μ w w' a n hb hb' hs

/-! ## Local positional homomorphisms, and the reconstruction

`IsLocalPositionalHom` is the target class, the positional `IsListHom`. Its
first two laws are the ones a homomorphism out of the windows-of-a-record
category must satisfy — empty window to identity, adjacent split to `op` —
and they are the only two the position-free notion has an analogue of. The
third, **locality**, has no position-free analogue because `IsListHom`'s
defining equation `h (xs ++ ys) = h xs ⊕ h ys` ranges over *every* pair of
records, so a singleton `[e]` can always be substituted in to isolate `e`'s
own contribution; a window summary is evaluated against one record, so its
two laws relate windows *within* that record and say nothing about how the
summary varies *across* records. Without locality, the values `h i (i + 1) w`
need not factor through `w[i]`: the next section exhibits a summary
satisfying both other laws that reads an entry outside its window and is the
fold of no positional measure (`leak_not_fold`). With it, `measureOf h` is a
genuine per-entry measure — `measureOf h i e` is the summary of `[i, i + 1)`
in *any* record holding `e` at `i` — and `positionalFold_measureOf`
reconstructs `h` from it for every record and every window at once.

Locality need only be *assumed* at width one: `IsLocalPositionalHom.
of_localAtOne` derives the full law from the other two laws plus locality of
the width-one values, by the reconstruction itself. That is the cheapest form
a later extraction has to establish, and the form the definition would take
if minimality of hypotheses mattered more than reading as the paper's
sentence does. -/

/-- A *local positional homomorphism*: a window summary that sends the empty
    window to the identity, splits at any interior position the way `op`
    composes, and depends on a record only through the entries the window
    covers. All three laws are bounds-scoped. -/
structure IsLocalPositionalHom (h : Summary M Entry) : Prop where
  /-- The empty window is the identity. -/
  empty : ∀ (a : Nat) (w : Record Entry) (ha : a ≤ w.length), h a a w (Nat.le_refl a) ha = Γm.e a
  /-- A window splits at any interior position the way `op` composes. -/
  split : ∀ (a b c : Nat) (w : Record Entry) (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ w.length),
    h a c w (Nat.le_trans hab hbc) hc
      = Γm.op (h a b w hab (Nat.le_trans hbc hc)) (h b c w hbc hc)
  /-- **Locality.** A window's summary depends only on the entries it covers. -/
  locality : ∀ (a b : Nat) (w w' : Record Entry) (hab : a ≤ b) (hb : b ≤ w.length)
    (hb' : b ≤ w'.length), slice w a b = slice w' a b → h a b w hab hb = h a b w' hab hb'

/-- Locality at width one only: the summary of `[i, i + 1)` depends on the
    record only through `w[i]`. Weaker than `IsLocalPositionalHom.locality`
    on its face, equivalent to it given the other two laws
    (`IsLocalPositionalHom.of_localAtOne`). -/
def LocalAtOne (h : Summary M Entry) : Prop :=
  ∀ (i : Nat) (w w' : Record Entry) (hw : i < w.length) (hw' : i < w'.length),
    w[i] = w'[i] → h i (i + 1) w (Nat.le_succ i) hw = h i (i + 1) w' (Nat.le_succ i) hw'

theorem IsLocalPositionalHom.localAtOne {h : Summary M Entry} (hh : IsLocalPositionalHom Γm h) :
    LocalAtOne h := fun i w w' hw hw' he =>
  hh.locality i (i + 1) w w' (Nat.le_succ i) hw hw' (by rw [slice_one w hw, slice_one w' hw', he])

/-- The per-entry measure a summary induces: `e`'s summary at position `i` is
    the summary of the width-one window `[i, i + 1)` in a record holding `e`
    there. Under locality any such record gives the same value; `replicate`
    is the one that can be built from `e` alone, with no other entry assumed
    to exist. Without locality this would be a measure in type only — which
    is exactly the defect the earlier, record-relative reconstruction had. -/
def measureOf (h : Summary M Entry) : PositionalMeasure M Entry :=
  fun i e => h i (i + 1) (List.replicate (i + 1) e) (Nat.le_succ i) (by simp)

/-- The reconstruction in width form, from the three laws separately, with
    locality assumed only at width one: this is the induction
    `Witness.Coverage.foldAll_eq_of_isListHom` runs, the start `a` fixed and
    the width `n` playing the list length's role. The `succ` step is the one
    place locality is used, to replace `measureOf h`'s `replicate` record by
    `w` itself at the width-one window `[a + n, a + n + 1)`. -/
theorem positionalFoldAux_measureOf (h : Summary M Entry)
    (h0 : ∀ (a : Nat) (w : Record Entry) (ha : a ≤ w.length), h a a w (Nat.le_refl a) ha = Γm.e a)
    (happ : ∀ (a b c : Nat) (w : Record Entry) (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ w.length),
      h a c w (Nat.le_trans hab hbc) hc
        = Γm.op (h a b w hab (Nat.le_trans hbc hc)) (h b c w hbc hc))
    (hloc : LocalAtOne h) (w : Record Entry) (a n : Nat) (hb : a + n ≤ w.length) :
    positionalFoldAux Γm (measureOf h) w a n hb = h a (a + n) w (Nat.le_add_right a n) hb := by
  induction n with
  | zero => exact (h0 a w hb).symm
  | succ n ih =>
      show Γm.op (positionalFoldAux Γm (measureOf h) w a n (by omega))
          (measureOf h (a + n) (w[a + n]'(by omega)))
        = h a (a + n + 1) w (Nat.le_add_right a (n + 1)) hb
      rw [ih (by omega)]
      have hone : measureOf h (a + n) (w[a + n]'(by omega))
          = h (a + n) (a + n + 1) w (Nat.le_succ _) hb :=
        hloc (a + n) _ w (by simp) hb (List.getElem_replicate _)
      rw [hone]
      exact (happ a (a + n) (a + n + 1) w (Nat.le_add_right a n) (Nat.le_succ _) hb).symm

/-- **The positional lemma.** A local positional homomorphism is the
    positional fold of the per-entry measure it induces — for every record
    and every window, not relative to any one record. The instance of the
    free-category universal property this development mechanizes for itself
    (module doc, "What is cited"). -/
theorem positionalFold_measureOf {h : Summary M Entry} (hh : IsLocalPositionalHom Γm h)
    (w : Record Entry) {a b : Nat} (hab : a ≤ b) (hb : b ≤ w.length) :
    positionalFold Γm (measureOf h) w a b hab hb = h a b w hab hb := by
  obtain ⟨n, rfl⟩ := Nat.le.dest hab
  rw [positionalFold_eq_aux]
  exact positionalFoldAux_measureOf Γm h hh.empty hh.split hh.localAtOne w a n hb

/-- Every positional fold is a local positional homomorphism — the converse
    direction, and the reason locality is the *right* condition rather than
    merely a sufficient one. -/
theorem positionalFold_isLocalHom (μ : PositionalMeasure M Entry) :
    IsLocalPositionalHom Γm (fun a b w hab hb => positionalFold Γm μ w a b hab hb) where
  empty := fun a w ha => positionalFold_eq_aux Γm μ w a 0 (Nat.le_refl a) ha
  split := fun _ _ _ w hab hbc hc => positionalFold_split Γm μ w hab hbc hc
  locality := fun _ _ w w' hab hb hb' hs => positionalFold_local Γm μ w w' hab hb hb' hs

/-- **The characterization.** The local positional homomorphisms are exactly
    the positional folds. The condition can be weakened by nothing that
    admits a non-fold (the forward direction would fail) and strengthened by
    nothing that excludes a fold (the backward direction would fail). -/
theorem isLocalHom_iff_fold (h : Summary M Entry) :
    IsLocalPositionalHom Γm h
      ↔ ∃ μ : PositionalMeasure M Entry, ∀ (w : Record Entry) (a b : Nat) (hab : a ≤ b)
          (hb : b ≤ w.length), positionalFold Γm μ w a b hab hb = h a b w hab hb := by
  constructor
  · exact fun hh => ⟨measureOf h, fun w _ _ hab hb => positionalFold_measureOf Γm hh w hab hb⟩
  · rintro ⟨μ, hμ⟩
    have : h = fun a b w hab hb => positionalFold Γm μ w a b hab hb := by
      funext a b w hab hb; exact (hμ w a b hab hb).symm
    rw [this]
    exact positionalFold_isLocalHom Γm μ

/-- Locality propagates from width one to every window, given the other two
    laws: both `h a b w` and `h a b w'` are the fold of `measureOf h`, and the
    fold is local. -/
theorem IsLocalPositionalHom.of_localAtOne (h : Summary M Entry)
    (h0 : ∀ (a : Nat) (w : Record Entry) (ha : a ≤ w.length), h a a w (Nat.le_refl a) ha = Γm.e a)
    (happ : ∀ (a b c : Nat) (w : Record Entry) (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ w.length),
      h a c w (Nat.le_trans hab hbc) hc
        = Γm.op (h a b w hab (Nat.le_trans hbc hc)) (h b c w hbc hc))
    (hloc : LocalAtOne h) : IsLocalPositionalHom Γm h where
  empty := h0
  split := happ
  locality := fun a b w w' hab hb hb' hs => by
    obtain ⟨n, rfl⟩ := Nat.le.dest hab
    rw [← positionalFoldAux_measureOf Γm h h0 happ hloc w a n hb,
      ← positionalFoldAux_measureOf Γm h h0 happ hloc w' a n hb']
    exact positionalFoldAux_local Γm (measureOf h) w w' a n hb hb' hs

/-! ## Locality is a condition, not a consequence

Two witnesses, because the first is the one a reader reaches for and it does
not do the job. Both live over the two-element group `(Bool, xor, false)`,
the sharpest carrier available without assuming inverses of a general
positional monoid.

**The telescope** `h a b w := f a xor f b` satisfies the empty and split
laws for every `w` (telescoping cancels `f b`), reads *no* entry of `w`, and
so shows that the two laws do not force a summary to read its record. But a
summary that ignores its record depends on the slice trivially — it *is*
local — and is the fold of the constant measure `μ i _ := f i xor f (i + 1)`
(`telescope_eq_positionalFold`). It separates nothing: a witness that
distinguishes "the laws force locality" from "they do not" must read an
entry *outside* its window.

**The leak** does. `leak a b w` reads `w[0]` from every window whose start is
odd: it satisfies the empty and split laws for every record (`leak_empty`,
`leak_split`), and it is the fold of no positional measure whatever
(`leak_not_fold`): at the window `[1, 2)` of `[false, true]` and of `[true,
true]` any fold returns `μ 1 true` twice, while `leak` returns `false` and
`true`. By the positional lemma it therefore cannot be local
(`leak_not_local`). So locality is a genuine third condition, not a
consequence of the first two, and the reconstruction's per-entry measure is
earned by it and by nothing weaker. -/

/-- The two-element group `(Bool, xor, false)` with positions forgotten. -/
def xorMonoid : PositionalMonoid (fun _ _ => Bool) where
  op := fun x y => Bool.xor x y
  e := fun _ => false
  assoc := by intros; simp
  id_left := by intros; simp
  id_right := by intros; simp

/-- The telescope `f a xor f b`: satisfies the empty and split laws by
    cancellation and reads no entry at all. -/
def telescope (f : Nat → Bool) : Summary (fun _ _ => Bool) Entry :=
  fun a b _ _ _ => Bool.xor (f a) (f b)

/-- The telescope is a positional fold, of the constant measure
    `μ i _ := f i xor f (i + 1)` — so ignoring the record does not separate
    the laws from locality. -/
theorem telescope_eq_positionalFold (f : Nat → Bool) (w : Record Entry) {a b : Nat}
    (hab : a ≤ b) (hb : b ≤ w.length) :
    positionalFold xorMonoid (fun i (_ : Entry) => Bool.xor (f i) (f (i + 1))) w a b hab hb
      = telescope f a b w hab hb := by
  obtain ⟨n, rfl⟩ := Nat.le.dest hab
  rw [positionalFold_eq_aux]
  induction n with
  | zero => show false = Bool.xor (f a) (f a); simp
  | succ n ih =>
      show Bool.xor (positionalFoldAux xorMonoid _ w a n (by omega))
          (Bool.xor (f (a + n)) (f (a + n + 1))) = Bool.xor (f a) (f (a + n + 1))
      rw [ih (by omega) (by omega)]
      show Bool.xor (Bool.xor (f a) (f (a + n))) (Bool.xor (f (a + n)) (f (a + n + 1)))
        = Bool.xor (f a) (f (a + n + 1))
      cases f a <;> cases f (a + n) <;> cases f (a + n + 1) <;> rfl

/-- The entry at position `0`, or `false` when there is none. -/
def peek (w : Record Bool) : Bool := w[0]?.getD false

/-- The separating witness: `f a w xor f b w` with `f i w := peek w` at odd
    `i` and `false` at even `i`, so every window with an odd start reads
    position `0` whether or not it covers it. -/
def leak : Summary (fun _ _ => Bool) Bool :=
  fun a b w _ _ =>
    Bool.xor (if a % 2 = 1 then peek w else false) (if b % 2 = 1 then peek w else false)

theorem leak_empty (a : Nat) (w : Record Bool) (ha : a ≤ w.length) :
    leak a a w (Nat.le_refl a) ha = xorMonoid.e a := by
  show Bool.xor _ _ = false
  simp

theorem leak_split (a b c : Nat) (w : Record Bool) (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ w.length) :
    leak a c w (Nat.le_trans hab hbc) hc
      = xorMonoid.op (a := a) (b := b) (c := c) (leak a b w hab (Nat.le_trans hbc hc))
          (leak b c w hbc hc) := by
  unfold leak
  show Bool.xor _ _ = Bool.xor (Bool.xor _ _) (Bool.xor _ _)
  generalize (if a % 2 = 1 then peek w else false) = x
  generalize (if b % 2 = 1 then peek w else false) = y
  generalize (if c % 2 = 1 then peek w else false) = z
  cases x <;> cases y <;> cases z <;> rfl

/-- **The separation.** `leak` is the positional fold of no positional
    measure: the window `[1, 2)` of `[false, true]` and of `[true, true]`
    holds the same entry, so any fold gives both the same summary, and `leak`
    gives them different ones. -/
theorem leak_not_fold :
    ¬ ∃ μ : PositionalMeasure (fun _ _ => Bool) Bool,
      ∀ (w : Record Bool) (a b : Nat) (hab : a ≤ b) (hb : b ≤ w.length),
        positionalFold xorMonoid μ w a b hab hb = leak a b w hab hb := by
  rintro ⟨μ, hμ⟩
  have h1 := hμ [false, true] 1 2 (by decide) (by decide)
  have h2 := hμ [true, true] 1 2 (by decide) (by decide)
  rw [positionalFold_eq_castEnd_aux xorMonoid μ _ _ _ 1 rfl] at h1 h2
  change Bool.xor false (μ 1 true) = false at h1
  change Bool.xor false (μ 1 true) = true at h2
  exact Bool.false_ne_true (h1.symm.trans h2)

/-- Hence `leak` is not local, by the positional lemma: a local `leak` would
    be a fold. The two other laws hold (`leak_empty`, `leak_split`), so this
    is locality failing on its own. -/
theorem leak_not_local : ¬ IsLocalPositionalHom xorMonoid leak :=
  fun hh => leak_not_fold
    ⟨measureOf leak, fun w _ _ hab hb => positionalFold_measureOf xorMonoid hh w hab hb⟩

/-! ## Conservativity — forgetting position returns the position-free results

`flat` reads a `FoldMonoid` as a positional monoid whose carrier ignores both
positions. Under it the positional fold *is* the position-free window fold —
`rangeFold` in the take-then-drop framing (`positionalFold_flat`),
`blockFold` in the drop-then-take one (`positionalFold_flat_blockFold`) — and
a list homomorphism, read as a window summary through its slice
(`ofListHom`), is a local positional homomorphism (`ofListHom_isLocalHom`)
whose induced measure is `fun e => h [e]` (`measureOf_ofListHom`). Bird's
lemma for this development, `Witness.Coverage.foldAll_eq_of_isListHom`,
then comes back as a corollary of the positional lemma — the `example` at the
end of the section checks that the statement recovered is *identical* to the
one `Witness.Coverage` proves, and the proof here runs no induction on the
record of its own: it specializes `positionalFold_measureOf` to `flat` and
the whole-record window `[0, w.length)`. Nothing the position-free
development proves is restated or changed; it is the one-object case.

The flat case has one property the positional class does not require, and
it is the precise sense in which the class is wider: a list homomorphism's
window summaries are *translation-invariant* — `ofListHom h a b w` depends on
`slice w a b` alone, not on `a` — and its measure `fun e => h [e]` is the same
at every position. A local positional homomorphism may carry a different
monoid at every position and a measure that reads the position. Whether
anything of interest lives in that gap is not this module's claim. -/

/-- A `FoldMonoid` as a positional monoid with positions forgotten. -/
def flat {M : Type} (Γflat : FoldMonoid M) : PositionalMonoid (fun _ _ => M) where
  op := Γflat.op
  e := fun _ => Γflat.e
  assoc := fun _ _ _ x y z => Γflat.assoc x y z
  id_left := fun _ x => Γflat.id_left x
  id_right := fun _ x => Γflat.id_right x

theorem positionalFoldAux_flat {M : Type} (Γflat : FoldMonoid M) (μ : Entry → M)
    (w : Record Entry) (a n : Nat) (hb : a + n ≤ w.length) :
    positionalFoldAux (flat Γflat) (fun _ e => μ e) w a n hb
      = foldAll Γflat μ (slice w a (a + n)) := by
  induction n with
  | zero =>
      show Γflat.e = foldAll Γflat μ (slice w a a)
      rw [slice_self, foldAll_nil]
  | succ n ih =>
      show Γflat.op (positionalFoldAux (flat Γflat) (fun _ e => μ e) w a n (by omega))
          (μ (w[a + n]'(by omega))) = foldAll Γflat μ (slice w a (a + n + 1))
      rw [ih (by omega), slice_succ w (Nat.le_add_right a n) (by omega), foldAll_append,
        foldAll_singleton]

/-- Under `flat`, the positional fold is `Witness.Grammar.rangeFold`. -/
theorem positionalFold_flat {M : Type} (Γflat : FoldMonoid M) (μ : Entry → M)
    (w : Record Entry) {a b : Nat} (hab : a ≤ b) (hb : b ≤ w.length) :
    positionalFold (flat Γflat) (fun _ e => μ e) w a b hab hb = rangeFold Γflat μ w a b := by
  obtain ⟨n, rfl⟩ := Nat.le.dest hab
  rw [positionalFold_eq_aux, positionalFoldAux_flat]
  rfl

/-- Under `flat`, the positional fold of a present block is
    `Instance.Window.blockFold` — the bridge a positional window construction
    uses to recover the flat `Instance.Window` scheme as its position-forgotten case. -/
theorem positionalFold_flat_blockFold {M : Type} (Γflat : FoldMonoid M) (μ : Entry → M)
    (w : Record Entry) (blk : Instance.Window.Block) (hp : blk.1 + blk.2 ≤ w.length) :
    positionalFold (flat Γflat) (fun _ e => μ e) w blk.1 (blk.1 + blk.2) (Nat.le_add_right _ _) hp
      = Instance.Window.blockFold Γflat μ w blk := by
  rw [positionalFold_flat]
  show foldAll Γflat μ ((w.take (blk.1 + blk.2)).drop blk.1)
    = foldAll Γflat μ ((w.drop blk.1).take blk.2)
  rw [List.drop_take, Nat.add_sub_cancel_left]

/-- A function on records, read as a window summary through the slice. -/
def ofListHom {M : Type} (h : Record Entry → M) : Summary (fun _ _ => M) Entry :=
  fun a b w _ _ => h (slice w a b)

/-- A list homomorphism (in `Witness.Coverage.IsListHom`'s two equations), read
    through slices, is a local positional homomorphism at `flat`: the empty
    slice is `[]`, adjacent slices concatenate, and a slice is by definition
    all the summary reads. -/
theorem ofListHom_isLocalHom {M : Type} (Γflat : FoldMonoid M) (h : Record Entry → M)
    (h0 : h [] = Γflat.e) (happ : ∀ xs ys : Record Entry, h (xs ++ ys) = Γflat.op (h xs) (h ys)) :
    IsLocalPositionalHom (flat Γflat) (ofListHom h) where
  empty := fun a w _ => by
    show h (slice w a a) = Γflat.e
    rw [slice_self, h0]
  split := fun a b c w hab hbc hc => by
    show h (slice w a c) = Γflat.op (h (slice w a b)) (h (slice w b c))
    rw [slice_append w hab hbc hc, happ]
  locality := fun a b w w' _ _ _ hs => by
    show h (slice w a b) = h (slice w' a b)
    rw [hs]

theorem measureOf_ofListHom {M : Type} (h : Record Entry → M) :
    measureOf (ofListHom h) = fun _ e => h [e] := by
  funext i e
  show h (slice (List.replicate (i + 1) e) i (i + 1)) = h [e]
  rw [slice_replicate_one]

/-- **Bird's lemma, recovered.** The statement of `Witness.Coverage.
    foldAll_eq_of_isListHom`, binder for binder, as a corollary of the
    positional lemma at `flat` over the whole-record window — no induction on
    the record here, and no appeal to the original: the `example` below
    checks the statements coincide, and the proof's constant closure does not
    contain `Witness.Coverage.foldAll_eq_of_isListHom`. -/
theorem foldAll_eq_of_isListHom {M : Type} (Γm : FoldMonoid M) (h : Record Entry → M)
    (h0 : h [] = Γm.e) (happ : ∀ xs ys : Record Entry, h (xs ++ ys) = Γm.op (h xs) (h ys))
    (w : Record Entry) :
    foldAll Γm (fun e => h [e]) w = h w := by
  have key := positionalFold_measureOf (flat Γm) (ofListHom_isLocalHom Γm h h0 happ) w
    (Nat.zero_le w.length) (Nat.le_refl w.length)
  rw [measureOf_ofListHom, positionalFold_flat, rangeFold_eq_foldAll_slice] at key
  have key' : foldAll Γm (fun e => h [e]) (slice w 0 w.length) = h (slice w 0 w.length) := key
  rwa [slice_full] at key'

/-- The recovered statement is the original's: an equation between two proofs
    typechecks only when their propositions agree, so this is a check on the
    *statement*, closed by proof irrelevance. -/
example : @Witness.Coverage.foldAll_eq_of_isListHom = @Witness.Positional.foldAll_eq_of_isListHom :=
  rfl

/-! ## The positional window interface — signatures only, nothing implemented

What `Instance.Window`'s block interface becomes over `M : Nat → Nat → Type`,
written down here because the block arithmetic is the cost the generalization
is measured against. The judgement: **the arithmetic is untouched.**
`Instance.Window.Block`, `Consecutive`, `Decomposition` (all five fields),
`binaryCover`, `Aligned`, and every counting lemma mention positions and
lengths only — no `M` appears in them — so they carry over verbatim. What
changes is confined to the three declarations that mention `M`, and to the
certificate's recombination:

```
structure BlockOpener (Comm : Type) (M : Nat → Nat → Type) where
  openBlock : Comm → (blk : Block) → M blk.1 (blk.1 + blk.2) → Prop

def blockFold (μ : PositionalMeasure M Entry) (w : Record Entry) (blk : Block)
    (hp : blk.1 + blk.2 ≤ w.length) : M blk.1 (blk.1 + blk.2) :=
  positionalFold Γm μ w blk.1 (blk.1 + blk.2) (Nat.le_add_right _ _) hp

def OpeningSound (μ : PositionalMeasure M Entry) : Prop :=
  ∀ w blk m, Op.openBlock (Γ.C w) blk m →
    ∃ hp : blk.1 + blk.2 ≤ w.length, m = blockFold Γm μ w blk hp

def OpeningCompleteOn (μ : PositionalMeasure M Entry) (P : Block → Prop) : Prop :=
  ∀ w blk, P blk → ∀ hp : blk.1 + blk.2 ≤ w.length,
    Op.openBlock (Γ.C w) blk (blockFold Γm μ w blk hp)
```

Two things move. `OpeningSound`'s presence conjunct becomes the *witness of an
existential*, because the true summary it equates the opening to has a type
only under presence — the bounds-scoping of the module doc showing up in the
interface. And a certificate becomes `List (Σ blk : Block, M blk.1 (blk.1 +
blk.2))` in place of `List (Block × M)`, so the verifier's recombination of
it is typed only along a consecutive layout:

```
def recombine : (c : List (Σ blk : Block, M blk.1 (blk.1 + blk.2))) → (a : Nat) →
    Consecutive (c.map Sigma.fst) a → M a (a + (c.map (fun p => p.1.2)).sum)
```

`Decomposition.consecutive` already supplies that proof, so the verifier has
what it needs; the cost is that `recombine` is dependent on it where the flat
scheme's `foldl` is not, and that rearranging the sum of lengths meets the same
`castEnd` friction `positionalFoldAux_add` does, at the certificate rather
than at the fold. Zero-length pins `(b, 0)` type as `M b b` and carry `e b`.
`Consecutive`'s filter to positive-length blocks needs the pin's summary to be
the identity for the recombination to ignore it, which `e` is.

## How the representation theorem reads against these definitions — phrasing only

The obligation the calculus's boundary claim rests on: from *any* sound
scheme over arbitrary windows extract a local positional homomorphism, so
every such scheme is one of the calculus's. Its shape here is
`Witness.Coverage.coverage`'s with `IsLocalPositionalHom` in place of
`IsListHom`. The scheme's data, over a commitment `Γ : Commitment Entry Comm`
and a value type `Val`:

- a **query** `q : (a b : Nat) → (w : Record Entry) → a ≤ b → b ≤ w.length →
  Val` that is *local* — `slice w a b = slice w' a b → q a b w = q a b w'` —
  which is what "a window query" means, not a hypothesis added to it;
- a **certificate** type `Cert := List (Σ a b, M a b)`, a list of opened
  windows with their summaries over some position-indexed carrier
  (`BlockOpener` above; the current position-free `Instance.Window.
  BlockOpener` cannot host this, since it has no position in its codomain to
  extract into);
- a **verifier** `V : Comm → (a b : Nat) → Cert → Val → Prop`;
- **soundness** over every record, `∀ w a b c v, V (Γ.C w) a b c v → ∃ hab hb,
  v = q a b w hab hb`, and **completeness** over arbitrary windows, `∀ w a b
  hab hb, ∃ c, V (Γ.C w) a b c (q a b w hab hb)`.

The conclusion:

```
∃ (M' : Nat → Nat → Type) (Γm' : PositionalMonoid M') (h : Summary M' Entry)
  (finalize : ∀ {a b}, M' a b → Val),
  IsLocalPositionalHom Γm' h ∧ ∀ w a b hab hb, q a b w hab hb = finalize (h a b w hab hb)
```

and by `isLocalHom_iff_fold` the scheme's query is then a finalized positional
fold. The vocabulary can phrase it; the two places the proof will need a
hypothesis the data above does not contain are these, and either is the
boundary the paper names rather than hides.

**Recombination.** With the verifier an arbitrary predicate, nothing relates
its acceptance of `[(a, c) ↦ m]` to its acceptance of `[(a, b) ↦ m₁, (b, c) ↦
m₂]`, so there is no `op` to extract. The hypothesis is that acceptance of a
tiling certificate factors through a binary combine of adjacent summaries —
`V h a b c v ↔ tiles c a b ∧ (∀ opening ∈ c, Op.openBlock h …) ∧ v =
finalize (combine c)`. Under it, soundness over the three tilings of `[a, d)`
forces associativity of the combine — but only *on realized summaries* and
only *up to `finalize`* — which is the module doc's "arbitrary windows force
the structure" made exact: the forced structure is the quotient of realized
summaries by `finalize`-indistinguishability, with `op` the combine.

**Congruence.** For that quotient to carry `op`, the combine must respect
`finalize`-indistinguishability, `finalize x = finalize x' → finalize (x ⊕
y) = finalize (x' ⊕ y)`, and soundness cannot supply it: `x` and `x'` are
realized by different records, and no accepted certificate ever holds `x'`
next to a `y` from another record. Either the scheme does not over-reveal
(`finalize` injective on realized summaries, in which case `h := σ` on the
nose) or the combine is congruent, and one of the two is the further
hypothesis. Both `split` and `locality` of the extracted `h` then come from
soundness alone: split from the two tilings of `[a, c)`, locality from `q`'s
own, since `finalize (σ a b w) = q a b w = q a b w' = finalize (σ a b w')`.
-/

end Positional
end Witness
