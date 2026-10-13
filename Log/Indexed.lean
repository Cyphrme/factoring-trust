import Log.Fold

/-!
# Log.Indexed — folds over indexed entries

**Rank: structures (3), the log; the certificate side.** It reads only
`Log.Fold`. It contributes the representation the boundary theorem rests
on: the window-local homomorphisms are exactly the folds over indexed
entries (`isLocalHom_iff_fold`, a theorem), with a necessity witness that
window-locality cannot be dropped (`leak_not_fold`).

`Log.Fold` folds a measure `μ : Entry → M` over the raw entries of a window
(`rangeFold`). A raw entry does not know where it sits, so such a fold gives
two windows holding the same entries the same summary wherever they are.
Some summaries must read positions: a compact range's peaks are the aligned
dyadic blocks tiling the window's absolute positions, and no fold over raw
entries determines even their number (`Log.CompactRange.peak_count_not_flat`).
This module pairs each entry with its index (`indexed`) and folds a measure
`μ : Entry × Nat → M` over the indexed window (`indexedFold`). The monoid is
the same `FoldMonoid`; only the entries change. A measure blind to the index
gives back the raw fold (`indexedFold_raw`), so nothing the raw fold proves
is lost.

A summary typed by its window's endpoints, with composition only along
adjacent windows, is a category whose objects are positions and whose
arrows are windows. Consolidation makes such a category a monoid, by
adjoining a unit and an absorbing zero and composing two arrows where their
windows are adjacent and to zero elsewhere (credit: B. Tilson, *Categories
as algebra*, J. Pure Appl. Algebra 48, 1987), and `Log.BoundaryIff`'s
consolidated answer monoid is the instance this development builds. The
window schemes and the boundary theorem are stated over a fold monoid and
indexed entries; how the endpoint-typed form corresponds to them is cited
here, not mechanized.

## What is cited, and what is this module's own

**Bird's homomorphism lemma** (R.S. Bird, *An Introduction to the Theory of
Lists*, PRG-56, 1986, §2.3, Lemma 1): a function on lists respecting `++` is
a map then a reduce, the universal property of the free monoid.
`foldAll_eq_of_isListHom` recovers it for this development's records, as a
corollary of the module's own lemma (`indexedFold_measureOf`): a window
summary that sends the empty window to the unit, splits at any interior
position the way the monoid combines, and depends on a record only through
the entries its window covers, is the fold over indexed entries of the
measure it induces. What is the module's own is the observation that the
third condition, **window-locality**, is not a consequence of the first two
once a summary is evaluated against one record at a time (`leak_not_fold`),
and the resulting characterization: the window-local homomorphisms are
exactly the folds over indexed entries (`isLocalHom_iff_fold`).

## Bounds-scoped summaries

A window summary is asked of `[a, b)` of `w` only when `a ≤ b ≤ w.length`,
so `Summary` takes the two bounds as arguments and every law of `IsLocalHom`
is stated under them: the boundary theorem extracts its summary from a
scheme's completeness, which supplies a certificate only for a window the
record has. The fold itself is total, since the monoid's unit is a value at
every window.
-/

namespace Log.Indexed

open Factoring Log

variable {Entry : Type}

/-! ## Slices

`slice` frames the entries of `[a, b)` take-then-drop, exactly as
`Log.rangeFold` frames the entries it folds, so `rangeFold` is `foldAll`
over a slice by `rfl`. -/

/-- The entries of `w` in the window `[a, b)`. -/
def slice (w : Record Entry) (a b : Nat) : Record Entry := (w.take b).drop a

theorem rangeFold_eq_foldAll_slice {M : Type} (Γm : FoldMonoid M) (μ : Entry → M)
    (w : Record Entry) (a b : Nat) : rangeFold Γm μ w a b = foldAll Γm μ (slice w a b) := rfl

theorem slice_self (w : Record Entry) (a : Nat) : slice w a a = [] :=
  List.drop_eq_nil_of_le (by rw [List.length_take]; omega)

theorem slice_full (w : Record Entry) : slice w 0 w.length = w := by
  simp [slice]

theorem length_slice (w : Record Entry) {a b : Nat} (hab : a ≤ b) (hb : b ≤ w.length) :
    (slice w a b).length = b - a := by
  simp [slice, List.length_drop, List.length_take]; omega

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

/-! ## The fold over indexed entries -/

/-- The window `[a, b)` of `w`, each entry paired with its index. -/
def indexed (w : Record Entry) (a b : Nat) : List (Entry × Nat) := (slice w a b).zipIdx a

variable {M : Type} (Γm : FoldMonoid M)

/-- The fold of `[a, b)` of `w` over its indexed entries:
    `μ (w[a], a) ⊕ … ⊕ μ (w[b-1], b-1)`. -/
def indexedFold (μ : Entry × Nat → M) (w : Record Entry) (a b : Nat) : M :=
  foldAll Γm μ (indexed w a b)

theorem indexedFold_self (μ : Entry × Nat → M) (w : Record Entry) (a : Nat) :
    indexedFold Γm μ w a a = Γm.e := by
  simp [indexedFold, indexed, slice_self, foldAll_nil]

/-- **The fold splits at any interior position**, the indexed `foldAll_append`:
    the indices of the right half start where the left half ends. -/
theorem indexedFold_split (μ : Entry × Nat → M) (w : Record Entry) {a b c : Nat}
    (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ w.length) :
    indexedFold Γm μ w a c = Γm.op (indexedFold Γm μ w a b) (indexedFold Γm μ w b c) := by
  unfold indexedFold indexed
  rw [slice_append w hab hbc hc, List.zipIdx_append, length_slice w hab (Nat.le_trans hbc hc),
    show a + (b - a) = b by omega, foldAll_append]

theorem indexedFold_one (μ : Entry × Nat → M) (w : Record Entry) {i : Nat} (h : i < w.length) :
    indexedFold Γm μ w i (i + 1) = μ (w[i], i) := by
  unfold indexedFold indexed
  rw [slice_one w h, List.zipIdx_singleton, foldAll_singleton]

theorem indexedFold_succ (μ : Entry × Nat → M) (w : Record Entry) {a b : Nat} (hab : a ≤ b)
    (hb : b < w.length) :
    indexedFold Γm μ w a (b + 1) = Γm.op (indexedFold Γm μ w a b) (μ (w[b], b)) := by
  rw [indexedFold_split Γm μ w hab (Nat.le_succ b) hb, indexedFold_one Γm μ w hb]

/-- **The fold is window-local:** two records agreeing on `[a, b)` fold to
    the same summary there. -/
theorem indexedFold_local (μ : Entry × Nat → M) (w w' : Record Entry) {a b : Nat}
    (hs : slice w a b = slice w' a b) : indexedFold Γm μ w a b = indexedFold Γm μ w' a b := by
  unfold indexedFold indexed
  rw [hs]

/-- The fold of a record's first `n` entries, read as a record of their
    own, is the record's fold over `[0, n)`. -/
theorem indexedFold_take (μ : Entry × Nat → M) (w : Record Entry) (n : Nat) :
    indexedFold Γm μ (w.take n) 0 (w.take n).length = indexedFold Γm μ w 0 n := by
  simp only [indexedFold, indexed, slice, List.take_length, List.drop_zero]

theorem foldAll_zipIdx_fst (μ : Entry → M) :
    ∀ (l : List Entry) (n : Nat), foldAll Γm (fun p => μ p.1) (l.zipIdx n) = foldAll Γm μ l
  | [], _ => rfl
  | e :: es, n => by
      rw [List.zipIdx_cons]
      have h1 := foldAll_append Γm (fun p => μ p.1) [(e, n)] (es.zipIdx (n + 1))
      have h2 := foldAll_append Γm μ [e] es
      simp only [List.singleton_append] at h1 h2
      rw [h1, h2, foldAll_zipIdx_fst μ es (n + 1), foldAll_singleton, foldAll_singleton]

/-- **A measure blind to the index folds the raw window**: the indexed fold
    of `fun p => μ p.1` is `Log.rangeFold`. -/
theorem indexedFold_raw (μ : Entry → M) (w : Record Entry) (a b : Nat) :
    indexedFold Γm (fun p => μ p.1) w a b = rangeFold Γm μ w a b :=
  foldAll_zipIdx_fst Γm μ (slice w a b) a

/-- Over the whole record, a measure blind to the index folds the record's
    entries. -/
theorem indexedFold_whole (μ : Entry → M) (w : Record Entry) :
    indexedFold Γm (fun p => μ p.1) w 0 w.length = foldAll Γm μ w := by
  rw [indexedFold_raw, rangeFold_eq_foldAll_slice, slice_full]

/-! ## Window-local homomorphisms, and the reconstruction

`IsLocalHom` is the target class. Its first two laws relate windows within
one record: the empty window is the unit, and a window splits at any
interior position the way the monoid combines. The third,
**window-locality**,
relates records: a window's summary depends on a record only through the
entries the window covers. Without it, the values on one-entry windows need
not factor through the entry there (`leak_not_fold`). With it, `measureOf h`
is a genuine indexed measure, `measureOf h (e, i)` being the summary of
`[i, i + 1)` in any record holding `e` at `i`, and `indexedFold_measureOf`
reconstructs `h` from it at every record and window. Window-locality need
only be
assumed at width one (`IsLocalHom.of_localAtOne`), the form the boundary
theorem establishes. -/

/-- A *window summary*: a value for the window `[a, b)` of `w`, asked only
    where the window exists, `a ≤ b ≤ w.length`. -/
abbrev Summary (M Entry : Type) := (a b : Nat) → (w : Record Entry) → a ≤ b → b ≤ w.length → M

/-- A *window-local homomorphism*: a window summary that sends the empty
    window to the unit, splits at any interior position the way `op`
    combines, and depends on a record only through the entries the window
    covers. -/
structure IsLocalHom (h : Summary M Entry) : Prop where
  /-- The empty window is the unit. -/
  empty : ∀ (a : Nat) (w : Record Entry) (ha : a ≤ w.length), h a a w (Nat.le_refl a) ha = Γm.e
  /-- A window splits at any interior position the way `op` combines. -/
  split : ∀ (a b c : Nat) (w : Record Entry) (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ w.length),
    h a c w (Nat.le_trans hab hbc) hc
      = Γm.op (h a b w hab (Nat.le_trans hbc hc)) (h b c w hbc hc)
  /-- **Window-locality.** A window's summary depends only on the entries it
      covers. -/
  locality : ∀ (a b : Nat) (w w' : Record Entry) (hab : a ≤ b) (hb : b ≤ w.length)
    (hb' : b ≤ w'.length), slice w a b = slice w' a b → h a b w hab hb = h a b w' hab hb'

/-- Window-locality at width one only: the summary of `[i, i + 1)` depends
    on the record only through `w[i]`. Equivalent to `IsLocalHom.locality`
    given the other two laws (`IsLocalHom.of_localAtOne`). -/
def LocalAtOne (h : Summary M Entry) : Prop :=
  ∀ (i : Nat) (w w' : Record Entry) (hw : i < w.length) (hw' : i < w'.length),
    w[i] = w'[i] → h i (i + 1) w (Nat.le_succ i) hw = h i (i + 1) w' (Nat.le_succ i) hw'

theorem IsLocalHom.localAtOne {h : Summary M Entry} (hh : IsLocalHom Γm h) : LocalAtOne h :=
  fun i w w' hw hw' he =>
    hh.locality i (i + 1) w w' (Nat.le_succ i) hw hw' (by rw [slice_one w hw, slice_one w' hw', he])

/-- The indexed measure a summary induces: `e`'s summary at index `i` is the
    summary of `[i, i + 1)` in a record holding `e` there. Under
    window-locality any such record gives the same value; `replicate` is the
    one that can be built from `e` alone. -/
def measureOf (h : Summary M Entry) : Entry × Nat → M :=
  fun p => h p.2 (p.2 + 1) (List.replicate (p.2 + 1) p.1) (Nat.le_succ _) (by simp)

/-- The reconstruction in width form, from the three laws separately, with
    window-locality assumed only at width one: Bird's induction on list
    length, the start `a` fixed and the width `n` growing. The `succ` step is
    the one place window-locality is used, to replace `measureOf h`'s
    `replicate` record by `w` itself at the window `[a + n, a + n + 1)`. -/
theorem indexedFold_measureOf_aux (h : Summary M Entry)
    (h0 : ∀ (a : Nat) (w : Record Entry) (ha : a ≤ w.length), h a a w (Nat.le_refl a) ha = Γm.e)
    (happ : ∀ (a b c : Nat) (w : Record Entry) (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ w.length),
      h a c w (Nat.le_trans hab hbc) hc
        = Γm.op (h a b w hab (Nat.le_trans hbc hc)) (h b c w hbc hc))
    (hloc : LocalAtOne h) (w : Record Entry) (a n : Nat) (hb : a + n ≤ w.length) :
    indexedFold Γm (measureOf h) w a (a + n) = h a (a + n) w (Nat.le_add_right a n) hb := by
  induction n with
  | zero => exact (indexedFold_self Γm _ w a).trans (h0 a w hb).symm
  | succ n ih =>
      show indexedFold Γm (measureOf h) w a (a + n + 1) = h a (a + n + 1) w _ hb
      rw [indexedFold_succ Γm _ w (Nat.le_add_right a n) (by omega), ih (by omega)]
      have hone : measureOf h (w[a + n]'(by omega), a + n)
          = h (a + n) (a + n + 1) w (Nat.le_succ _) hb :=
        hloc (a + n) _ w (by simp) hb (List.getElem_replicate _)
      rw [hone]
      exact (happ a (a + n) (a + n + 1) w (Nat.le_add_right a n) (Nat.le_succ _) hb).symm

/-- **The reconstruction.** A window-local homomorphism is the fold over indexed
    entries of the measure it induces, at every record and every window. -/
theorem indexedFold_measureOf {h : Summary M Entry} (hh : IsLocalHom Γm h)
    (w : Record Entry) {a b : Nat} (hab : a ≤ b) (hb : b ≤ w.length) :
    indexedFold Γm (measureOf h) w a b = h a b w hab hb := by
  obtain ⟨n, rfl⟩ := Nat.le.dest hab
  exact indexedFold_measureOf_aux Γm h hh.empty hh.split hh.localAtOne w a n hb

/-- Every fold over indexed entries is a window-local homomorphism: the
    converse, and the reason window-locality is the right condition rather
    than merely a sufficient one. -/
theorem indexedFold_isLocalHom (μ : Entry × Nat → M) :
    IsLocalHom Γm (fun a b w _ _ => indexedFold Γm μ w a b) where
  empty := fun a w _ => indexedFold_self Γm μ w a
  split := fun _ _ _ w hab hbc hc => indexedFold_split Γm μ w hab hbc hc
  locality := fun _ _ w w' _ _ _ hs => indexedFold_local Γm μ w w' hs

/-- **The representation.** The window-local homomorphisms are exactly the folds
    over indexed entries. -/
theorem isLocalHom_iff_fold (h : Summary M Entry) :
    IsLocalHom Γm h
      ↔ ∃ μ : Entry × Nat → M, ∀ (w : Record Entry) (a b : Nat) (hab : a ≤ b)
          (hb : b ≤ w.length), indexedFold Γm μ w a b = h a b w hab hb := by
  constructor
  · exact fun hh => ⟨measureOf h, fun w _ _ hab hb => indexedFold_measureOf Γm hh w hab hb⟩
  · rintro ⟨μ, hμ⟩
    have : h = fun a b w _ _ => indexedFold Γm μ w a b := by
      funext a b w hab hb; exact (hμ w a b hab hb).symm
    rw [this]
    exact indexedFold_isLocalHom Γm μ

/-- Window-locality propagates from width one to every window, given the
    other two laws: both `h a b w` and `h a b w'` are the fold of
    `measureOf h`, and the fold is window-local. -/
theorem IsLocalHom.of_localAtOne (h : Summary M Entry)
    (h0 : ∀ (a : Nat) (w : Record Entry) (ha : a ≤ w.length), h a a w (Nat.le_refl a) ha = Γm.e)
    (happ : ∀ (a b c : Nat) (w : Record Entry) (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ w.length),
      h a c w (Nat.le_trans hab hbc) hc
        = Γm.op (h a b w hab (Nat.le_trans hbc hc)) (h b c w hbc hc))
    (hloc : LocalAtOne h) : IsLocalHom Γm h where
  empty := h0
  split := happ
  locality := fun a b w w' hab hb hb' hs => by
    obtain ⟨n, rfl⟩ := Nat.le.dest hab
    rw [← indexedFold_measureOf_aux Γm h h0 happ hloc w a n hb,
      ← indexedFold_measureOf_aux Γm h h0 happ hloc w' a n hb']
    exact indexedFold_local Γm (measureOf h) w w' hs

/-! ## Window-locality is a condition, not a consequence

An example over the two-element group `(Bool, xor, false)`. **The leak**
`leak a b w` reads `w[0]` from every window whose start or end is odd. It
satisfies the empty and split laws for every record (`leak_empty`,
`leak_split`), and it is the fold of no indexed measure (`leak_not_fold`):
the window `[1, 2)` of `[false, true]` and of `[true, true]` holds the same
entry at the same index, so any fold gives both the same summary, while
`leak` gives `false` and `true`. By the reconstruction it therefore cannot be
window-local (`leak_not_local`). -/

/-- The two-element group `(Bool, xor, false)`. -/
def xorMonoid : FoldMonoid Bool where
  op := Bool.xor
  e := false
  assoc := by intros; simp
  id_left := by intros; simp
  id_right := by intros; simp

/-- The entry at position `0`, or `false` when there is none. -/
def peek (w : Record Bool) : Bool := w[0]?.getD false

/-- The separating example: `f a w xor f b w` with `f i w := peek w` at odd
    `i` and `false` at even `i`. -/
def leak : Summary Bool Bool :=
  fun a b w _ _ =>
    Bool.xor (if a % 2 = 1 then peek w else false) (if b % 2 = 1 then peek w else false)

theorem leak_empty (a : Nat) (w : Record Bool) (ha : a ≤ w.length) :
    leak a a w (Nat.le_refl a) ha = xorMonoid.e := by
  show Bool.xor _ _ = false
  simp

theorem leak_split (a b c : Nat) (w : Record Bool) (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ w.length) :
    leak a c w (Nat.le_trans hab hbc) hc
      = xorMonoid.op (leak a b w hab (Nat.le_trans hbc hc)) (leak b c w hbc hc) := by
  unfold leak
  show Bool.xor _ _ = Bool.xor (Bool.xor _ _) (Bool.xor _ _)
  generalize (if a % 2 = 1 then peek w else false) = x
  generalize (if b % 2 = 1 then peek w else false) = y
  generalize (if c % 2 = 1 then peek w else false) = z
  cases x <;> cases y <;> cases z <;> rfl

/-- **The separation.** `leak` is the fold of no indexed measure: a
    necessity witness that window-locality cannot be dropped from
    `isLocalHom_iff_fold`. -/
theorem leak_not_fold :
    ¬ ∃ μ : Bool × Nat → Bool,
      ∀ (w : Record Bool) (a b : Nat) (hab : a ≤ b) (hb : b ≤ w.length),
        indexedFold xorMonoid μ w a b = leak a b w hab hb := by
  rintro ⟨μ, hμ⟩
  have h1 := hμ [false, true] 1 2 (by decide) (by decide)
  have h2 := hμ [true, true] 1 2 (by decide) (by decide)
  rw [indexedFold_one xorMonoid μ _ (by decide)] at h1 h2
  change μ (true, 1) = false at h1
  change μ (true, 1) = true at h2
  exact Bool.false_ne_true (h1.symm.trans h2)

/-- Hence `leak` is not window-local: a window-local `leak` would be a
    fold. The two other laws hold (`leak_empty`, `leak_split`), so this is
    window-locality failing on its own. -/
theorem leak_not_local : ¬ IsLocalHom xorMonoid leak :=
  fun hh => leak_not_fold
    ⟨measureOf leak, fun w _ _ hab hb => indexedFold_measureOf xorMonoid hh w hab hb⟩

/-! ## Bird's lemma, as a corollary

A function `h : Record Entry → M` respecting `[]` and `++` (a list
homomorphism, in Bird and de Moor's *Algebra of Programming*) read through
the slice is a window-local homomorphism (`ofListHom_isLocalHom`) whose measure
ignores the index (`measureOf_ofListHom`). Bird's lemma then follows from the
reconstruction at the whole-record window, with no induction on the record
of its own. A list homomorphism's summaries are translation-invariant; a
window-local homomorphism's need not be, and the compact range's are not. -/

/-- A function on records, read as a window summary through the slice. -/
def ofListHom (h : Record Entry → M) : Summary M Entry :=
  fun a b w _ _ => h (slice w a b)

/-- A list homomorphism, read through slices, is a window-local
    homomorphism: the empty slice is `[]`, adjacent slices concatenate, and
    a slice is by definition all the summary reads. -/
theorem ofListHom_isLocalHom (h : Record Entry → M) (h0 : h [] = Γm.e)
    (happ : ∀ xs ys : Record Entry, h (xs ++ ys) = Γm.op (h xs) (h ys)) :
    IsLocalHom Γm (ofListHom h) where
  empty := fun a w _ => by
    show h (slice w a a) = Γm.e
    rw [slice_self, h0]
  split := fun a b c w hab hbc hc => by
    show h (slice w a c) = Γm.op (h (slice w a b)) (h (slice w b c))
    rw [slice_append w hab hbc hc, happ]
  locality := fun a b w w' _ _ _ hs => by
    show h (slice w a b) = h (slice w' a b)
    rw [hs]

theorem measureOf_ofListHom (h : Record Entry → M) :
    measureOf (ofListHom h) = fun p => h [p.1] := by
  funext p
  show h (slice (List.replicate (p.2 + 1) p.1) p.2 (p.2 + 1)) = h [p.1]
  rw [slice_replicate_one]

/-- **Bird's homomorphism lemma** (R.S. Bird, *An Introduction to the Theory
    of Lists*, PRG-56, 1986, §2.3, Lemma 1): folding a list homomorphism's
    own singleton values reconstructs it at every record. -/
theorem foldAll_eq_of_isListHom (h : Record Entry → M) (h0 : h [] = Γm.e)
    (happ : ∀ xs ys : Record Entry, h (xs ++ ys) = Γm.op (h xs) (h ys)) (w : Record Entry) :
    foldAll Γm (fun e => h [e]) w = h w := by
  have key := indexedFold_measureOf Γm (ofListHom_isLocalHom Γm h h0 happ) w
    (Nat.zero_le w.length) (Nat.le_refl w.length)
  rw [measureOf_ofListHom, indexedFold_raw Γm (fun e => h [e]), rangeFold_eq_foldAll_slice] at key
  have key' : foldAll Γm (fun e => h [e]) (slice w 0 w.length) = h (slice w 0 w.length) := key
  rwa [slice_full] at key'

end Log.Indexed
