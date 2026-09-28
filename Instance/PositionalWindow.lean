import Instance.Window
import Witness.Positional
import Witness.PositionalBoundary

/-!
# Instance.PositionalWindow — the window construction, positionally

The bounded block-opening scheme `Instance.Window.windowScheme` built again over a `Witness.Positional.
PositionalMonoid` instead of a flat `Instance.QueryProof.FoldMonoid`,
generic in the same `Instance.Window.Decomposition` interface. The block
arithmetic itself — `Block`, `Consecutive`, every `Decomposition` field,
`binaryCover`, `Aligned`, and the counting lemmas — mentions positions and
lengths only, never the summary type, so none of it is touched here; only
the three declarations that name the carrier (`BlockOpener`, `OpeningSound`/
`OpeningCompleteOn`, `blockFold`) are retyped, plus the certificate's own
recombination, which becomes dependent on a `Consecutive` proof rather than
a plain `List.foldl`.

## What is new here, and why it lives in `Instance` rather than `Witness`

`Instance.Window` keeps `windowFold` local rather than importing `Witness.
Grammar`'s `rangeFold`, to avoid inverting the layering `Witness` builds on
`Instance` — this module is the one place that convention relaxes: the
positional vocabulary (`PositionalMonoid`, `Summary`, `positionalFold`,
`castEnd`, `IsLocalPositionalHom`, `flat`) already exists in `Witness.
Positional`, built there because it is the generalization of `Witness.
Coverage`'s `IsListHom`. Re-deriving it here under `Instance` would
duplicate that module for no reason beyond keeping `Instance` a leaf;
importing it instead is a deliberate exception, and it creates no import
cycle: none of the `Witness` modules this one imports imports it back.

## The construction, and its cost

`positionalWindowClaim` is `Instance.Window.windowClaim`'s positional
counterpart: the presence side-conditions `a ≤ b` and `b ≤ w.length` become
existential witnesses rather than conjuncts, because `positionalFold`
supplies no value without them (`Witness.Positional`'s "Bounds-scoped,
not total"). `BlockOpener`, `blockFold`, `OpeningSound`, `OpeningCompleteOn`
are exactly the interface `Witness.Positional`'s own module doc sketches.
The certificate becomes `List (Σ blk : Block, M blk.1 (blk.1 + blk.2))`, and
its recombination (`recombine`) is a dependent fold along the `Consecutive`
proof `Decomposition.consecutive` already supplies — the one place this
module's proofs cost more than `Instance.Window`'s plain `List.foldl`:
`recombine`'s own split step needs the same `castEnd`-along-`Nat.add_assoc`
transport `Witness.Positional.positionalFoldAux_add` needed, and a
zero-length pin's summary must be filtered out before recombining, exactly
as `Instance.Window.foldl_filter_pos_eq` filters it from the flat fold, for
the same reason: `Decomposition.consecutive` states its sum only over the
positive-length blocks.

## The size of a certificate, and which members it is bounded for

`positionalWindowScheme_certLen` bounds how many blocks a certificate
opens. It says nothing about how large each opening is, and on its own it
does not make a verifier bounded: over the flat free list monoid every
fixed-window predicate, however holistic, is a term of the class
(`Witness.PositionalGrammar.coverage` at `ofListHom id`), and each of that
term's openings is its block's whole list of entries. The characterization
`Witness.Positional.isLocalHom_iff_fold` is exact and carries no bound; the
bound is a property of the carrier, stated separately here.

A `Size M` assigns every summary a cost in the carrier's own units, and a
measure is `FoldBounded` by `s` when every window's fold costs at most `s` of
the window's width. Under `OpeningSound` every accepted opening is the true
fold of its block, so an accepted certificate costs at most the number of
openings times `s` of the window's width (`positionalWindowScheme_certCost`):
polylogarithmic whenever both `D.bound` and `s` are, as for `binaryCover`
(`Instance.Window`). This is an upper bound only; no lower bound on
certificates is claimed. `s` constant corresponds to the distributive or
algebraic aggregate of Gray et al.'s data-cube classification; `s` logarithmic
is the compact range (`Instance.Consistency.compact_foldBounded`), and so is a
count at the size that charges its bits (`count_foldBounded`, with
`count_certCost` the bound on its certificates). The free
collapse is outside every sublinear bound at the size that counts its entries
(`list_not_foldBounded`).

The size is part of the carrier's specification, not something these
theorems check: a caller may declare any `Size`, and at a constant one every
measure is `FoldBounded` by that constant (`foldBounded_const`). A bound is only as
meaningful as its unit, which is why the free collapse is stated at entry
count, and why a digest carrier's bound means something only when one
digest is one fixed-size cell (`Instance.Consistency`, "The size of a
consistency certificate").

## Recovery

The closing section instantiates `Γm := flat Γflat` and a position-ignoring
measure. `blockFold_flat` shows the positional `blockFold` becomes exactly
`Instance.Window.blockFold` (via `Witness.Positional`'s bridge,
`positionalFold_flat_blockFold`). `ofFlatOpener` converts an `Instance.Window.BlockOpener` into this
module's `BlockOpener` at `flat`, and `openingSound_flat_iff`/
`openingCompleteOn_flat_iff` show the two opening hypotheses coincide
exactly — no scoping needed, since a single block's presence is meaningful
at every `a b`. The claim itself does not coincide unconditionally:
`Instance.Window.windowClaim` is total over every `a b`, including `a > b`,
where `Decomposition`'s own fields are deliberately unconditional (see
`Decomposition`'s module doc, and `windowScheme_snapshotSound`'s doc comment
on why an `a ≤ b`-scoped `Decomposition.consecutive` would be unsound) —
`positionalWindowClaim` cannot speak of `a > b` at all, since no summary of
an inverted window exists. `positionalWindowClaim_flat_iff` states the
recovery at its honest scope, `a ≤ b`, which is every window that is a
window.

## Under the boundary theorem

The closing section puts this construction under
`Witness.PositionalBoundary.representation`: `Sound` from `OpeningSound`
alone, `Complete` from `OpeningCompleteOn` on the decomposition's blocks,
locality of the query from `positionalFold_local`, and `NonOverRevealing`
for any finalizer injective at each window — the compact range's peak list
is one, and `compactWindow_representation` is the exhibited instance.
`accepted_verifies` bridges the two verifiers: a concretely accepted
certificate, its zero-length blocks dropped, is a `Verify`-accepted one.
-/

namespace Instance.PositionalWindow

open EonEalm
open Instance.QueryProof
open Instance.Window
open Witness.Positional

variable {Entry Context : Type}

/-! ## The positional window claim -/

variable {M : Nat → Nat → Type} (Γm : PositionalMonoid M) {V : Type}

/-- The positional window-query claim: the positional fold over `[a, b)` of
    `w`, finalized, equals `v`. Both bound proofs are existential witnesses
    rather than conjuncts — the same shift `OpeningSound`'s presence conjunct
    makes below — since `positionalFold` supplies no value without them. -/
def positionalWindowClaim (Context : Type) (μ : PositionalMeasure M Entry)
    (finalize : ∀ {a b : Nat}, M a b → V) (a b : Nat) (v : V) : Claim Entry Context :=
  fun w _ => ∃ (hab : a ≤ b) (hb : b ≤ w.length), finalize (positionalFold Γm μ w a b hab hb) = v

/-- `Determined`, exactly as `windowClaim_determined`: the claim ignores `ξ`
    by construction. -/
theorem positionalWindowClaim_determined (Context : Type) (μ : PositionalMeasure M Entry)
    (finalize : ∀ {a b : Nat}, M a b → V) (a b : Nat) (v : V) :
    Determined (positionalWindowClaim Γm Context μ finalize a b v) :=
  fun _ _ _ => Iff.rfl

/-- `Monotone`: extending the record cannot touch entries below `b`, exactly
    `windowClaim_monotone`'s argument with `positionalFold_local` standing in
    for the flat fold's own take/drop congruence. -/
theorem positionalWindowClaim_monotone (Context : Type) (μ : PositionalMeasure M Entry)
    (finalize : ∀ {a b : Nat}, M a b → V) (a b : Nat) (v : V) :
    Monotone (positionalWindowClaim Γm Context μ finalize a b v) := by
  intro w w' ξ hφ hext
  obtain ⟨u, hu⟩ := hext
  subst hu
  obtain ⟨hab, hb, heq⟩ := hφ
  have hb' : b ≤ (w ++ u).length := by rw [List.length_append]; omega
  have hslice : slice (w ++ u) a b = slice w a b := by
    unfold slice
    rw [List.take_append_of_le_length hb]
  refine ⟨hab, hb', ?_⟩
  rw [positionalFold_local Γm μ (w ++ u) w hab hb' hb hslice]
  exact heq

/-! ## The positional block-opening interface

Exactly `Witness.Positional`'s own interface sketch (module doc, "The
positional window interface"). -/

variable {Comm : Type} (Γ : EonEalm.Commitment Entry Comm)

/-- The abstract positional block-opening relation: an opened value typed by
    the block's own endpoints. -/
structure BlockOpener (Comm : Type) (M : Nat → Nat → Type) where
  /-- `openBlock h blk m` reads "the certificate's claim that block `blk`
      folds to `m` opens against commitment `h`," `m` now typed at `blk`'s
      own endpoints. -/
  openBlock : Comm → (blk : Block) → M blk.1 (blk.1 + blk.2) → Prop

variable (Op : BlockOpener Comm M)

/-- The true positional fold of a single block — the positional analogue of
    `Instance.Window.blockFold`, present only under `blk.1 + blk.2 ≤
    w.length` since a positional monoid supplies no junk value outside it. -/
def blockFold (μ : PositionalMeasure M Entry) (w : Record Entry) (blk : Block)
    (hp : blk.1 + blk.2 ≤ w.length) : M blk.1 (blk.1 + blk.2) :=
  positionalFold Γm μ w blk.1 (blk.1 + blk.2) (Nat.le_add_right _ _) hp

/-- Positional opening soundness: every accepted opening is genuinely
    present, and equals the true positional fold of that block — presence is
    the witness of an existential, since `blockFold`'s value has a type only
    under it (the same shift `positionalWindowClaim` makes). -/
def OpeningSound (μ : PositionalMeasure M Entry) : Prop :=
  ∀ w blk m, Op.openBlock (Γ.C w) blk m →
    ∃ hp : blk.1 + blk.2 ≤ w.length, m = blockFold Γm μ w blk hp

/-- Positional opening completeness, scoped to `P` exactly as `Instance.
    Window.OpeningCompleteOn` is, for the same reason (no hashed tree opens
    an unconditional grant). -/
def OpeningCompleteOn (μ : PositionalMeasure M Entry) (P : Block → Prop) : Prop :=
  ∀ w blk, P blk → ∀ hp : blk.1 + blk.2 ≤ w.length,
    Op.openBlock (Γ.C w) blk (blockFold Γm μ w blk hp)

/-! ## Building a certificate for a list of blocks, dependently

`Instance.Window.windowScheme`'s own completeness builds its certificate as
`(D.cover a b).map (fun blk => (blk, blockFold Γm μ w blk))` — a plain
`List.map`, since every block's summary has the *same* type `M`. Positionally
a block's summary is typed by the block itself, so building the list needs
each block's own presence proof threaded through — `buildCert` is that
dependent map. -/

/-- Build a certificate for exactly the blocks of `l`, each honestly folded,
    given that every block of `l` is present in `w`. -/
def buildCert (μ : PositionalMeasure M Entry) (w : Record Entry) :
    (l : List Block) → (∀ blk ∈ l, blk.1 + blk.2 ≤ w.length) →
    List (Σ blk : Block, M blk.1 (blk.1 + blk.2))
  | [], _ => []
  | blk :: rest, h =>
      ⟨blk, blockFold Γm μ w blk (h blk List.mem_cons_self)⟩ ::
        buildCert μ w rest (fun blk' hmem => h blk' (List.mem_cons_of_mem blk hmem))

/-- `buildCert` supplies exactly the blocks it was given — the positional
    analogue of `windowScheme`'s own `hid`. -/
theorem buildCert_map_fst (μ : PositionalMeasure M Entry) (w : Record Entry) :
    ∀ (l : List Block) (h : ∀ blk ∈ l, blk.1 + blk.2 ≤ w.length),
      (buildCert Γm μ w l h).map Sigma.fst = l := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons blk rest ih =>
      intro h
      show blk :: (buildCert Γm μ w rest _).map Sigma.fst = blk :: rest
      rw [ih]

/-- Every entry `buildCert` produces opens honestly, given opening
    completeness on every block of `l` satisfying `P`. -/
theorem buildCert_open (μ : PositionalMeasure M Entry) (w : Record Entry) (P : Block → Prop)
    (hc : OpeningCompleteOn Γm Γ Op μ P) :
    ∀ (l : List Block) (h : ∀ blk ∈ l, blk.1 + blk.2 ≤ w.length), (∀ blk ∈ l, P blk) →
      ∀ p ∈ buildCert Γm μ w l h, Op.openBlock (Γ.C w) p.1 p.2 := by
  intro l
  induction l with
  | nil => intro _ _ p hp; cases hp
  | cons blk rest ih =>
      intro h hP p hp
      have hp' : p ∈ (⟨blk, blockFold Γm μ w blk (h blk List.mem_cons_self)⟩ ::
          buildCert Γm μ w rest (fun blk' hmem => h blk' (List.mem_cons_of_mem blk hmem))) := hp
      rcases List.mem_cons.mp hp' with heq | hmem
      · subst heq
        exact hc w blk (hP blk List.mem_cons_self) (h blk List.mem_cons_self)
      · exact ih (fun blk' hmem' => h blk' (List.mem_cons_of_mem blk hmem'))
          (fun blk' hmem' => hP blk' (List.mem_cons_of_mem blk hmem')) p hmem

/-- Every entry `buildCert` produces is honestly the true positional fold of
    the block it names — the hypothesis `recombine_eq_positionalFold` needs
    to recombine a `buildCert`-built certificate. -/
theorem buildCert_honest (μ : PositionalMeasure M Entry) (w : Record Entry) :
    ∀ (l : List Block) (h : ∀ blk ∈ l, blk.1 + blk.2 ≤ w.length),
      ∀ p ∈ buildCert Γm μ w l h, ∃ hp : p.1.1 + p.1.2 ≤ w.length, p.2 = blockFold Γm μ w p.1 hp := by
  intro l
  induction l with
  | nil => intro _ p hp; cases hp
  | cons blk rest ih =>
      intro h p hp
      have hp' : p ∈ (⟨blk, blockFold Γm μ w blk (h blk List.mem_cons_self)⟩ ::
          buildCert Γm μ w rest (fun blk' hmem => h blk' (List.mem_cons_of_mem blk hmem))) := hp
      rcases List.mem_cons.mp hp' with heq | hmem
      · subst heq
        exact ⟨h blk List.mem_cons_self, rfl⟩
      · exact ih (fun blk' hmem' => h blk' (List.mem_cons_of_mem blk hmem')) p hmem

/-! ## A generic fact about filtering after a recorded map -/

theorem filter_map_congr {α β : Type} (f : α → β) (Q : β → Bool) (c : List α) (l : List β)
    (hmap : c.map f = l) : (c.filter (fun x => Q (f x))).map f = l.filter Q := by
  subst hmap
  induction c with
  | nil => rfl
  | cons x xs ih =>
      cases hqx : Q (f x) with
      | false => simp [hqx, ih]
      | true => simp [hqx, ih]

/-! ## The dependent recombination

`recombine` folds a `Consecutive`-laid-out certificate the way `positionalFold`
folds a record's entries — the certificate rather than the record, one
summary per block instead of one summary per entry. Its split step needs
the identical `castEnd`-along-`Nat.add_assoc` transport `positionalFoldAux_add`
needed, for the identical reason: `Γm.op`'s two associations land at
`(a + blk.2) + restSum` and `a + (blk.2 + restSum)`, equal only
propositionally. -/

/-- Recombine a `Consecutive`-laid-out certificate into the summary of the
    range its lengths sum to. -/
def recombine :
    (c : List (Σ blk : Block, M blk.1 (blk.1 + blk.2))) → (a : Nat) →
    Consecutive (c.map Sigma.fst) a → M a (a + (c.map (fun p => p.1.2)).sum)
  | [], a, _ => Γm.e a
  | ⟨blk, m⟩ :: rest, a, hcons =>
      castEnd (Nat.add_assoc a blk.2 (rest.map (fun p => p.1.2)).sum)
        (Γm.op (hcons.1 ▸ m : M a (a + blk.2)) (recombine rest (a + blk.2) hcons.2))

/-- A `castEnd` along a proof of equal end indices commutes past
    `positionalFold`: both sides reduce, after substituting the equality, to
    the same fold at the same (now shared) endpoint, differing only in which
    bound proof each carries — irrelevant by proof irrelevance. -/
theorem castEnd_positionalFold (μ : PositionalMeasure M Entry) (w : Record Entry) {a b b' : Nat}
    (heq : b = b') (hab : a ≤ b) (hb : b ≤ w.length) (hab' : a ≤ b') (hb' : b' ≤ w.length) :
    castEnd heq (positionalFold Γm μ w a b hab hb) = positionalFold Γm μ w a b' hab' hb' := by
  subst heq; rfl

/-- **The bridge.** `recombine` over a `Consecutive`-laid-out certificate
    every one of whose entries honestly opens (`p.2` is the true `blockFold`
    of `p.1`) is the positional fold of `w` over the range those blocks'
    lengths sum to — the dependent analogue of `Instance.Window.
    combineConsecutive_eq`. Stated directly over the certificate `c` rather
    than through `buildCert`'s intermediate block list, so both sides of the
    equation share the identical sum expression and no cast is needed in the
    *statement* — only inside the proof, exactly where `positionalFoldAux_add`
    needed one. -/
theorem recombine_eq_positionalFold (μ : PositionalMeasure M Entry) (w : Record Entry) :
    ∀ (c : List (Σ blk : Block, M blk.1 (blk.1 + blk.2))) (a : Nat)
      (hcons : Consecutive (c.map Sigma.fst) a)
      (_hhonest : ∀ p ∈ c, ∃ hp : p.1.1 + p.1.2 ≤ w.length, p.2 = blockFold Γm μ w p.1 hp)
      (hb : a + (c.map (fun p => p.1.2)).sum ≤ w.length),
      recombine Γm c a hcons
        = positionalFold Γm μ w a (a + (c.map (fun p => p.1.2)).sum) (Nat.le_add_right _ _) hb
  | [], a, _, _, hb => by
      show Γm.e a = positionalFold Γm μ w a (a + 0) (Nat.le_add_right _ _) hb
      exact (positionalFold_eq_aux Γm μ w a 0 (Nat.le_add_right _ _) hb).symm
  | ⟨blk, m⟩ :: rest, a, hcons, hhonest, hb => by
      have hoff : blk.1 = a := hcons.1
      have hrest : Consecutive (rest.map Sigma.fst) (a + blk.2) := hcons.2
      have hhead := hhonest ⟨blk, m⟩ List.mem_cons_self
      have hpblk : blk.1 + blk.2 ≤ w.length := hhead.1
      have hmeq : m = blockFold Γm μ w blk hpblk := hhead.2
      have hrestHonest : ∀ p ∈ rest, ∃ hp : p.1.1 + p.1.2 ≤ w.length, p.2 = blockFold Γm μ w p.1 hp :=
        fun p hp => hhonest p (List.mem_cons_of_mem _ hp)
      have hsum_unfold : ((⟨blk, m⟩ :: rest).map (fun p => p.1.2)).sum
          = blk.2 + (rest.map (fun p => p.1.2)).sum := rfl
      have hb' : a + (blk.2 + (rest.map (fun p => p.1.2)).sum) ≤ w.length := by
        rw [← hsum_unfold]; exact hb
      have hrestBound : (a + blk.2) + (rest.map (fun p => p.1.2)).sum ≤ w.length := by omega
      have ih := recombine_eq_positionalFold μ w rest (a + blk.2) hrest hrestHonest hrestBound
      have hcastHead : (hoff ▸ m : M a (a + blk.2))
          = positionalFold Γm μ w a (a + blk.2) (Nat.le_add_right _ _) (by omega) := by
        subst hoff
        simp only [hmeq]
        rfl
      show castEnd (Nat.add_assoc a blk.2 (rest.map (fun p => p.1.2)).sum)
          (Γm.op (hoff ▸ m : M a (a + blk.2)) (recombine Γm rest (a + blk.2) hrest))
        = positionalFold Γm μ w a (a + (blk.2 + (rest.map (fun p => p.1.2)).sum))
            (Nat.le_add_right _ _) hb'
      rw [hcastHead, ih,
        ← positionalFold_split Γm μ w (Nat.le_add_right a blk.2)
          (Nat.le_add_right (a + blk.2) (rest.map (fun p => p.1.2)).sum) hrestBound]
      exact castEnd_positionalFold Γm μ w (Nat.add_assoc a blk.2 (rest.map (fun p => p.1.2)).sum)
        _ hrestBound _ hb'

/-! ## The two `recombine`s agree

`Witness.PositionalBoundary.recombine` and this module's own `recombine` are
the same fold — an explicit target endpoint cast into place against one
computed directly in the type — needed for the same reason
`positionalFold`/`positionalFoldAux` needed the analogous bridge: two
independently-typed statements of "fold a `Consecutive`-laid-out list by
`op`," proved equal once so `Witness.PositionalBoundary.Verify`'s
certificates can be compared against this module's own without re-deriving
the fold's algebra a third time. -/

theorem boundaryRecombine_eq (Γm : PositionalMonoid M) :
    ∀ (c : List (Σ blk : Block, M blk.1 (blk.1 + blk.2))) (a b : Nat)
      (hcons : Consecutive (c.map Sigma.fst) a)
      (heq : a + Witness.PositionalBoundary.sumLen c = b),
      Witness.PositionalBoundary.recombine Γm c a b hcons heq
        = castEnd heq (recombine Γm c a hcons)
  | [], a, b, _, heq => by
      subst heq
      rfl
  | ⟨blk, m⟩ :: rest, a, b, hcons, heq => by
      have hoff : blk.1 = a := hcons.1
      have hs := Witness.PositionalBoundary.sumLen_cons blk m rest
      have heqRest : (a + blk.2) + Witness.PositionalBoundary.sumLen rest = b := by omega
      have ih := boundaryRecombine_eq Γm rest (a + blk.2) b hcons.2 heqRest
      show Γm.op (hcons.1 ▸ m : M a (a + blk.2))
          (Witness.PositionalBoundary.recombine Γm rest (a + blk.2) b hcons.2 heqRest)
        = castEnd heq (castEnd (Nat.add_assoc a blk.2 (rest.map (fun p => p.1.2)).sum)
            (Γm.op (hoff ▸ m : M a (a + blk.2)) (recombine Γm rest (a + blk.2) hcons.2)))
      rw [ih, castEnd_castEnd, castEnd_op_right]
      rfl

/-! ## The positional window scheme

The positional analogue of `Instance.Window.windowScheme`, generic in the
same `Decomposition` — `D.cover`, `D.consecutive`, `D.pinsEnd`, `D.count`
carry over verbatim, since the block arithmetic mentions positions and
lengths only, never the summary type. A certificate matches `D.cover a b` exactly
(so `windowScheme_certLen`'s argument survives unchanged), opens every one
of its blocks, and recombines its positive-length blocks — via `recombine`
along the `Consecutive` proof `D.consecutive` supplies — to the claimed
value `v`, up to the cast identifying the recombination's own endpoint
`a + Σlen` with `b`. -/

variable {D : Decomposition} {P : Block → Prop}

/-- The positive-length blocks of a certificate matching `D.cover a b`
    recombine to `positionalFold Γm μ w a b` — `windowScheme`'s own
    `cover_fold_eq_windowFold`, positionally. Needs only that the
    certificate's blocks honestly open (`OpeningSound`), and it discharges
    both the recombination's own `Consecutive` proof and its endpoint
    equation from `D.consecutive` and `hab`/`hble` alone. -/
theorem recombine_cover_eq (D : Decomposition) (μ : PositionalMeasure M Entry) (w : Record Entry)
    (a b : Nat) (hab : a ≤ b) (hble : b ≤ w.length)
    (c : List (Σ blk : Block, M blk.1 (blk.1 + blk.2))) (hmap : c.map Sigma.fst = D.cover a b)
    (hhonest : ∀ p ∈ c, ∃ hp : p.1.1 + p.1.2 ≤ w.length, p.2 = blockFold Γm μ w p.1 hp) :
    ∃ hcons : Consecutive ((c.filter (fun p => 0 < p.1.2)).map Sigma.fst) a,
      ∃ heq : a + ((c.filter (fun p => 0 < p.1.2)).map (fun p => p.1.2)).sum = b,
        castEnd heq (recombine Γm (c.filter (fun p => 0 < p.1.2)) a hcons)
          = positionalFold Γm μ w a b hab hble := by
  have hfiltmap : (c.filter (fun p => 0 < p.1.2)).map Sigma.fst
      = (D.cover a b).filter (fun blk => 0 < blk.2) :=
    filter_map_congr Sigma.fst (fun blk => decide (0 < blk.2)) c (D.cover a b) hmap
  have hcons : Consecutive ((c.filter (fun p => 0 < p.1.2)).map Sigma.fst) a := by
    rw [hfiltmap]; exact (D.consecutive a b).1
  have hsndeq : (c.filter (fun p => 0 < p.1.2)).map (fun p => p.1.2)
      = ((D.cover a b).filter (fun blk => 0 < blk.2)).map Prod.snd := by
    have hcomp : (c.filter (fun p => 0 < p.1.2)).map (fun p => p.1.2)
        = ((c.filter (fun p => 0 < p.1.2)).map Sigma.fst).map Prod.snd := by
      simp [List.map_map, Function.comp]
    rw [hcomp, hfiltmap]
  have hsum : ((c.filter (fun p => 0 < p.1.2)).map (fun p => p.1.2)).sum = b - a := by
    rw [hsndeq]; exact (D.consecutive a b).2
  have heq : a + ((c.filter (fun p => 0 < p.1.2)).map (fun p => p.1.2)).sum = b := by omega
  have hboundc : a + ((c.filter (fun p => 0 < p.1.2)).map (fun p => p.1.2)).sum ≤ w.length := by omega
  have hhonestFilt : ∀ p ∈ c.filter (fun p => 0 < p.1.2),
      ∃ hp : p.1.1 + p.1.2 ≤ w.length, p.2 = blockFold Γm μ w p.1 hp :=
    fun p hp => hhonest p ((List.mem_filter.mp hp).1)
  refine ⟨hcons, heq, ?_⟩
  rw [recombine_eq_positionalFold Γm μ w (c.filter (fun p => 0 < p.1.2)) a hcons hhonestFilt hboundc]
  exact castEnd_positionalFold Γm μ w heq (Nat.le_add_right _ _) hboundc hab hble

/-- The positional window-summary scheme: a certificate is a list of
    `(block, summary)` pairs matching `D.cover a b` exactly, each summary
    opened against the commitment through `Op`, and its positive-length
    blocks' recombination equal to the claimed answer once cast to `M a b`. -/
def positionalWindowScheme (D : Decomposition) (Context : Type) (μ : PositionalMeasure M Entry)
    (finalize : ∀ {a b : Nat}, M a b → V) (a b : Nat) (v : V) (P : Block → Prop)
    (hc : OpeningCompleteOn Γm Γ Op μ P) (hP : ∀ a b, ∀ blk ∈ D.cover a b, P blk) :
    Scheme Γ (positionalWindowClaim Γm Context μ finalize a b v) where
  Proof := List (Σ blk : Block, M blk.1 (blk.1 + blk.2))
  V := fun h c =>
    c.map Sigma.fst = D.cover a b ∧
      (∀ p ∈ c, Op.openBlock h p.1 p.2) ∧
      ∃ (hcons : Consecutive ((c.filter (fun p => 0 < p.1.2)).map Sigma.fst) a)
        (heq : a + ((c.filter (fun p => 0 < p.1.2)).map (fun p => p.1.2)).sum = b),
        finalize (castEnd heq (recombine Γm (c.filter (fun p => 0 < p.1.2)) a hcons)) = v
  completeness := by
    intro w ξ hφ
    obtain ⟨hab, hble, heqv⟩ := hφ
    have hpresent : ∀ blk ∈ D.cover a b, blk.1 + blk.2 ≤ w.length :=
      fun blk hblk => Nat.le_trans ((D.pinsEnd a b).1 blk hblk) hble
    refine ⟨buildCert Γm μ w (D.cover a b) hpresent, buildCert_map_fst Γm μ w (D.cover a b) hpresent,
      buildCert_open Γm Γ Op μ w P hc (D.cover a b) hpresent (hP a b), ?_⟩
    obtain ⟨hcons, heq, hrec⟩ := recombine_cover_eq Γm D μ w a b hab hble
      (buildCert Γm μ w (D.cover a b) hpresent) (buildCert_map_fst Γm μ w (D.cover a b) hpresent)
      (buildCert_honest Γm μ w (D.cover a b) hpresent)
    exact ⟨hcons, heq, by rw [hrec]; exact heqv⟩

/-- Snapshot-sound under `H` (`OpeningSound`): the same argument
    `windowScheme_snapshotSound` gives, with `recombine_cover_eq` recovering
    the recombined value and `D.pinsEnd`'s designated end-block, opened
    through `H`, recovering `b ≤ w.length` directly. -/
theorem positionalWindowScheme_snapshotSound (D : Decomposition) (Context : Type)
    (μ : PositionalMeasure M Entry) (finalize : ∀ {a b : Nat}, M a b → V) (a b : Nat) (v : V)
    (P : Block → Prop) (hc : OpeningCompleteOn Γm Γ Op μ P) (hP : ∀ a b, ∀ blk ∈ D.cover a b, P blk)
    (H : OpeningSound Γm Γ Op μ) :
    SnapshotSound (positionalWindowScheme Γm Γ Op D Context μ finalize a b v P hc hP) := by
  intro w c hacc ξ
  obtain ⟨hmap, hopen, hcons, heq, hfin⟩ := hacc
  obtain ⟨blk, hblk, hend⟩ := (D.pinsEnd a b).2
  have hblk_mem : blk ∈ c.map Sigma.fst := hmap ▸ hblk
  rw [List.mem_map] at hblk_mem
  obtain ⟨p, hp, hpblk⟩ := hblk_mem
  have hble : b ≤ w.length := by
    obtain ⟨hp', _⟩ := H w p.1 p.2 (hopen p hp)
    rw [hpblk] at hp'
    omega
  have hab : a ≤ b := by omega
  obtain ⟨hcons', heq', hrec⟩ := recombine_cover_eq Γm D μ w a b hab hble c hmap
    (fun p hp => H w p.1 p.2 (hopen p hp))
  refine ⟨hab, hble, ?_⟩
  have : castEnd heq (recombine Γm (c.filter (fun p => 0 < p.1.2)) a hcons)
      = castEnd heq' (recombine Γm (c.filter (fun p => 0 < p.1.2)) a hcons') := by
    congr 1
  rw [this, hrec] at hfin
  exact hfin

/-- Snapshot-sound plus `positionalWindowClaim_monotone` gives enduring-sound
    directly — `windowScheme_enduringSound`'s own argument. -/
theorem positionalWindowScheme_enduringSound (D : Decomposition) (Context : Type)
    (μ : PositionalMeasure M Entry) (finalize : ∀ {a b : Nat}, M a b → V) (a b : Nat) (v : V)
    (P : Block → Prop) (hc : OpeningCompleteOn Γm Γ Op μ P) (hP : ∀ a b, ∀ blk ∈ D.cover a b, P blk)
    (H : OpeningSound Γm Γ Op μ) :
    EnduringSound (positionalWindowScheme Γm Γ Op D Context μ finalize a b v P hc hP) := by
  intro w c hacc w' ξ hext
  exact positionalWindowClaim_monotone Γm Context μ finalize a b v w w' ξ
    (positionalWindowScheme_snapshotSound Γm Γ Op D Context μ finalize a b v P hc hP H w c hacc ξ) hext

/-- The certificate-length bound, structural: an accepted certificate's
    blocks are `D.cover a b` by `V`'s own definition, so its length is
    bounded by `D.bound a b` via `D.count` — needs neither `H` nor `hc`,
    exactly `windowScheme_certLen`. -/
theorem positionalWindowScheme_certLen (D : Decomposition) (Context : Type)
    (μ : PositionalMeasure M Entry) (finalize : ∀ {a b : Nat}, M a b → V) (a b : Nat) (v : V)
    (P : Block → Prop) (hc : OpeningCompleteOn Γm Γ Op μ P) (hP : ∀ a b, ∀ blk ∈ D.cover a b, P blk)
    (h : Comm) (c : List (Σ blk : Block, M blk.1 (blk.1 + blk.2)))
    (hacc : (positionalWindowScheme Γm Γ Op D Context μ finalize a b v P hc hP).V h c) :
    c.length ≤ D.bound a b := by
  obtain ⟨hmap, _, _⟩ := hacc
  have hlen : c.length = (D.cover a b).length := by
    have := congrArg List.length hmap
    simpa using this
  rw [hlen]
  exact D.count a b

/-! ## The size of a certificate

The module doc's "The size of a certificate, and which members it is
bounded for" is the argument; these are its statements. -/

/-- A size on a positional carrier: the cost of one summary of `[a, b)`, in
    the carrier's own units (entries, digests). Explicit in both endpoints
    because the carrier is. -/
abbrev Size (M : Nat → Nat → Type) := (a b : Nat) → M a b → Nat

/-- **`FoldBounded`**: every window's fold costs at most `s` of the
    window's width — a bound on the summaries that folds actually produce,
    not on every inhabitant of the carrier. -/
def FoldBounded (size : Size M) (μ : PositionalMeasure M Entry) (s : Nat → Nat) : Prop :=
  ∀ (w : Record Entry) (a b : Nat) (hab : a ≤ b) (hb : b ≤ w.length),
    size a b (positionalFold Γm μ w a b hab hb) ≤ s (b - a)

/-- The cost of a certificate: the summed sizes of its opened summaries.
    Block descriptors are not counted; there are at most
    `D.bound a b` of them (`positionalWindowScheme_certLen`). -/
def certCost (size : Size M) (c : List (Σ blk : Block, M blk.1 (blk.1 + blk.2))) : Nat :=
  (c.map fun p => size _ _ p.2).sum

/-- The cost of a certificate is at most its length times any per-opening
    bound. -/
theorem certCost_le (size : Size M) (c : List (Σ blk : Block, M blk.1 (blk.1 + blk.2))) (k : Nat)
    (h : ∀ p ∈ c, size _ _ p.2 ≤ k) : certCost size c ≤ c.length * k := by
  have hsum_le : ∀ (l : List Nat), (∀ x ∈ l, x ≤ k) → l.sum ≤ l.length * k := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons y ys ih =>
        intro hk
        rw [List.sum_cons, List.length_cons]
        have hy : y ≤ k := hk y List.mem_cons_self
        have hys : ys.sum ≤ ys.length * k := ih (fun x hx => hk x (List.mem_cons_of_mem y hx))
        have hexpand : (ys.length + 1) * k = ys.length * k + k := by
          rw [Nat.add_mul, Nat.one_mul]
        omega
  show (c.map fun p => size _ _ p.2).sum ≤ c.length * k
  have hle := hsum_le (c.map fun p => size _ _ p.2) (by
    intro x hx
    obtain ⟨p, hp, hxeq⟩ := List.mem_map.mp hx
    subst hxeq
    exact h p hp)
  have hmaplen : (c.map fun p => size _ _ p.2).length = c.length := by simp
  rwa [hmaplen] at hle

/-- **`positionalWindowScheme_certCost`**: an accepted certificate for a
    `FoldBounded` measure costs at most the decomposition's opening bound
    times `s` of the window's width. Every accepted certificate at `Γ.C w`
    is covered, not only the honest one: `OpeningSound` makes each opened
    summary the true fold of its block, which costs at most `s` of that
    block's width. That width is at most `b - a`: a positive-width block is
    one of the blocks `D.consecutive` sums to `b - a`, and a zero-width
    block has width `0`. `s` is asked to be monotone so that `s` of the
    block's width is at most `s (b - a)`. There are at most `D.bound a b`
    openings (`positionalWindowScheme_certLen`). -/
theorem positionalWindowScheme_certCost (D : Decomposition) (Context : Type)
    (μ : PositionalMeasure M Entry) (finalize : ∀ {a b : Nat}, M a b → V) (a b : Nat) (v : V)
    (P : Block → Prop) (hc : OpeningCompleteOn Γm Γ Op μ P) (hP : ∀ a b, ∀ blk ∈ D.cover a b, P blk)
    (H : OpeningSound Γm Γ Op μ) (size : Size M) (s : Nat → Nat)
    (hs : ∀ {i j : Nat}, i ≤ j → s i ≤ s j) (hμ : FoldBounded Γm size μ s)
    (w : Record Entry) (c : List (Σ blk : Block, M blk.1 (blk.1 + blk.2)))
    (hacc : (positionalWindowScheme Γm Γ Op D Context μ finalize a b v P hc hP).V (Γ.C w) c) :
    certCost size c ≤ D.bound a b * s (b - a) := by
  have hlen : c.length ≤ D.bound a b :=
    positionalWindowScheme_certLen Γm Γ Op D Context μ finalize a b v P hc hP (Γ.C w) c hacc
  obtain ⟨hmap, hopen, _hcons, _heq, _hfin⟩ := hacc
  have hmem_le_sum : ∀ (l : List Nat) (x : Nat), x ∈ l → x ≤ l.sum := by
    intro l
    induction l with
    | nil => intro x hx; cases hx
    | cons y ys ih =>
        intro x hx
        rw [List.sum_cons]
        rcases List.mem_cons.mp hx with h | h
        · subst h; omega
        · have := ih x h; omega
  have hterm : ∀ p ∈ c, size p.1.1 (p.1.1 + p.1.2) p.2 ≤ s (b - a) := by
    intro p hp
    obtain ⟨hp', hmeq⟩ := H w p.1 p.2 (hopen p hp)
    have hmem_cover : p.1 ∈ D.cover a b := by
      have hmem : p.1 ∈ c.map Sigma.fst := List.mem_map_of_mem hp
      rwa [hmap] at hmem
    have hwid : p.1.2 ≤ b - a := by
      rcases Nat.eq_zero_or_pos p.1.2 with hz | hpz
      · omega
      · have hmemfilt : p.1 ∈ (D.cover a b).filter (fun blk => 0 < blk.2) :=
          List.mem_filter.mpr ⟨hmem_cover, by simpa using hpz⟩
        have hmemsnd : p.1.2 ∈ ((D.cover a b).filter (fun blk => 0 < blk.2)).map Prod.snd :=
          List.mem_map_of_mem hmemfilt
        have hsum := (D.consecutive a b).2
        have hle := hmem_le_sum (((D.cover a b).filter (fun blk => 0 < blk.2)).map Prod.snd)
          p.1.2 hmemsnd
        omega
    have hbound : size p.1.1 (p.1.1 + p.1.2) p.2 ≤ s p.1.2 := by
      have hraw := hμ w p.1.1 (p.1.1 + p.1.2) (Nat.le_add_right _ _) hp'
      have hw : (p.1.1 + p.1.2) - p.1.1 = p.1.2 := by omega
      rw [hw] at hraw
      rw [hmeq]
      exact hraw
    calc size p.1.1 (p.1.1 + p.1.2) p.2 ≤ s p.1.2 := hbound
      _ ≤ s (b - a) := hs hwid
  calc certCost size c ≤ c.length * s (b - a) := certCost_le size c (s (b - a)) hterm
    _ ≤ D.bound a b * s (b - a) := Nat.mul_le_mul_right _ hlen

/-- **`listFold_size`**: the free collapse's fold of `[a, b)` is the
    window's own entries, so under the size that counts entries it costs
    exactly the window's width. -/
theorem listFold_size (E : Type) (w : Record E) (a b : Nat) (hab : a ≤ b) (hb : b ≤ w.length) :
    (positionalFold (flat (listMonoid E)) (measureOf (ofListHom fun l : List E => l))
      w a b hab hb).length = b - a := by
  have hmeasure : measureOf (ofListHom (fun l : List E => l)) = fun (_ : Nat) (e : E) => [e] :=
    measureOf_ofListHom (fun l : List E => l)
  have hfold : positionalFold (flat (listMonoid E)) (measureOf (ofListHom fun l : List E => l))
      w a b hab hb = slice w a b := by
    rw [hmeasure, positionalFold_flat, rangeFold_eq_foldAll_slice]
    exact foldAll_eq_of_isListHom (listMonoid E) (fun l : List E => l) rfl (fun _ _ => rfl)
      (slice w a b)
  rw [hfold]
  show ((w.take b).drop a).length = b - a
  rw [List.length_drop, List.length_take]
  omega

/-- **`list_not_foldBounded`**: the free collapse is outside every bound
    that falls below the identity at some width `k`. At entry count, the
    fold of `[0, k)` over any record of length `k` costs `k`
    (`listFold_size`), which exceeds `s k`. `Inhabited E` supplies that
    record. -/
theorem list_not_foldBounded (E : Type) [Inhabited E] (s : Nat → Nat) (k : Nat) (hk : s k < k) :
    ¬ FoldBounded (flat (listMonoid E)) (fun _ _ (l : List E) => l.length)
        (measureOf (ofListHom fun l : List E => l)) s := by
  intro h
  have hle := h (List.replicate k default) 0 k (Nat.zero_le k) (by simp)
  simp only [] at hle
  rw [listFold_size] at hle
  simp only [Nat.sub_zero] at hle
  omega

/-- **A constant size bounds every measure.** At the size that charges `k` per
    summary, every measure over every carrier is `FoldBounded` by the constant
    `k`: a bound says nothing until its unit does. -/
theorem foldBounded_const (μ : PositionalMeasure M Entry) (k : Nat) :
    FoldBounded Γm (fun _ _ _ => k) μ (fun _ => k) :=
  fun _ _ _ _ _ => Nat.le_refl k

/-! ### The count summary

Counting the entries of a window that satisfy a predicate is a fold into
natural-number addition, position-free. At the size that charges a count its
bits, every window's count fits in `log₂ (b − a) + 1` bits, a monotone bound,
so the count's certificates are polylogarithmic in bits: `certCost` at most
the openings times `log₂ (b − a) + 1`. In machine words holding a count up to
the record's length, the same summary is constant (`foldBounded_const`). -/

/-- Natural-number addition as a fold monoid: the carrier of a count. -/
def countMonoid : FoldMonoid Nat where
  op := (· + ·)
  e := 0
  assoc := Nat.add_assoc
  id_left := Nat.zero_add
  id_right := Nat.add_zero

/-- The count measure: one for an entry satisfying `p`, zero otherwise, at
    every position. -/
def countMeasure (p : Entry → Bool) : PositionalMeasure (fun _ _ => Nat) Entry :=
  fun _ e => if p e then 1 else 0

/-- A list's count is at most its length. -/
theorem foldAll_count_le (p : Entry → Bool) (l : Record Entry) :
    foldAll countMonoid (fun e => if p e then 1 else 0) l ≤ l.length := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
      have h := foldAll_append countMonoid (fun e => if p e then 1 else 0) [x] xs
      simp only [List.singleton_append] at h
      rw [h]
      show 0 + (if p x then 1 else 0) + _ ≤ _
      simp only [List.length_cons]
      split <;> omega

/-- **The count is bounded in bits.** Every window's count costs at most
    `log₂ (b − a) + 1` bits. -/
theorem count_foldBounded (p : Entry → Bool) :
    FoldBounded (flat countMonoid) (fun _ _ n => Nat.log2 n + 1) (countMeasure p)
      (fun k => Nat.log2 k + 1) := by
  intro w a b hab hb
  show Nat.log2 (positionalFold (flat countMonoid) (fun _ e => if p e then 1 else 0)
    w a b hab hb) + 1 ≤ Nat.log2 (b - a) + 1
  rw [positionalFold_flat, rangeFold_eq_foldAll_slice]
  have hle := foldAll_count_le p (slice w a b)
  have hlen : (slice w a b).length = b - a := by
    simp only [slice, List.length_drop, List.length_take]; omega
  rw [hlen] at hle
  have := Instance.Window.log2_mono hle
  omega

/-- **The count row.** An accepted certificate for a count window over `[a, b)`
    costs at most the decomposition's opening bound times `log₂ (b − a) + 1`
    bits: `positionalWindowScheme_certCost` at the count measure, under an
    opener sound and complete on the decomposition's blocks. -/
theorem count_certCost (Opc : BlockOpener Comm (fun _ _ => Nat)) (p : Entry → Bool)
    (Dc : Decomposition) (Context : Type) (finalize : Nat → V) (a b : Nat) (v : V)
    (Pc : Block → Prop) (hc : OpeningCompleteOn (flat countMonoid) Γ Opc (countMeasure p) Pc)
    (hP : ∀ a b, ∀ blk ∈ Dc.cover a b, Pc blk)
    (H : OpeningSound (flat countMonoid) Γ Opc (countMeasure p))
    (w : Record Entry) (c : List (Σ _ : Block, Nat))
    (hacc : (positionalWindowScheme (flat countMonoid) Γ Opc Dc Context (countMeasure p)
      (fun n => finalize n) a b v Pc hc hP).V (Γ.C w) c) :
    certCost (fun _ _ n => Nat.log2 n + 1) c ≤ Dc.bound a b * (Nat.log2 (b - a) + 1) :=
  positionalWindowScheme_certCost (flat countMonoid) Γ Opc Dc Context (countMeasure p)
    (fun n => finalize n) a b v Pc hc hP H _ _
    (fun h => Nat.succ_le_succ (Instance.Window.log2_mono h)) (count_foldBounded p) w c hacc

/-! ## Recovery — the position-forgotten case

Instantiating `Γm := flat Γflat` at a position-ignoring measure recovers
`Instance.Window`'s own vocabulary exactly, at the one place the two
genuinely differ honestly stated: the claim only coincides where a window
*is* a window, `a ≤ b` — `positionalWindowClaim` has no summary, and hence no
opinion, on an inverted window, while `Instance.Window.windowClaim` is total
over every `a b` (deliberately so — see `Decomposition`'s own module doc). -/

variable {M' : Type}

/-- The positional `blockFold`, at `flat`, is exactly `Instance.Window.
    blockFold` — `Witness.Positional`'s bridge (`positionalFold_flat_blockFold`), read at
    a single block. -/
theorem blockFold_flat (Γflat : FoldMonoid M') (μ' : Entry → M') (w : Record Entry) (blk : Block)
    (hp : blk.1 + blk.2 ≤ w.length) :
    blockFold (flat Γflat) (fun _ e => μ' e) w blk hp = Instance.Window.blockFold Γflat μ' w blk :=
  positionalFold_flat_blockFold Γflat μ' w blk hp

/-- An `Instance.Window.BlockOpener`, read as a positional one at `flat` —
    the two structures' field types coincide definitionally once `M` is
    forgotten (`(fun _ _ => M') blk.1 (blk.1+blk.2)` reduces to `M'`), so this
    is a bare relabelling of the same relation. -/
def ofFlatOpener (Op' : Instance.Window.BlockOpener Comm M') : BlockOpener Comm (fun _ _ => M') where
  openBlock h blk m := Op'.openBlock h blk m

/-- Positional opening soundness at `flat`, through `ofFlatOpener`, coincides
    exactly with `Instance.Window.OpeningSound` — no scoping needed, since a
    single block's presence is meaningful at every `a b`. -/
theorem openingSound_flat_iff (Γflat : FoldMonoid M') (Op' : Instance.Window.BlockOpener Comm M')
    (μ' : Entry → M') :
    OpeningSound (flat Γflat) Γ (ofFlatOpener Op') (fun _ e => μ' e)
      ↔ Instance.Window.OpeningSound Γflat Γ Op' μ' := by
  constructor
  · intro H w blk m hopen
    obtain ⟨hp, hm⟩ := H w blk m hopen
    exact ⟨hp, by rw [hm, blockFold_flat]⟩
  · intro H' w blk m hopen
    obtain ⟨hp, hm⟩ := H' w blk m hopen
    exact ⟨hp, by rw [hm, ← blockFold_flat]⟩

/-- Positional opening completeness at `flat`, through `ofFlatOpener`,
    coincides exactly with `Instance.Window.OpeningCompleteOn`, for the same
    reason. -/
theorem openingCompleteOn_flat_iff (Γflat : FoldMonoid M') (Op' : Instance.Window.BlockOpener Comm M')
    (μ' : Entry → M') (P : Block → Prop) :
    OpeningCompleteOn (flat Γflat) Γ (ofFlatOpener Op') (fun _ e => μ' e) P
      ↔ Instance.Window.OpeningCompleteOn Γflat Γ Op' μ' P := by
  constructor
  · intro hcomp w blk hPblk hp
    have := hcomp w blk hPblk hp
    rwa [blockFold_flat] at this
  · intro hcomp w blk hPblk hp
    have := hcomp w blk hPblk hp
    rwa [← blockFold_flat] at this

/-- **The claim recovers `windowClaim`, at its honest scope.** At `flat` and
    a position-ignoring measure, `positionalWindowClaim` and `Instance.
    Window.windowClaim` agree exactly wherever the positional side can speak
    at all — `a ≤ b`. `Instance.Window.windowClaim` additionally answers
    `a > b` (with the fold's Nat-truncating identity), which no positional
    summary exists to recover: bounds-scoping is not a gap here, it is the
    class correctly declining to have an opinion on a window that is not
    one. -/
theorem positionalWindowClaim_flat_iff (Γflat : FoldMonoid M') (μ' : Entry → M') (finalize : M' → V)
    {a b : Nat} (hab : a ≤ b) (v : V) (w : Record Entry) (ξ : Context) :
    positionalWindowClaim (flat Γflat) Context (fun _ e => μ' e) (fun {_ _} x => finalize x) a b v w ξ
      ↔ Instance.Window.windowClaim Γflat Context μ' finalize a b v w ξ := by
  have hbridge : ∀ hb : b ≤ w.length,
      positionalFold (flat Γflat) (fun _ e => μ' e) w a b hab hb
        = Instance.Window.windowFold Γflat μ' w a b := by
    intro hb; rw [positionalFold_flat]; rfl
  constructor
  · rintro ⟨_, hb, heq⟩
    exact ⟨hb, by rw [← hbridge hb]; exact heq⟩
  · rintro ⟨hb, heq⟩
    exact ⟨hab, hb, by rw [hbridge hb]; exact heq⟩

/-! ## Under the boundary theorem

`Witness.PositionalBoundary.representation` is stated over a scheme shape —
`Verify`: any `Consecutive` tiling whose blocks open, recombined through the
monoid and finalized — and four hypotheses. The construction above
discharges three of them from its own two opening hypotheses, and the
fourth is a property of the finalizer alone:
- `windowQuery_local`: the query the construction answers, `finalize` of
  the positional fold, is local in its window (`positionalFold_local`).
- `sound_of_openingSound`: `Sound` follows from `OpeningSound` alone. Every
  block of an accepted `Verify` tiling opens honestly, so the tiling's
  recombination *is* the positional fold (`recombine_eq_positionalFold`
  read through `boundaryRecombine_eq`); no cover shape is consulted. That
  is also why the concrete verifier's exact-cover match is *stricter* than
  `Verify`, never weaker — `Verify` accepts every honest tiling, `V` one.
- `complete_of_openingCompleteOn`: `Complete` follows from
  `OpeningCompleteOn` on the blocks the decomposition supplies, the
  certificate being `buildCert` over the positive-length blocks of
  `D.cover a b` — the only blocks `Decomposition.consecutive` lays out.
- `NonOverRevealing` is discharged for any finalizer injective at each
  window (`Witness.PositionalBoundary.nonOverRevealing_of_injective`);
  `compactFinalize`, the peak list itself, is one.

`accepted_verifies` is the bridge in the other direction: a certificate the
concrete verifier accepts is, with its zero-length blocks dropped, a
certificate `Verify` accepts at the same value. The filter weakens neither
side. `Decomposition` constrains its cover only through the positive-length
blocks (`consecutive` filters them, and a zero-length pin may sit at any
offset), so the unfiltered certificate need not be `Consecutive` at all;
`Verify` already admits width-zero blocks wherever they sit consecutively,
`binaryCover`'s own `(b, 0)` at `a = b` included. Nothing on the abstract
side needed generalizing.

`positionalWindow_representation` assembles the four and applies the
theorem to this construction; `compactWindow_representation` instantiates
it at `compactMonoid`, so the boundary theorem covers an exhibited
construction whose summary is bounded
(`Witness.PositionalBoundary.compactFold_length_le`). -/

/-- The window query the construction answers: the positional fold,
    finalized. -/
def windowQuery (μ : PositionalMeasure M Entry) (finalize : ∀ {a b : Nat}, M a b → V)
    (a b : Nat) (w : Record Entry) (hab : a ≤ b) (hb : b ≤ w.length) : V :=
  finalize (positionalFold Γm μ w a b hab hb)

theorem windowQuery_local (μ : PositionalMeasure M Entry) (finalize : ∀ {a b : Nat}, M a b → V) :
    Witness.PositionalBoundary.QueryLocal (windowQuery Γm μ finalize) := by
  intro a b w w' hab hb hb' hs
  show finalize (positionalFold Γm μ w a b hab hb) = finalize (positionalFold Γm μ w' a b hab hb')
  rw [positionalFold_local Γm μ w w' hab hb hb' hs]

/-- `Witness.PositionalBoundary.recombine` of an honestly opened tiling of
    `[a, b)` is the positional fold of `[a, b)` — `recombine_eq_positionalFold`
    carried across `boundaryRecombine_eq`, with the endpoint cast
    discharged. -/
theorem boundaryRecombine_honest (μ : PositionalMeasure M Entry) (w : Record Entry)
    (c : List (Σ blk : Block, M blk.1 (blk.1 + blk.2))) (a b : Nat)
    (hcons : Consecutive (c.map Sigma.fst) a) (heq : a + Witness.PositionalBoundary.sumLen c = b)
    (hhonest : ∀ p ∈ c, ∃ hp : p.1.1 + p.1.2 ≤ w.length, p.2 = blockFold Γm μ w p.1 hp)
    (hb : b ≤ w.length) :
    Witness.PositionalBoundary.recombine Γm c a b hcons heq
      = positionalFold Γm μ w a b (by omega) hb := by
  have heq' : a + (c.map (fun p => p.1.2)).sum = b := heq
  have hbound : a + (c.map (fun p => p.1.2)).sum ≤ w.length := by omega
  rw [boundaryRecombine_eq Γm c a b hcons heq,
    recombine_eq_positionalFold Γm μ w c a hcons hhonest hbound]
  exact castEnd_positionalFold Γm μ w heq' (Nat.le_add_right _ _) hbound (by omega) hb

/-- **`Sound`, from `OpeningSound` alone.** -/
theorem sound_of_openingSound (μ : PositionalMeasure M Entry) (finalize : ∀ {a b : Nat}, M a b → V)
    (H : OpeningSound Γm Γ Op μ) :
    Witness.PositionalBoundary.Sound Γm Γ Op.openBlock finalize (windowQuery Γm μ finalize) := by
  intro w a b hab hb c v hV
  obtain ⟨hcons, heq, hopen, hfin⟩ := hV
  rw [← hfin]
  show finalize (Witness.PositionalBoundary.recombine Γm c a b hcons heq)
    = finalize (positionalFold Γm μ w a b hab hb)
  rw [boundaryRecombine_honest Γm μ w c a b hcons heq (fun p hp => H w p.1 p.2 (hopen p hp)) hb]

/-- **`Complete`, from `OpeningCompleteOn` on the decomposition's blocks.**
    The certificate is `buildCert` over the positive-length blocks of
    `D.cover a b`, whose tiling and span `Decomposition.consecutive`
    supplies. -/
theorem complete_of_openingCompleteOn (D : Decomposition) (μ : PositionalMeasure M Entry)
    (finalize : ∀ {a b : Nat}, M a b → V) (P : Block → Prop) (hc : OpeningCompleteOn Γm Γ Op μ P)
    (hP : ∀ a b, ∀ blk ∈ D.cover a b, P blk) :
    Witness.PositionalBoundary.Complete Γm Γ Op.openBlock finalize (windowQuery Γm μ finalize) := by
  intro w a b hab hb
  have hpresent : ∀ blk ∈ (D.cover a b).filter (fun blk => 0 < blk.2), blk.1 + blk.2 ≤ w.length :=
    fun blk hblk => Nat.le_trans ((D.pinsEnd a b).1 blk (List.mem_filter.mp hblk).1) hb
  have hmap := buildCert_map_fst Γm μ w _ hpresent
  have hcons : Consecutive ((buildCert Γm μ w _ hpresent).map Sigma.fst) a := by
    rw [hmap]; exact (D.consecutive a b).1
  have hsum : Witness.PositionalBoundary.sumLen (buildCert Γm μ w _ hpresent) = b - a := by
    rw [Witness.PositionalBoundary.sumLen_eq, hmap]; exact (D.consecutive a b).2
  have heq : a + Witness.PositionalBoundary.sumLen (buildCert Γm μ w _ hpresent) = b := by omega
  refine ⟨buildCert Γm μ w _ hpresent, hcons, heq,
    buildCert_open Γm Γ Op μ w P hc _ hpresent (fun blk hblk => hP a b blk (List.mem_filter.mp hblk).1), ?_⟩
  rw [boundaryRecombine_honest Γm μ w _ a b hcons heq (buildCert_honest Γm μ w _ hpresent) hb]
  rfl

/-- **The bridge.** A certificate the concrete verifier accepts is, with
    its zero-length blocks dropped, one `Verify` accepts at the same value:
    the tiling, span, and recombination `V` demands of the filtered list
    are exactly `Verify`'s own, and every filtered block opened already. -/
theorem accepted_verifies (D : Decomposition) (Context : Type) (μ : PositionalMeasure M Entry)
    (finalize : ∀ {a b : Nat}, M a b → V) (a b : Nat) (v : V) (P : Block → Prop)
    (hc : OpeningCompleteOn Γm Γ Op μ P) (hP : ∀ a b, ∀ blk ∈ D.cover a b, P blk)
    (h : Comm) (c : List (Σ blk : Block, M blk.1 (blk.1 + blk.2)))
    (hacc : (positionalWindowScheme Γm Γ Op D Context μ finalize a b v P hc hP).V h c) :
    Witness.PositionalBoundary.Verify Γm Op.openBlock finalize h a b
      (c.filter (fun p => 0 < p.1.2)) v := by
  obtain ⟨_, hopen, hcons, heq, hfin⟩ := hacc
  refine ⟨hcons, heq, fun p hp => hopen p (List.mem_filter.mp hp).1, ?_⟩
  rw [boundaryRecombine_eq Γm _ a b hcons heq]
  exact hfin

/-- **The boundary theorem, applied to this construction.** Locality,
    soundness and completeness come from the construction's own opening
    hypotheses; `NonOverRevealing` is the theorem's named property of the
    finalizer, taken as given. -/
theorem positionalWindow_representation (D : Decomposition) (μ : PositionalMeasure M Entry)
    (finalize : ∀ {a b : Nat}, M a b → V) (P : Block → Prop) (hc : OpeningCompleteOn Γm Γ Op μ P)
    (hP : ∀ a b, ∀ blk ∈ D.cover a b, P blk) (H : OpeningSound Γm Γ Op μ)
    (hfaithful : Witness.PositionalBoundary.NonOverRevealing Γm Γ Op.openBlock finalize) :
    ∃ hh : Summary M Entry, IsLocalPositionalHom Γm hh ∧
      ∀ (w : Record Entry) (a b : Nat) (hab : a ≤ b) (hb : b ≤ w.length),
        windowQuery Γm μ finalize a b w hab hb = finalize (hh a b w hab hb) :=
  Witness.PositionalBoundary.representation Γm Γ Op.openBlock finalize (windowQuery Γm μ finalize)
    (windowQuery_local Γm μ finalize) (sound_of_openingSound Γm Γ Op μ finalize H)
    (complete_of_openingCompleteOn Γm Γ Op D μ finalize P hc hP) hfaithful

/-! ### The compact range, under the theorem -/

/-- The compact range's own finalizer: the peak list itself — the summary
    is what the verifier compares, so nothing is hidden. -/
def compactFinalize {Dg : Type} {a b : Nat} (m : Witness.PositionalBoundary.CompactRange Dg a b) :
    List (Block × Dg) :=
  m.1

theorem compact_nonOverRevealing {Dg : Type} (comb : Dg → Dg → Dg)
    (Op' : BlockOpener Comm (Witness.PositionalBoundary.CompactRange Dg)) :
    Witness.PositionalBoundary.NonOverRevealing (Witness.PositionalBoundary.compactMonoid comb) Γ
      Op'.openBlock compactFinalize :=
  Witness.PositionalBoundary.nonOverRevealing_of_injective _ _ _ _ (fun _ _ h => Subtype.ext h)

/-- **An exhibited construction under the boundary theorem.** The window
    scheme over `compactMonoid`, with any opener sound and complete for a
    decomposition's blocks, meets all four of `representation`'s
    hypotheses; its summary is the compact range, bounded by
    `Witness.PositionalBoundary.compactFold_length_le`. -/
theorem compactWindow_representation {Dg : Type} (comb : Dg → Dg → Dg) (leafOf : Entry → Dg)
    (Op' : BlockOpener Comm (Witness.PositionalBoundary.CompactRange Dg)) (D : Decomposition)
    (P : Block → Prop)
    (hc : OpeningCompleteOn (Witness.PositionalBoundary.compactMonoid comb) Γ Op'
      (Witness.PositionalBoundary.compactMeasure leafOf) P)
    (hP : ∀ a b, ∀ blk ∈ D.cover a b, P blk)
    (H : OpeningSound (Witness.PositionalBoundary.compactMonoid comb) Γ Op'
      (Witness.PositionalBoundary.compactMeasure leafOf)) :
    ∃ hh : Summary (Witness.PositionalBoundary.CompactRange Dg) Entry,
      IsLocalPositionalHom (Witness.PositionalBoundary.compactMonoid comb) hh ∧
      ∀ (w : Record Entry) (a b : Nat) (hab : a ≤ b) (hb : b ≤ w.length),
        windowQuery (Witness.PositionalBoundary.compactMonoid comb)
          (Witness.PositionalBoundary.compactMeasure leafOf) compactFinalize a b w hab hb
          = compactFinalize (hh a b w hab hb) :=
  positionalWindow_representation _ Γ Op' D _ compactFinalize P hc hP H
    (compact_nonOverRevealing Γ comb Op')

end Instance.PositionalWindow
