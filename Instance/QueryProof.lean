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

`queryClaim` admits an enduring-sound scheme immediately: it is `Determined` and
`Monotone`, so `endurance_construction` (`Core.Endurance`'s reverse leg) hands one
back at the oracle stratum (`hasChecker_trivial`) — "the constructed verifier IS the
demonstration," per the design note this module implements. Its certificate is the
whole witnessing prefix, not succinct.

The bounded, succinct scheme for this same claim — a certificate of at most
`Nat.log2 b + 1` block summaries, each opened against the commitment through an
**abstract** opening relation `openBlock` — lives in `Instance.Window`
(`Instance.Window.prefixScheme`, the `a = 0` specialization of `Instance.Window.
windowScheme` at `Instance.Window.binaryCover`, which reaches every window `[a, b)`,
not only `[0, b)`). This module supplies the shared infrastructure that scheme is
built from: `Block`, `blockFold`, the abstract relation `BlockOpener`, its two
external hypotheses `OpeningSound`/`OpeningComplete`, and their non-vacuity witness
`canonicalOpener`.

`OpeningSound` (**H**) is the collision-freeness grant made local to `openBlock`
alone — every accepted opening (a) equals the block's true fold and (b) is only ever
accepted for a block genuinely present in the record — rather than assumed of
`Commitment` itself, plus the presence half needed to recover `queryClaim`'s own
`b ≤ w.length` conjunct from acceptance alone. `H` is never a field of
`BlockOpener` and never an axiom: it is threaded on every theorem that needs it,
exactly as `hfiber` is threaded through `Instance.Identity`/`Instance.SuretyLite`.
`OpeningComplete`'s own quantifier is scoped to present blocks for the same
reason, and is not merely a stylistic match: left unscoped it would be jointly
unsatisfiable with `H`'s presence conjunct for *any* `openBlock` (a present-block
opening and an unconditional one collide on every out-of-range block), which
`canonicalOpener_sound`/`canonicalOpener_complete` confirm is not the case for the
scoped form — a non-vacuity check in the same spirit as `Core.Commitment.
idCommitment`.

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

variable {Entry Context : Type}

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
def foldAll (w : Record Entry) : M := w.foldl (fun acc e => Γm.op acc (μ e)) Γm.e

theorem foldAll_nil : foldAll Γm μ [] = Γm.e := rfl

/-- Folding from an arbitrary accumulator `acc` is `acc` combined with folding from
    `ε` — the single induction every other fold-splitting fact in this file reduces
    to (associativity absorbing the accumulator one step at a time). -/
theorem foldAll_acc_eq (l : Record Entry) (acc : M) :
    l.foldl (fun a e => Γm.op a (μ e)) acc = Γm.op acc (foldAll Γm μ l) := by
  induction l generalizing acc with
  | nil => simp [foldAll, Γm.id_right]
  | cons e es ih =>
      show es.foldl (fun a e => Γm.op a (μ e)) (Γm.op acc (μ e))
        = Γm.op acc (foldAll Γm μ (e :: es))
      have hcons : foldAll Γm μ (e :: es) = Γm.op (μ e) (foldAll Γm μ es) := by
        show es.foldl (fun a e => Γm.op a (μ e)) (Γm.op Γm.e (μ e))
          = Γm.op (μ e) (foldAll Γm μ es)
        rw [ih (Γm.op Γm.e (μ e)), Γm.id_left]
      rw [ih (Γm.op acc (μ e)), hcons, Γm.assoc]

/-- The list-homomorphism property itself (fold-closed-log §3's `Σ_μ` split, Lemma 3.3,
    specialized to the whole-list case): folding a concatenation is the combine of the
    two folds. -/
theorem foldAll_append (xs ys : Record Entry) :
    foldAll Γm μ (xs ++ ys) = Γm.op (foldAll Γm μ xs) (foldAll Γm μ ys) := by
  show (xs ++ ys).foldl (fun a e => Γm.op a (μ e)) Γm.e = _
  rw [List.foldl_append]
  exact foldAll_acc_eq Γm μ ys (foldAll Γm μ xs)

/-- The prefix-range query `Σ_μ [0, b)` — the object this instance exhibits a
    verification scheme for. -/
def prefixFold (w : Record Entry) (b : Nat) : M := foldAll Γm μ (w.take b)

/-! ## The block infrastructure shared with `Instance.Window`

`Block` and `blockFold` are the vocabulary the abstract opening relation below is
stated over — reused verbatim by `Instance.Window`'s `Decomposition`/`windowScheme`,
which supplies the concrete, aligned decomposition and the bounded scheme, both for
this module's own `queryClaim` (`Instance.Window.prefixScheme`) and for every window
`[a, b)`. -/

/-- A block: an offset and a length, identifying the sub-range `[off, off + len)`. -/
abbrev Block := Nat × Nat

/-- The true fold of a single block within a given record — what an honest opening
    must equal, and what an opening-complete `BlockOpener` supplies directly
    (`OpeningComplete`). -/
def blockFold (w : Record Entry) (blk : Block) : M := foldAll Γm μ ((w.drop blk.1).take blk.2)

/-! ## The claim -/

variable {V : Type} (finalize : M → V)

/-- The prefix-range query claim: the fold over `w`'s first `b` entries, finalized,
    equals `v` — and `b` is actually available (`b ≤ w.length`). Ignores `ξ`
    (`Determined`) by construction. -/
def queryClaim (Context : Type) (b : Nat) (v : V) : Claim Entry Context :=
  fun w _ => b ≤ w.length ∧ finalize (prefixFold Γm μ w b) = v

theorem queryClaim_determined (b : Nat) (v : V) :
    Determined (queryClaim Γm μ finalize Context b v) :=
  fun _ _ _ => Iff.rfl

/-- `w ⊑ w'` leaves `w'.take b = w.take b` for `b ≤ w.length` (fold-closed-log's
    monotone-boundary fact, Theorem 6.2, specialized to a fixed prefix length): the
    query's answer about a committed prefix survives every extension. -/
theorem queryClaim_monotone (b : Nat) (v : V) : Monotone (queryClaim Γm μ finalize Context b v) := by
  intro w w' ξ hφ hext
  obtain ⟨u, hu⟩ := hext
  subst hu
  obtain ⟨hble, heq⟩ := hφ
  refine ⟨by rw [List.length_append]; omega, ?_⟩
  have htake : prefixFold Γm μ (w ++ u) b = prefixFold Γm μ w b := by
    show foldAll Γm μ ((w ++ u).take b) = foldAll Γm μ (w.take b)
    rw [List.take_append_of_le_length hble]
  rw [htake]
  exact heq

/-- `C`, at the oracle stratum: trivially satisfiable, per `Core.Corollaries.
    hasChecker_trivial` — the same triviality every instance in this corpus cites
    rather than re-derives (a genuinely certifiable witness is a follow-up-paper
    concern, per `Instance.SuretyLite`'s own module doc). -/
theorem queryClaim_hnp [Nonempty Context] (b : Nat) (v : V) :
    HasChecker (determinedProj (queryClaim Γm μ finalize Context b v)
      (queryClaim_determined Γm μ finalize b v)) :=
  hasChecker_trivial _

/-! ## The scheme, obtained from the biconditional's reverse leg

`queryClaim` is `Determined` and `Monotone`; `endurance_construction` (`Core.
Endurance`'s ⟸ direction) therefore hands back an enduring-sound scheme with no
further work — the constructed verifier IS the demonstration. Its certificate is the
generic one (`Record × Unit × Γ.VCProof`, from `hasChecker_trivial`'s `Witness :=
Unit`), i.e. the whole witnessing prefix: this leg proves existence, not succinctness,
which is exactly why the concrete, bounded scheme is exhibited separately
(`Instance.Window.prefixScheme`). -/

theorem queryClaim_enduring_exists [Nonempty Context] {Comm : Type} (Γ : Commitment Entry Comm) (b : Nat) (v : V) :
    ∃ S : Scheme Γ (queryClaim Γm μ finalize Context b v), EnduringSound S :=
  endurance_construction Γ (queryClaim Γm μ finalize Context b v)
    (queryClaim_determined Γm μ finalize b v)
    (queryClaim_monotone Γm μ finalize b v) (queryClaim_hnp Γm μ finalize b v)

/-! ## The abstract opening relation

`BlockOpener` carries the abstract opening relation alone — "a small structure," per
the design note this module implements — and nothing else: soundness (`H`,
`OpeningSound`) and opening-completeness (`OpeningComplete`) are both external
hypotheses on the theorems that consume them, never fields, exactly as `Core.
Commitment`'s module doc distinguishes `binding` (a field, unconditionally required)
from the collision extraction that discharges `Commitment.soundness` at the effective
stratum (cited, conditional). `Instance.Window.windowScheme` is the concrete scheme
built against this relation; `canonicalOpener` below is this module's own non-vacuity
witness that `OpeningSound` and `OpeningComplete` are jointly satisfiable. -/

/-- The abstract block-opening relation, bundled alone. -/
structure BlockOpener (Comm : Type) (M : Type) where
  /-- `openBlock h blk m` reads "the certificate's claim that block `blk` folds to `m`
      opens against commitment `h`." -/
  openBlock : Comm → Block → M → Prop

variable {Comm : Type} (Γ : Commitment Entry Comm) (Op : BlockOpener Comm M)

/-- **H** — block-opening soundness, the collision-freeness grant made local: every
    accepted opening (a) equals the true fold of that block within the record that
    produced the commitment, and (b) is only ever accepted for a block genuinely
    *present* in that record (`blk.1 + blk.2 ≤ w.length`) — the abstract analogue of
    "an authentication path cannot be produced for a leaf the tree does not yet
    have," and exactly what recovers `queryClaim`'s own `b ≤ w.length` conjunct from
    acceptance alone (`Instance.Window.prefixScheme_snapshotSound`). A hypothesis,
    never a field, never an axiom. -/
def OpeningSound : Prop :=
  ∀ w blk m, Op.openBlock (Γ.C w) blk m → blk.1 + blk.2 ≤ w.length ∧ m = blockFold Γm μ w blk

/-- Opening completeness: the true fold of every *present* block (`blk.1 + blk.2 ≤
    w.length` — an out-of-range block is not something an honest prover ever holds a
    genuine opening for, so completeness is scoped to it, exactly the blocks `H`'s
    presence conjunct concerns) opens against the record's own commitment. Scoping to
    presence is load-bearing, not cosmetic: an unscoped `∀ w blk` here would demand
    acceptance for a block `H` simultaneously forbids (`blk.1 + blk.2 > w.length`),
    making `OpeningSound ∧ OpeningComplete` jointly unsatisfiable by *any* `openBlock`
    — `canonicalOpener_sound`/`canonicalOpener_complete` below are the non-vacuity
    check that this scoped form is not itself vacuous. -/
def OpeningComplete : Prop :=
  ∀ w blk, blk.1 + blk.2 ≤ w.length → Op.openBlock (Γ.C w) blk (blockFold Γm μ w blk)

/-- The canonical block opener: an opening is accepted exactly when it is the true
    fold of a genuinely present block of *some* record committing to the given
    commitment — well-defined (in the sense of forcing a unique witnessing record)
    by `Γ.binding`'s injectivity, which is also exactly what makes it sound. Confirms
    `OpeningSound` and `OpeningComplete` are jointly satisfiable, not merely
    individually — the non-vacuity witness `Core.Commitment.idCommitment` supplies
    for `Commitment` itself. -/
def canonicalOpener : BlockOpener Comm M where
  openBlock h blk m := ∃ w, Γ.C w = h ∧ blk.1 + blk.2 ≤ w.length ∧ m = blockFold Γm μ w blk

theorem canonicalOpener_sound : OpeningSound Γm μ Γ (canonicalOpener Γm μ Γ) := by
  intro w blk m hopen
  obtain ⟨w', hw', hpresent, hm⟩ := hopen
  have hww' : w' = w := Γ.binding w' w hw'
  subst hww'
  exact ⟨hpresent, hm⟩

theorem canonicalOpener_complete : OpeningComplete Γm μ Γ (canonicalOpener Γm μ Γ) := by
  intro w blk hpresent
  exact ⟨w, rfl, hpresent, rfl⟩

/-- The pointwise foldl-congruence step a snapshot-soundness proof over opened block
    certificates needs — `Instance.Window.windowScheme_snapshotSound` is its consumer,
    nothing in this module uses it locally: if every element's summary agrees with
    `g'` applied to its image under `f`, folding by the summary directly matches
    folding the image list by `g'`. -/
theorem foldl_congr_of_pointwise {α β : Type} (l : List α) (f : α → β) (g : α → M)
    (g' : β → M) (init : M) (h : ∀ p ∈ l, g p = g' (f p)) :
    l.foldl (fun acc p => Γm.op acc (g p)) init
      = (l.map f).foldl (fun acc x => Γm.op acc (g' x)) init := by
  induction l generalizing init with
  | nil => simp
  | cons p ps ih =>
      simp only [List.foldl_cons, List.map_cons]
      rw [h p List.mem_cons_self]
      exact ih (Γm.op init (g' (f p))) (fun q hq => h q (List.mem_cons_of_mem p hq))

/-! ## Provable absence of refutation, as a query proof

The grammar's own worked sentence for this instance: "I hold every refutation of c" —
a verifier can prove to itself, from a bounded prefix alone, that every entry bearing
on `c` up to that point is already in hand. The measure is parametric in an abstract
`refutes : Entry → Bool`; this file does not model what refutation of a claim means,
only that whether a given entry constitutes one is decidable per-entry — the semantics
of `refutes` is the domain's business, kept out of this generality witness exactly as
`openBlock`'s soundness is kept external (`OpeningSound`) rather than baked into
`BlockOpener`. -/

/-- The list-valued monoid `(List E, ++, [])` — a Mathlib-free stand-in for "the set
    of entries collected so far": union is `++` (duplicates never affect the `= []`
    check every claim below performs), `[]` is the identity. -/
def listMonoid (E : Type) : FoldMonoid (List E) where
  op := (· ++ ·)
  e := []
  assoc := fun a b c => List.append_assoc a b c
  id_left := fun a => List.nil_append a
  id_right := fun a => List.append_nil a

/-- The refutation measure: an entry contributes itself when it refutes the claim under
    audit, nothing otherwise. Parametric in `refutes` — the abstract predicate is the
    whole interface; what makes an entry a refutation is the follow-up paper's
    business, not this one's. -/
def refuteMeasure (refutes : Entry → Bool) (e : Entry) : List Entry :=
  if refutes e then [e] else []

/-- **Absence of refutation, fixed window**: "no entry in `[0, b)` refutes c," as
    a `queryClaim` instance — the fold accumulates every refuting entry seen so
    far, finalized by `List.isEmpty`. -/
def refutationAbsenceClaim (refutes : Entry → Bool) (b : Nat) : Claim Entry Context :=
  queryClaim (listMonoid Entry) (refuteMeasure refutes) List.isEmpty Context b true

theorem refutationAbsence_determined (refutes : Entry → Bool) (b : Nat) :
    Determined (refutationAbsenceClaim (Context := Context) refutes b) :=
  queryClaim_determined (listMonoid Entry) (refuteMeasure refutes) List.isEmpty b true

theorem refutationAbsence_monotone (refutes : Entry → Bool) (b : Nat) :
    Monotone (refutationAbsenceClaim (Context := Context) refutes b) :=
  queryClaim_monotone (listMonoid Entry) (refuteMeasure refutes) List.isEmpty b true

theorem refutationAbsence_hnp [Nonempty Context] (refutes : Entry → Bool) (b : Nat) :
    HasChecker (determinedProj (refutationAbsenceClaim (Context := Context) refutes b)
      (refutationAbsence_determined refutes b)) :=
  queryClaim_hnp (listMonoid Entry) (refuteMeasure refutes) List.isEmpty b true

/-- The enduring scheme, at the oracle stratum, exactly as `queryClaim_enduring_exists`
    hands it to every instance of the query class. -/
theorem refutationAbsence_enduring_exists [Nonempty Context] (refutes : Entry → Bool)
    {Comm : Type} (Γ : Commitment Entry Comm) (b : Nat) :
    ∃ S : Scheme Γ (refutationAbsenceClaim (Context := Context) refutes b), EnduringSound S :=
  queryClaim_enduring_exists (listMonoid Entry) (refuteMeasure refutes) List.isEmpty Γ b true

/-! The bound on the number of block **openings** this instance's certificates carry
(`Instance.Window.refutationAbsence_certLen`) lives in `Instance.Window`, over
`prefixScheme` rather than a scheme local to this module — see that module's own doc
for why the bounded, succinct scheme for `queryClaim` lives there.

## The contrast — the same measure over the moving window

The single parameter that makes query proofs load-bearing: swap the fixed window for
the current record and the very same measure is no longer `Monotone` — the next
refuting entry flips the answer. Absence over `[0, b)` is `Proven(⊥)` and endures;
absence over `[0, now)` does not. -/

/-- **Absence of refutation, moving window**: "no entry anywhere in the record
    refutes c" — the same measure, folded over the whole record rather than a
    fixed prefix. -/
def movingAbsenceClaim (refutes : Entry → Bool) : Claim Entry Context :=
  fun w _ => foldAll (listMonoid Entry) (refuteMeasure refutes) w = []

theorem movingAbsence_determined (refutes : Entry → Bool) :
    Determined (movingAbsenceClaim (Context := Context) refutes) :=
  fun _ _ _ => Iff.rfl

/-- **The contrast itself**: not `Monotone` — appending a single refuting entry `e`
    flips the claim from holding (at `[]`) to failing (at `[e]`). Parametric in the
    witnessing entry `e`, in the idiom `isTip_not_monotone` uses: no `Entry`
    inhabitant may be assumed. -/
theorem movingAbsence_not_monotone (refutes : Entry → Bool) (e : Entry)
    (he : refutes e = true) (ξ : Context) :
    ¬ Monotone (movingAbsenceClaim (Context := Context) refutes) := by
  intro hmono
  have h0 : movingAbsenceClaim refutes [] ξ := by
    show foldAll (listMonoid Entry) (refuteMeasure refutes) [] = []
    rfl
  have hext : ([] : Record Entry) ⊑ [e] := ⟨[e], rfl⟩
  have hfail : movingAbsenceClaim refutes [e] ξ := hmono [] [e] ξ h0 hext
  have hcompute : foldAll (listMonoid Entry) (refuteMeasure refutes) [e] = refuteMeasure refutes e := by
    show ([e] : Record Entry).foldl
        (fun acc x => (listMonoid Entry).op acc (refuteMeasure refutes x)) (listMonoid Entry).e
      = refuteMeasure refutes e
    simp [listMonoid]
  have hfail' : foldAll (listMonoid Entry) (refuteMeasure refutes) [e] = [] := hfail
  rw [hcompute] at hfail'
  simp [refuteMeasure, he] at hfail'

/-! ## Row 3 — the currency witness, beside the query scheme

`isTip w₀` is `queryClaim`'s dual: the query-proofs model's Corollary 6.3, "no proof of
currency," restated in this model's own `Claim` type. -/

/-- "The record is exactly `w₀`" — `Determined` (ignores `ξ`), refuted by the very next
    append. -/
def isTip (w₀ : Record Entry) : Claim Entry Context := fun w _ => w = w₀

theorem isTip_determined (w₀ : Record Entry) : Determined (isTip (Context := Context) w₀) :=
  fun _ _ _ => Iff.rfl

/-- Not `Monotone`: `w₀ ⊑ w₀ ++ [e]`, but `isTip w₀` holds at `w₀` and fails at
    `w₀ ++ [e]` — the `[] → [e]` flip idiom `Witness.Cells.absenceClaim_not_monotone`
    uses, parametric in `e` since `Entry` (`Core.Model`'s own type parameter)
    carries no inhabitedness assumption. -/
theorem isTip_not_monotone (w₀ : Record Entry) (e : Entry) (ξ : Context) :
    ¬ Monotone (isTip (Context := Context) w₀) := by
  intro hmono
  have h0 : isTip w₀ w₀ ξ := rfl
  have hext : w₀ ⊑ w₀ ++ [e] := ⟨[e], rfl⟩
  have heq : w₀ ++ [e] = w₀ := hmono w₀ (w₀ ++ [e]) ξ h0 hext
  have hlen : (w₀ ++ [e]).length = w₀.length := by rw [heq]
  simp at hlen

/-- The connection to the endurance biconditional: `isTip` admits no enduring-sound
    scheme at any commitment, at the oracle stratum — `eon_trilemma_impossibility`
    applied, the query scheme's positive result mirrored by its negative complement. -/
theorem isTip_no_enduring_scheme {Comm : Type} (Γ : Commitment Entry Comm)
    (w₀ : Record Entry)
    (e : Entry) (ξ : Context) :
    ¬ ∃ S : Scheme Γ (isTip (Context := Context) w₀), EnduringSound S :=
  haveI : Nonempty Context := ⟨ξ⟩
  eon_trilemma_impossibility Γ (isTip w₀) (isTip_determined w₀) (hasChecker_trivial _)
    (isTip_not_monotone w₀ e ξ)

end Instance.QueryProof
