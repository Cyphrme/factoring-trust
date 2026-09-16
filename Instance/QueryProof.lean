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
not only `[0, b)`). The block infrastructure that scheme is built from — `Block`,
`blockFold`, the abstract relation `BlockOpener`, its external hypotheses
`OpeningSound`/`OpeningCompleteOn`, and their non-vacuity witness `canonicalOpener`
— lives in `Instance.Window` too, not here: `Instance.Window` is its only user, and,
through it, `Witness.Grammar`'s (`Instance.Window`'s own module doc explains the
opening relation's rationale). This module supplies what `Instance.Window` is built
from instead: the fold monoid `FoldMonoid`, the list-homomorphic fold `foldAll`,
`queryClaim` itself, and the refutation and tip instances.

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

/-! ## Provable absence of refutation, as a query proof

The grammar's own worked sentence for this instance: "I hold every refutation of c" —
a verifier can prove to itself, from a bounded prefix alone, that every entry bearing
on `c` up to that point is already in hand. The measure is parametric in an abstract
`refutes : Entry → Bool`; this file does not model what refutation of a claim means,
only that whether a given entry constitutes one is decidable per-entry — the semantics
of `refutes` is the domain's business, kept out of this generality witness exactly as
`openBlock`'s soundness is kept external (`Instance.Window.OpeningSound`) rather than
baked into `Instance.Window.BlockOpener`. -/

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
