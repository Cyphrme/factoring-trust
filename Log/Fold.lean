import Core
import Log.ListModel

/-!
# Log.Fold — the fold over the record

**Rank: structures (3), the log; the certificate side.** It reads the
model's records and claims (`Factoring.Determined`, `Factoring.Monotone`)
and, at the oracle, the characterization (`endurance_construction`). It
contributes the vocabulary the certificate side is stated in, the fold
monoid and the range claim, with one reading of the characterization:
every range claim has an enduring scheme.

A query reads a fold over the record: a measure `μ` sends each entry to a
monoid (`FoldMonoid`, three laws and nothing else, since the log stays
Mathlib-free), the entries are combined left to right (`foldAll`), and a
finalizer reads the result. The fold is a list homomorphism
(`foldAll_append`), the list monoid collects the entries themselves
(`listMonoid`), natural-number addition counts them (`countMonoid`), and
over a fixed window `[a, b)` the fold is `rangeFold`.

The claim that a window's fold takes a value (`rangeClaim`) ignores the
context (`rangeClaim_determined`), and extending the record cannot touch
entries below `b`, so it is monotone at the log (`rangeClaim_monotone`) and
has an enduring scheme at the oracle (`rangeClaim_enduring_exists`). The
window is framed take-then-drop, `(w.take b).drop a`, so that
`(w ++ u).take b = w.take b` for `b ≤ w.length` is the whole monotonicity
argument, for any `a`.
-/

namespace Log

open Factoring

section Fold

variable {Entry Context : Type}

/-! ## The fold monoid

No Mathlib: a bare structure standing in for Mathlib's `Monoid`, carrying exactly the
three laws the split lemma (`foldAll_append`) needs and nothing else. -/

/-- A monoid `(M, ⊕, ε)`, hand-rolled the same way
    `Core.Foundation.AtTheLog`'s `⊑` is: the three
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

/-- The list-homomorphism property itself (the `Σ_μ` split, at the whole-list
    case): folding a concatenation is the combine of the two folds. -/
theorem foldAll_append (xs ys : Record Entry) :
    foldAll Γm μ (xs ++ ys) = Γm.op (foldAll Γm μ xs) (foldAll Γm μ ys) := by
  show (xs ++ ys).foldl (fun a e => Γm.op a (μ e)) Γm.e = _
  rw [List.foldl_append]
  exact foldAll_acc_eq Γm μ ys (foldAll Γm μ xs)

/-- The list-valued monoid `(List E, ++, [])` — a Mathlib-free stand-in for "the set
    of entries collected so far": union is `++` (duplicates never affect the `= []`
    check every claim below performs), `[]` is the identity. -/
def listMonoid (E : Type) : FoldMonoid (List E) where
  op := (· ++ ·)
  e := []
  assoc := fun a b c => List.append_assoc a b c
  id_left := fun a => List.nil_append a
  id_right := fun a => List.append_nil a

/-- Natural-number addition as a fold monoid: the carrier of a count. -/
def countMonoid : FoldMonoid Nat where
  op := (· + ·)
  e := 0
  assoc := Nat.add_assoc
  id_left := Nat.zero_add
  id_right := Nat.add_zero

/-- The list monoid's fold of the entries themselves is the record. -/
theorem foldAll_list : ∀ w : Record Entry, foldAll (listMonoid Entry) (fun e => [e]) w = w
  | [] => rfl
  | e :: es => by
      rw [show e :: es = [e] ++ es from rfl, foldAll_append, foldAll_list es]
      rfl

end Fold

/-! ## The fold over a window -/

section Range

variable {Entry : Type}

/-- `[a, b)` of `w`, via `μ`: take the first `b` entries, then drop the first
    `a` of those. Framed this way (rather than `(w.drop a).take (b - a)`) so
    that growth past `b` leaves it unchanged by one rewrite
    (`rangeClaim_monotone`). -/
def rangeFold {M : Type} (Γm : FoldMonoid M) (μ : Entry → M) (w : Record Entry) (a b : Nat) :
    M :=
  foldAll Γm μ ((w.take b).drop a)

variable {M : Type} (Γm : FoldMonoid M) {V : Type}

/-- The range-query claim: the fold over `w[a, b)`, finalized, equals `v` — and
    `b` is actually available (`b ≤ w.length`). It ignores `ξ`, so it is
    determined by construction. -/
def rangeClaim (Context : Type) (μ : Entry → M) (finalize : M → V) (a b : Nat) (v : V) :
    Claim Entry Context :=
  fun w _ => b ≤ w.length ∧ finalize (rangeFold Γm μ w a b) = v

theorem rangeClaim_determined (Context : Type) (μ : Entry → M) (finalize : M → V) (a b : Nat)
    (v : V) : Factoring.Determined (rangeClaim Γm Context μ finalize a b v) :=
  fun _ _ _ => Iff.rfl

/-- `w ⊑ w'` leaves `w'[a, b) = w[a, b)` for `b ≤ w.length`: extending the
    record cannot touch entries below `b`, for any `a`. -/
theorem rangeClaim_monotone (Context : Type) (μ : Entry → M) (finalize : M → V) (a b : Nat)
    (v : V) : Factoring.Monotone (prefixGrowth Entry) (rangeClaim Γm Context μ finalize a b v) := by
  intro w w' ξ hφ hext
  obtain ⟨u, hu⟩ := hext
  subst hu
  obtain ⟨hble, heq⟩ := hφ
  refine ⟨by rw [List.length_append]; omega, ?_⟩
  have htake : (w ++ u).take b = w.take b := List.take_append_of_le_length hble
  have hrange : rangeFold Γm μ (w ++ u) a b = rangeFold Γm μ w a b := by
    show foldAll Γm μ (((w ++ u).take b).drop a) = foldAll Γm μ ((w.take b).drop a)
    rw [htake]
  rw [hrange]
  exact heq

/-- An enduring scheme for every range claim: `endurance_construction`
    applied to its determination and monotonicity, no new induction. -/
theorem rangeClaim_enduring_exists (Context : Type) {Comm : Type}
    (μ : Entry → M) (finalize : M → V) (Γ : Factoring.Commitment (prefixGrowth Entry) Comm) (a b : Nat) (v : V) :
    Verifiable oracle () Γ.C (prefixGrowth Entry).grow (rangeClaim Γm Context μ finalize a b v) :=
  endurance_construction Γ (rangeClaim Γm Context μ finalize a b v)
    (rangeClaim_determined Γm Context μ finalize a b v) (rangeClaim_monotone Γm Context μ finalize a b v)

/-- A fold over a one-entry record is the measure at that entry. -/
theorem foldAll_singleton {M : Type} (Γm : FoldMonoid M) (μ : Entry → M) (e : Entry) :
    foldAll Γm μ [e] = μ e := by
  show ([e] : Record Entry).foldl (fun acc e' => Γm.op acc (μ e')) Γm.e = μ e
  simp [Γm.id_left]

/-- The range fold over a one-entry record at the window `[0, 1)` is likewise
    the measure at that entry. -/
theorem rangeFold_singleton {M : Type} (Γm : FoldMonoid M) (μ : Entry → M) (e : Entry) :
    rangeFold Γm μ [e] 0 1 = μ e := by
  show foldAll Γm μ ((([e] : Record Entry).take 1).drop 0) = μ e
  simp [foldAll_singleton]

end Range

end Log
