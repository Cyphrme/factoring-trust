import Effective.Computable
import Log.Calculus

/-!
# Language — a language of the computable stratum

`Log.Calculus` reads the C bit off an atom's form: an atom written in the
stratum's language (`Log.Calculus.Lang`) earns it, and the language proves
once that its folds are maps of the stratum and its tests verifier
predicates. The interface alone does not make "written in the language" a
matter of form, since a language's codes could carry proofs; a
deep-embedded language does. This module gives one at the computable
stratum (`lang`): its codes are an inductive syntax with an interpreter,
and carry no proofs.

* **Folds** (`Fold`): `last`, the last entry, if any (a last-wins monoid on
  `Option Entry`), and `count e`, how many entries are `e` (addition on
  `Nat`). Each fold reads its entries without their index.
* **Tests**: equality of the summary with a value of its carrier, a test
  of the summary alone.

Its two theorems are proved once, by cases on the codes: every fold is
primitive recursive, a right fold of a primitive recursive combine over
the record (`fold_primrec`), so `Computable` (`lang`'s `fold_fn`); and
equality on a `Primcodable` carrier is primitive recursive (`test_dec`).

The paper's running examples are written in it, and their types are
calculated, not proved: "some entry is `e₀`" is ◆ of the last entry's
being `e₀` over the whole record (`someEntry`, `someEntry_den`), typed
full (`someEntry_ty`); and the count of `e` over the first `n` entries
being `k` is a fixed window, typed full (`windowCount_ty`).
-/

namespace Effective.Language

open Factoring Log Log.Calculus

variable {Entry X : Type}

/-! ## The syntax and its interpreter -/

/-- The fold codes: the last entry, or the count of one entry. -/
inductive Fold (Entry : Type) where
  | last
  | count (e : Entry)

/-- Each fold's carrier. -/
def Fold.N : Fold Entry → Type
  | .last => Option Entry
  | .count _ => Nat

/-- The last-wins monoid on `Option Entry`: the right summary wins when it
    has an entry. -/
def lastMonoid (Entry : Type) : FoldMonoid (Option Entry) where
  op a b := b.or a
  e := none
  assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  id_left a := by cases a <;> rfl
  id_right _ := rfl

/-- Addition on `Nat`. -/
def addMonoid : FoldMonoid Nat where
  op := (· + ·)
  e := 0
  assoc := Nat.add_assoc
  id_left := Nat.zero_add
  id_right := Nat.add_zero

/-- Each fold's monoid. -/
def Fold.M : (c : Fold Entry) → FoldMonoid c.N
  | .last => lastMonoid Entry
  | .count _ => addMonoid

/-- Each fold's lift of an entry. -/
def Fold.lift [DecidableEq Entry] : (c : Fold Entry) → Nat → Entry → c.N
  | .last => fun _ x => some x
  | .count e => fun _ x => (if x = e then 1 else 0 : Nat)

/-- A fold that ignores the index is the right fold of its combine. -/
theorem foldIdx_eq_foldr {N : Type} (M : FoldMonoid N) (f : Entry → N) :
    ∀ (w : List Entry) (i : Nat), foldIdx M (fun _ x => f x) i w = w.foldr (fun x s => M.op (f x) s) M.e
  | [], _ => rfl
  | x :: xs, i => congrArg (M.op (f x)) (foldIdx_eq_foldr M f xs (i + 1))

/-- The last-entry fold reads the last entry. -/
theorem foldIdx_last (w : List Entry) (i : Nat) :
    foldIdx (lastMonoid Entry) (fun _ x => some x) i w = w.getLast? := by
  induction w generalizing i with
  | nil => rfl
  | cons x xs ih =>
    show (foldIdx (lastMonoid Entry) (fun _ x => some x) (i + 1) xs).or (some x) = _
    rw [ih]; cases xs <;> simp [List.getLast?_cons]

variable [Primcodable Entry]

/-- Each carrier's encoding. -/
@[reducible] def Fold.enc : (c : Fold Entry) → Primcodable c.N
  | .last => inferInstanceAs (Primcodable (Option Entry))
  | .count _ => inferInstanceAs (Primcodable Nat)

/-! ## The language's two theorems -/

/-- A fold whose combine and lift are primitive recursive is primitive
    recursive. -/
theorem fold_primrec {N : Type} [Primcodable N] (M : FoldMonoid N) {f : Entry → N}
    (hop : Primrec₂ M.op) (hf : Primrec f) : Primrec (foldIdx M (fun _ x => f x) 0) :=
  (Primrec.list_foldr (σ := N) Primrec.id (Primrec.const M.e)
      (hop.comp (hf.comp (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)).to₂).of_eq
    fun w => (foldIdx_eq_foldr M f w 0).symm

/-- **Every coded test is primitive recursive**: equality with a value of a
    `Primcodable` carrier. -/
theorem Fold.test_primrec [Primcodable X] (c : Fold Entry) (v : c.N) :
    @PrimrecPred _ (@Primcodable.prod _ _ c.enc _) (fun p : c.N × X => p.1 = v) :=
  letI := c.enc
  Primrec.eq.comp Primrec.fst (Primrec.const v)

variable [DecidableEq Entry]

/-- **Every coded fold is primitive recursive**, by cases on the code. -/
theorem Fold.primrec : (c : Fold Entry) →
    @Primrec _ _ _ c.enc (foldIdx c.M c.lift 0)
  | .last => fold_primrec (lastMonoid Entry)
      ((Primrec.option_orElse.comp Primrec.snd Primrec.fst).of_eq fun p => by
        cases p.2 <;> rfl)
      Primrec.option_some
  | .count e => fold_primrec addMonoid Primrec.nat_add
      (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const e)) (Primrec.const 1)
        (Primrec.const 0))

variable [Primcodable X]

/-- **The language of the computable stratum**: the fold codes, equality
    tests, and the two theorems proved once over the codes. -/
def lang : Lang Entry X (S := computable) (inferInstance : Primcodable (Record Entry))
    (inferInstance : Primcodable X) where
  Code := Fold Entry
  N := Fold.N
  eN := Fold.enc
  M := Fold.M
  lift := Fold.lift
  TCode := Fold.N
  test _ v := .log (· = v)
  fold_fn c := letI := c.enc; (Fold.primrec c).to_comp
  test_dec c v := letI := c.enc; (Fold.test_primrec (X := X) c v).computablePred
  take_fn n := (Primrec.list_take.comp (Primrec.const n) Primrec.id).to_comp
  len_dec n := (Primrec.nat_le.comp (Primrec.const n) Primrec.list_length).computablePred

/-! ## The running examples -/

/-- "Some entry is `e₀`", written in the language: ◆ of the last entry's
    being `e₀`, over the whole record. -/
def someEntry (e₀ : Entry) : Term (foldHost (lang (Entry := Entry) (X := X)) computable_closed) :=
  .once (.atom (.program (Fold.last : Fold Entry) (some e₀ : Option Entry) .whole))

/-- It denotes presence: `e₀` is an entry of the record. -/
theorem someEntry_den (e₀ : Entry) : (someEntry (X := X) e₀).den = fun w _ => e₀ ∈ w := by
  rw [← exists_is_once_last e₀]
  show once _ (foldClaim (lastMonoid Entry) (fun _ x => some x) (.log (· = some e₀)) .whole) = _
  congr 1
  funext w ξ
  exact propext ((foldClaim_whole_iff _ _ _ w ξ).trans (by rw [foldIdx_last]; rfl))

/-- Its calculated type is full: it is verifiable for good, by form. -/
theorem someEntry_ty (e₀ : Entry) : (someEntry (X := X) e₀).ty = ⟨true, true, true⟩ := rfl

/-- The count of `e` over the first `n` entries is `k`, written in the
    language over a fixed window; its calculated type is full. -/
theorem windowCount_ty (e : Entry) (n k : Nat) :
    (Term.atom (H := foldHost (lang (Entry := Entry) (X := X)) computable_closed)
      (.program (Fold.count e) (k : Nat) (.fixed n))).ty = ⟨true, true, true⟩ := rfl

end Effective.Language
