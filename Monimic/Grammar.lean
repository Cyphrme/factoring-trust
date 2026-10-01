import Instance.QueryProof

/-!
# Monimic.Grammar — the range fold

A query reads a fold over a window of the record: a measure `μ` sends each
entry to a monoid, the window's entries are combined, and a finalizer reads
the result. This module holds the fold over a fixed window `[a, b)`
(`rangeFold`), the claim that it takes a value (`rangeClaim`), and the
facts every window claim rests on: the claim ignores the context
(`rangeClaim_determined`), and extending the record cannot touch entries
below `b`, so it is monotone at the log (`rangeClaim_monotone`) and has an
enduring scheme at the oracle (`rangeClaim_enduring_exists`).

The window is framed take-then-drop, `(w.take b).drop a`, rather than
`(w.drop a).take (b - a)`: `(w ++ u).take b = w.take b` for `b ≤ w.length`
is then the whole monotonicity argument, for any `a`. The query terms that
read these folds, positionally, are `Monimic.PositionalGrammar`'s; over a
monoid that forgets positions their fold is this one
(`Monimic.Positional.positionalFold_flat`).
-/

namespace Monimic
namespace Grammar

open Factoring
open Instance.QueryProof

variable {Entry : Type}

/-- `[a, b)` of `w`, via `μ`: take the first `b` entries, then drop the first
    `a` of those. Framed this way (rather than `(w.drop a).take (b - a)`) so
    that `rangeClaim_monotone` extends `queryClaim_monotone`'s own proof by one
    rewrite — see the module doc. -/
def rangeFold {M : Type} (Γm : FoldMonoid M) (μ : Entry → M) (w : Record Entry) (a b : Nat) :
    M :=
  foldAll Γm μ ((w.take b).drop a)

variable {M : Type} (Γm : FoldMonoid M) {V : Type}

/-- The range-query claim: the fold over `w[a, b)`, finalized, equals `v` — and
    `b` is actually available (`b ≤ w.length`). Ignores `ξ` (`Determined`) by
    construction, exactly as `queryClaim` does. -/
def rangeClaim (Context : Type) (μ : Entry → M) (finalize : M → V) (a b : Nat) (v : V) :
    Claim Entry Context :=
  fun w _ => b ≤ w.length ∧ finalize (rangeFold Γm μ w a b) = v

theorem rangeClaim_determined (Context : Type) (μ : Entry → M) (finalize : M → V) (a b : Nat)
    (v : V) : Factoring.Determined (rangeClaim Γm Context μ finalize a b v) :=
  fun _ _ _ => Iff.rfl

/-- `w ⊑ w'` leaves `w'[a, b) = w[a, b)` for `b ≤ w.length`: extending the
    record cannot touch entries below `b`, for any `a` — the one-rewrite
    extension of `queryClaim_monotone` the module doc promises. -/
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

/-- The scheme, obtained the same way `queryClaim_enduring_exists` is —
    `endurance_construction` applied to `rangeClaim`'s `Determined`/`Monotone`
    facts, no new induction. -/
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

end Grammar
end Monimic
