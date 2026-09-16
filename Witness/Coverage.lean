import Witness.Grammar

/-!
# Witness.Coverage — the backward generative leg, stated non-definitionally

`Witness.Grammar`'s own module doc records the backward generative leg of
adequacy ("every fold is denoted by some term") as **cited, not mechanized** —
the third homomorphism theorem (Gibbons 1996). That citation is honest as far
as it goes, but the leg this file closes is narrower and mechanizable: not
"every list-homomorphic function arises from *some* associative operator" (that
representation-existence direction is Gibbons' own content, still cited, not
re-proved here), but **given** a function already known to be a list
homomorphism into a *specific* monoid, it is denoted by a term of our grammar.

**Attribution.** This narrower leg is not new mathematics: it is a
mechanization of Bird's **Homomorphism Lemma** (R.S. Bird, *An Introduction to
the Theory of Lists*, PRG-56, 1987, §2.3, Lemma 1), proved there by exactly the
construction used below — "Define `f` by the equation `f a = h[a]`. We show
`h = (⊕/)·(f*)` by induction on the length of sequences." `f` there is `μ :=
fun e => h [e]` here, `(⊕/)·(f*)` is `foldAll Γm (fun e => h [e])`, and the
induction on sequence length is the induction on `Record` in
`foldAll_eq_of_isListHom` below. The claim this file makes is that our
grammar's `checkedMoving` term realizes Bird's `(⊕/)·(f*)` construction, not
that the Homomorphism Lemma itself is a novel result.

## Why the target class is stated the way it is

The naive way to state "every fold is denoted by a term" is to hand the fold
in as a `(μ, finalize, v)` triple and observe that `Term.checkedMoving μ
finalize v` denotes it — `Iff.rfl`, since `denote` unfolds a `checkedMoving`
term to exactly that triple's own equation by definition. That statement is
**adequacy to our own construction**: the "target class" was never anything
but the image of `Term`'s constructors, so a term matching it is obtained by
inverting the constructor that built the triple in the first place. Nothing is
learned about how expressive the grammar is against an independently-specified
notion of "the things worth denoting."

`IsListHom` below closes that gap by naming the target class **structurally**,
the way a reader outside this development would recognize it: a function
`h : Record → M` is a list homomorphism when `List Entry` (`Record`,
`Core.Model`'s free monoid on `Entry` under `++`/`[]`) maps to `(M, ⊕, e)` as a
genuine monoid homomorphism — `h [] = e` and `h (xs ++ ys) = h xs ⊕ h ys`. This
is the standard definition (Bird & de Moor's *Algebra of Programming*; the same
notion Gibbons' third homomorphism theorem is stated about, and the same
citation `Witness.Grammar`'s module doc already carries) and it mentions
nothing of `Term`, `denote`, `FoldMonoid`-as-measure, or any packaging choice
this development made. A referee checks it against `Record`'s own definition
(`abbrev Record := List Entry`) and the two monoid-homomorphism laws, with no
reference back into this file's own machinery.

**On reusing `FoldMonoid`.** `IsListHom` existentially quantifies over
`Instance.QueryProof.FoldMonoid M` for the codomain's `⊕`/`e` rather than
re-declaring an identical three-field structure locally. This is safe, not
circular: `FoldMonoid` is a *bare algebraic gadget* — an associative operation
with a two-sided identity, nothing else — with no reference to `Term`,
`denote`, `Record`, or any notion of "query." It plays exactly the role
Mathlib's `Monoid` would play were this package allowed to import it (it is
not — see `AGENTS.md`'s per-package TCB discipline). Reusing it here is the
same move as reusing `Nat.log2` or `List.foldl`: borrowing a general-purpose
structure, not smuggling in the thing under test. What *would* reintroduce
circularity is defining the target class in terms
of `Term`'s own constructor shape (e.g. "there exist `μ, finalize, a, b, v`
such that …") — `IsListHom` does not do that: it is a property of `h` and an
independently-obtained monoid alone.

## What COVERAGE does and does not establish

`coverage` below shows: given `h : Record → M` and evidence `IsListHom h`, for
*every* comparison value `v : M` there is a term `t` (built from the very
monoid `IsListHom h`'s witness supplies, `μ := fun e => h [e]`, `finalize :=
id`) whose denotation is exactly "`h w = v`". The proof is a genuine induction
on the record (`foldAll_eq_of_isListHom`), driven by the `++` equation at each
`cons` step — it is not `rfl`, and could not be: `h` is an arbitrary function
constrained only by two equations, not a value built by applying a `Term`
constructor to its own fields, so there is no constructor to invert.

What this does **not** establish, and is not claimed to: that *every*
associative-operator representation of a list-homomorphic function can be
*found* from `h` alone with no further data (that is the genuinely hard
direction of the third homomorphism theorem, still cited rather than
mechanized), nor that every `Term` row (the world-measure or moving/fixed
window variants) is reachable this way — `coverage` targets the moving-window,
record-measure fragment (`Term.checkedMoving`) specifically, since that is
exactly what a bare `h : Record → M` with no context-dependence denotes.
-/

namespace Witness
namespace Coverage

open EonEalm
open Instance.QueryProof
open Witness.Grammar

variable {Entry Context : Type}

/-! ## The target class, independent of `Term`/`denote` -/

/-- **The target class.** `h : Record → M` is a list homomorphism when `Record`
    (the free monoid on `Entry` under `++`/`[]`) maps to some monoid `(M, ⊕, e)`
    as a genuine monoid homomorphism: the identity goes to the identity, and
    concatenation goes to the combine. Stated with no reference to `Term`,
    `denote`, or any packaging choice of this development — see the module doc
    for why that independence is the entire point, and for why reusing
    `FoldMonoid` here (a bare algebraic structure, not a `Term`-shaped one)
    does not reintroduce it. -/
def IsListHom {M : Type} (h : Record Entry → M) : Prop :=
  ∃ Γm : FoldMonoid M, h [] = Γm.e ∧ ∀ xs ys : Record Entry, h (xs ++ ys) = Γm.op (h xs) (h ys)

/-! ## The reconstruction, by induction on the record -/

/-- **Bird's Homomorphism Lemma** (PRG-56 §2.3, Lemma 1), mechanized: folding
    `h`'s own singleton values reconstructs `h` exactly, for **every** record —
    not merely the one(s) the hypothesis was stated about. Induction on `w`,
    `nil` discharged by `h`'s identity law and `cons` by splitting `e :: es` as
    `[e] ++ es` and applying `h`'s own `++` law (`happ`) — the hypothesis this
    proof actually uses is that equation, never "`h` already is a `foldAll`."
    `foldAll_append` (`Instance/QueryProof.lean:105`) and `foldAll_singleton`
    (`Witness/Grammar.lean`) supply the two rewrites the `cons` step needs; no
    new machinery beyond those and `happ`/`h0` themselves. -/
theorem foldAll_eq_of_isListHom {M : Type} (Γm : FoldMonoid M) (h : Record Entry → M)
    (h0 : h [] = Γm.e) (happ : ∀ xs ys : Record Entry, h (xs ++ ys) = Γm.op (h xs) (h ys))
    (w : Record Entry) :
    foldAll Γm (fun e => h [e]) w = h w := by
  induction w with
  | nil => rw [foldAll_nil, h0]
  | cons e es ih =>
      have hcons : (e :: es) = [e] ++ es := rfl
      rw [hcons, happ [e] es, foldAll_append, foldAll_singleton, ih]

/-! ## COVERAGE -/

/-- **COVERAGE.** Every list homomorphism `h` is denoted by a term: for *every*
    comparison value `v`, the claim "`h w = v`" — a predicate over the record
    stated with no reference to `Term` — is exactly `denote` of the
    `checkedMoving` term built from `IsListHom h`'s own witnessing monoid,
    `h`'s own singleton values as measure, the identity function as
    finalizer, and lower bound `a := 0` (`h w` reads the whole record, so the
    term's own `[a, now)` window is `[0, now)` here). The equality this closes
    on (`foldAll_eq_of_isListHom`) is a genuine induction over the `++`
    equation, not `rfl` — see the module doc's "what this does and does not
    establish." Destructures `hh`'s existential by pattern match rather than
    `Exists.choose`, deliberately: the goal is itself a `Prop`, so no choice
    principle is needed to extract the witnessing monoid, and the resulting
    proof term stays inside this package's existing axiom footprint
    (`#print axioms` shows no `Classical.choice`). -/
theorem coverage {M : Type} {h : Record Entry → M} (hh : IsListHom h) (v : M) :
    ∃ (Γm : FoldMonoid M) (t : @Term Entry Context M Γm M),
      ∀ w (ξ : Context), denote Context t w ξ ↔ h w = v := by
  obtain ⟨Γm, h0, happ⟩ := hh
  refine ⟨Γm, Term.checkedMoving (Γm := Γm) (fun e => h [e]) id 0 v, fun w ξ => ?_⟩
  show foldAll Γm (fun e => h [e]) (w.drop 0) = v ↔ h w = v
  rw [List.drop_zero, foldAll_eq_of_isListHom Γm h h0 happ w]

end Coverage
end Witness
