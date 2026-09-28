import Core.Model

/-!
# Axes — determination and monotonicity

The two orthogonal axes the biconditional is built from. `Monotone` lifts `φ(w,ξ)` to
`φ(w',ξ)` along `w ⊑ w'`, holding the **same** `ξ` on both sides — an `∀ ξ'` version
would collapse the two axes together at `w' = w`.

`Context` is a parameter, not an axiom. A declaration that needs a witness
context — to project a determined claim onto — takes the instance argument
`[Nonempty Context]` on `determinedProj` and its lemmas, which
`Classical.ofNonempty`, Lean's own noncomputable witness of any `Nonempty`
type, consumes to produce it; `Classical.ofNonempty` needs no instance of its
own to supply the witness, since `[Nonempty Context]` is already a hypothesis
in scope wherever `determinedProj` is used. A declaration that needs a
separating pair of contexts — to exhibit `¬Determined` — takes the explicit
hypothesis `hnt : ∃ ξ ξ' : Context, ξ ≠ ξ'`, taken by
`exists_undetermined_claim` below and by every other theorem across the
corpus that needs a genuinely separating context pair.
-/

namespace EonEalm

/-- Record-determined: `φ`'s truth does not depend on which ambient context `ξ`
    witnesses it. The model's `Factoring.Determined`, at the list model's
    records. -/
def Determined {Entry Context : Type} (φ : Claim Entry Context) : Prop :=
  Factoring.Determined φ

/-- Monotone: a claim true at a record, in a context, stays true at every
    extension of that record, in the same context. The model's
    `Factoring.Monotone`, at growth by prefix (`prefixGrowth`). -/
def Monotone {Entry Context : Type} (φ : Claim Entry Context) : Prop :=
  Factoring.Monotone (prefixGrowth Entry) φ

section DeterminedProj

variable {Entry Context : Type} [Nonempty Context]

/-- The unique record-only projection `φ̂` of a determined claim (`[Nonempty Context]`
    licenses picking any witness context, via `Classical.ofNonempty`). -/
noncomputable def determinedProj (φ : Claim Entry Context) (_hd : Determined φ) :
    Record Entry → Prop :=
  fun w => φ w Classical.ofNonempty

theorem determinedProj_iff {φ : Claim Entry Context} (hd : Determined φ)
    (w : Record Entry) (ξ : Context) : determinedProj φ hd w ↔ φ w ξ :=
  hd w Classical.ofNonempty ξ

/-- For a determined `φ`, monotonicity lifts along `⊑` on the record-only projection
    `φ̂`. -/
theorem determinedProj_monotone {φ : Claim Entry Context} (hd : Determined φ)
    (hm : Monotone φ) (w w' : Record Entry) (h : determinedProj φ hd w) (hext : w ⊑ w') :
    determinedProj φ hd w' :=
  (determinedProj_iff hd w' Classical.ofNonempty).mpr
    (hm w w' Classical.ofNonempty ((determinedProj_iff hd w Classical.ofNonempty).mp h) hext)

end DeterminedProj

/-- `Determined` is a genuine restriction, not vacuous: some claim fails it.
    Witness: `φ := fun _ ξ => ξ = ξ₁` for a separating pair `ξ₁ ≠ ξ₂` — determination
    at `(ξ₁, ξ₂)` would force `ξ₂ = ξ₁`, contradicting the pair. One of several
    theorems across the corpus that take the separating-pair hypothesis `hnt`
    directly. -/
theorem exists_undetermined_claim {Entry Context : Type}
    (hnt : ∃ ξ ξ' : Context, ξ ≠ ξ') : ∃ φ : Claim Entry Context, ¬ Determined φ := by
  obtain ⟨ξ₁, ξ₂, hne⟩ := hnt
  refine ⟨fun _ ξ => ξ = ξ₁, fun hdet => hne ?_⟩
  exact ((hdet [] ξ₁ ξ₂).mp rfl).symm

/-- The collapse direction, showing why a separating pair is needed: a
    subsingleton `Context` would trivialize `Determined` for every claim. -/
theorem subsingleton_context_trivializes {Entry Context : Type}
    (hsub : ∀ ξ ξ' : Context, ξ = ξ') : ∀ φ : Claim Entry Context, Determined φ :=
  fun _ _ ξ ξ' => by rw [hsub ξ ξ']

end EonEalm
