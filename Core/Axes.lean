import Core.Model

/-!
# Axes — determination and monotonicity

The two orthogonal axes the biconditional is built from. `Monotone` lifts `φ(w,ξ)` to
`φ(w',ξ)` along `w ⊑ w'`, holding the **same** `ξ` on both sides — an `∀ ξ'` version
would collapse the two axes together at `w' = w`.

`Context.inhabited` and `Context.nontrivial` are no longer axioms. The former's
role — a witness context to project a determined claim onto — becomes the
instance argument `[Nonempty Context]` on `determinedProj` and its lemmas,
discharged concretely via `Classical.ofNonempty`, Lean's own noncomputable
witness of any `Nonempty` type. This development's own former axiom-era
global `Inhabited Context` instance (derived from `Context.inhabited`, read
off as `default`) is gone along with the axiom; `Classical.ofNonempty` needs
no instance of its own to supply the witness, since `[Nonempty Context]` is
already a hypothesis in scope wherever `determinedProj` is used. The latter's
role — a separating pair of contexts to exhibit `¬Determined` — becomes the
explicit hypothesis `hnt : ∃ ξ ξ' : Context, ξ ≠ ξ'`, taken by
`exists_undetermined_claim` below and by every other theorem across the
corpus that needs a genuinely separating context pair, rather than a single
consumer.
-/

namespace EonEalm

/-- Record-determined: `φ`'s truth does not depend on which ambient context `ξ`
    witnesses it. -/
def Determined {Entry Context : Type} (φ : Claim Entry Context) : Prop :=
  ∀ w ξ ξ', φ w ξ ↔ φ w ξ'

/-- Monotone (same context): a determined-projection witness survives extension. -/
def Monotone {Entry Context : Type} (φ : Claim Entry Context) : Prop :=
  ∀ w w' ξ, φ w ξ → w ⊑ w' → φ w' ξ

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
    at `(ξ₁, ξ₂)` would force `ξ₂ = ξ₁`, contradicting the pair. This is the theorem
    that consumes the former `Context.nontrivial` axiom, now an explicit hypothesis. -/
theorem exists_undetermined_claim {Entry Context : Type}
    (hnt : ∃ ξ ξ' : Context, ξ ≠ ξ') : ∃ φ : Claim Entry Context, ¬ Determined φ := by
  obtain ⟨ξ₁, ξ₂, hne⟩ := hnt
  refine ⟨fun _ ξ => ξ = ξ₁, fun hdet => hne ?_⟩
  exact ((hdet [] ξ₁ ξ₂).mp rfl).symm

/-- The collapse direction, making the former `Context.nontrivial` axiom's role
    legible: a subsingleton `Context` would trivialize `Determined` for every claim. -/
theorem subsingleton_context_trivializes {Entry Context : Type}
    (hsub : ∀ ξ ξ' : Context, ξ = ξ') : ∀ φ : Claim Entry Context, Determined φ :=
  fun _ _ ξ ξ' => by rw [hsub ξ ξ']

end EonEalm
