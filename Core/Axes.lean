import Core.Model

/-!
# Axes — determination and monotonicity

The two orthogonal axes the biconditional is built from. `Monotone` lifts `φ(w,ξ)` to
`φ(w',ξ)` along `w ⊑ w'`, holding the **same** `ξ` on both sides — an `∀ ξ'` version
would collapse the two axes together at `w' = w`.

`Context.inhabited` and `Context.nontrivial` are no longer axioms. The former's
role — a witness context to project a determined claim onto — becomes the
instance argument `[Nonempty Context]` on `determinedProj` and its lemmas,
supplied concretely via `arbitraryOf`. `arbitraryOf` is a plain
`noncomputable def` taking `[Nonempty α]` explicitly rather than an
`Inhabited α` instance: unlike the paper's fixed axiomatized `Context`, this
`Context` is a parameter, so a global `Inhabited Context` instance would fire
for *any* `Nonempty` type in any importing file, silently making that type's
own `default` noncomputable. Spelling the witness out at each call site keeps
it out of instance search entirely. The latter's role — a separating pair of
contexts to exhibit `¬Determined` — becomes the explicit hypothesis
`hnt : ∃ ξ ξ' : Context, ξ ≠ ξ'` on `exists_undetermined_claim`, the only
theorem that consumed it.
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

/-- A noncomputable witness of a `Nonempty` type — the same `Classical.choice`
    construction `Context.inhabited` licensed via the paper's global `default`,
    spelled out as a plain function of `[Nonempty α]` so it never enters
    instance search (see the module doc). -/
noncomputable def arbitraryOf (α : Type) [Nonempty α] : α := Classical.choice ‹Nonempty α›

/-- The unique record-only projection `φ̂` of a determined claim (`[Nonempty Context]`
    licenses picking any witness context). -/
noncomputable def determinedProj (φ : Claim Entry Context) (_hd : Determined φ) :
    Record Entry → Prop :=
  fun w => φ w (arbitraryOf Context)

theorem determinedProj_iff {φ : Claim Entry Context} (hd : Determined φ)
    (w : Record Entry) (ξ : Context) : determinedProj φ hd w ↔ φ w ξ :=
  hd w (arbitraryOf Context) ξ

/-- For a determined `φ`, monotonicity lifts along `⊑` on the record-only projection
    `φ̂`. -/
theorem determinedProj_monotone {φ : Claim Entry Context} (hd : Determined φ)
    (hm : Monotone φ) (w w' : Record Entry) (h : determinedProj φ hd w) (hext : w ⊑ w') :
    determinedProj φ hd w' :=
  (determinedProj_iff hd w' (arbitraryOf Context)).mpr
    (hm w w' (arbitraryOf Context) ((determinedProj_iff hd w (arbitraryOf Context)).mp h) hext)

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
