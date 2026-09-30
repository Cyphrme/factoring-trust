import Core.Growth

/-!
# Model — the list model under prefix growth

Records grow by appending: the extension order `⊑` is the list-prefix relation,
defined and proved reflexive, transitive and antisymmetric directly rather than
borrowed from a `Preorder`/`List.IsPrefix` typeclass, and `prefixGrowth` is the
model's `Growth` at it. Every list-model statement names the model's own
definitions applied to `prefixGrowth Entry`.

The rest of the module is about a determined claim's record-only projection
`φ̂` (`determinedProj`): determination is membership in the image of the
context-forgetting pullback (`determined_iff_factors`), and monotonicity of a
determined claim is exactly up-closure of its projection along `⊑`
(`monotone_iff_projUpClosed`). `exists_undetermined_claim` shows determination
restricts; `subsingleton_context_trivializes` shows why that needs two contexts.
-/

namespace Factoring

/-- Extension order `⊑` = prefix order (what a Merkle log realizes). -/
def Ext {Entry : Type} (w w' : Record Entry) : Prop := ∃ u : List Entry, w' = w ++ u

@[inherit_doc] scoped infix:50 " ⊑ " => Ext

/-- Every record extends itself. Proved by induction, so that nothing built on
    `prefixGrowth` (the list model's `Monotone` among them) acquires an axiom
    from it. -/
theorem ext_refl {Entry : Type} (w : Record Entry) : w ⊑ w :=
  ⟨[], by induction w with
    | nil => rfl
    | cons a w ih => exact congrArg (a :: ·) ih⟩

theorem ext_trans {Entry : Type} {w w' w'' : Record Entry} (h1 : w ⊑ w') (h2 : w' ⊑ w'') :
    w ⊑ w'' := by
  obtain ⟨u, hu⟩ := h1
  obtain ⟨u', hu'⟩ := h2
  exact ⟨u ++ u', by rw [hu', hu, List.append_assoc]⟩

/-- Prefix is antisymmetric. Proved by induction for the same reason as `ext_refl`:
    `prefix_commitment_binds` rests on it, so an axiom here would reach every theorem
    that uses binding. -/
theorem ext_antisymm {Entry : Type} {w w' : Record Entry} (h1 : w ⊑ w') (h2 : w' ⊑ w) :
    w = w' := by
  obtain ⟨u, rfl⟩ := h1
  obtain ⟨u', h⟩ := h2
  induction w with
  | nil =>
    cases u with
    | nil => rfl
    | cons _ _ => cases h
  | cons a w ih => exact congrArg (a :: ·) (ih (List.cons.inj h).2)

/-- The list model's growth: records grow by appending, `⊑`. -/
def prefixGrowth (Entry : Type) : Growth (Record Entry) := ⟨Ext, ext_refl⟩

/-! ## Presence at prefix growth -/

section Presence

variable {Entry Context : Type}

/-- Appending can only add entries, so a membership witness for `w`
    survives to any `w'` extending it: presence is monotone over prefix
    growth. -/
theorem present_monotone (e : Entry) :
    Monotone (prefixGrowth Entry) (present Context e) := by
  rintro w _ _ hmem ⟨u, rfl⟩
  exact List.mem_append_left u hmem

end Presence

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
    (hm : Monotone (prefixGrowth Entry) φ) (w w' : Record Entry) (h : determinedProj φ hd w) (hext : w ⊑ w') :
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

section Factorization

variable {Entry Context : Type} [Nonempty Context]

/-- A determined claim equals its own record-only projection, restated as
    ambient-context-blind. The `Eq` (not just `Iff`) form `determined_iff_factors`
    packages existentially. -/
theorem determined_eq_proj {φ : Claim Entry Context} (hd : Determined φ) :
    φ = fun w _ => determinedProj φ hd w :=
  funext fun w => funext fun ξ => propext (determinedProj_iff hd w ξ).symm

/-- Determination, restated: `φ` is record-determined iff it factors through some
    record-only predicate `ψ`, i.e. is in the image of the pullback along
    `Record × Context → Record`. -/
theorem determined_iff_factors (φ : Claim Entry Context) :
    Determined φ ↔ ∃ ψ : Record Entry → Prop, φ = fun w _ => ψ w := by
  constructor
  · intro hd
    exact ⟨determinedProj φ hd, determined_eq_proj hd⟩
  · rintro ⟨ψ, rfl⟩
    exact fun _ _ _ => Iff.rfl

/-- Up-closure along `⊑`: the record-only analogue of `Monotone`. -/
def UpClosed (ψ : Record Entry → Prop) : Prop := ∀ w w', w ⊑ w' → ψ w → ψ w'

/-- For a determined `φ`, monotonicity is exactly up-closure of its projection.
    The forward direction is `determinedProj_monotone`; the reverse transports
    up-closure back across the projection at a fixed witness context. -/
theorem monotone_iff_projUpClosed {φ : Claim Entry Context} (hd : Determined φ) :
    Monotone (prefixGrowth Entry) φ ↔ UpClosed (determinedProj φ hd) := by
  constructor
  · intro hm w w' hext h
    exact determinedProj_monotone hd hm w w' h hext
  · intro hup w w' ξ hφ hext
    have h1 : determinedProj φ hd w := (determinedProj_iff hd w ξ).mpr hφ
    exact (determinedProj_iff hd w' ξ).mp (hup w w' hext h1)

end Factorization

end Factoring
