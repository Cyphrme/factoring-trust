import Core.Factoring

/-!
# Model — records, worlds, claims

No Mathlib dependency: the extension order `⊑` is the list-prefix relation, defined
and proved reflexive/transitive/antisymmetric directly rather than borrowed from a
`Preorder`/`List.IsPrefix` typeclass.

`Entry` (the entry alphabet Σ) and `Context` (the ambient-context type Ξ) are
parameters, not axioms: every declaration that needs them takes them as a
type argument — implicit on most, explicit where inference cannot recover
them from the rest of the signature (`Record`/`World`/`Claim` below) — so the
development adds no axiom of its own beyond Lean's own (`propext`,
`Classical.choice`, `Quot.sound`). Where a declaration needs a witness context, it takes
`[Nonempty Context]`, which `Classical.ofNonempty` consumes to produce the
witness (`Core/Axes.lean`'s `determinedProj`) — this reaches every
declaration in the corpus that needs one. A declaration that needs two
distinct contexts takes an explicit hypothesis `∃ ξ ξ' : Context, ξ ≠ ξ'`,
taken by every theorem across the corpus that needs a genuinely separating
context pair, rather than an axiom.
`Context := Bool` and `Entry := ℕ` are among the kernel-checked concrete
instances that discharge those hypotheses (see the non-vacuity checks and the
axiom evaluator).
-/

namespace EonEalm

/-- Record space `R = Σ*` over an entry alphabet `Entry`: records are finite lists
    of entries; `(R, ⊑)` is a poset with least element `[]`. (`|·|`, the
    poly-time-computable length measure, is not modeled here; it is the effective
    stratum's proof-size bound, and this package does not encode complexity bounds
    at all.) -/
abbrev Record (Entry : Type) := List Entry

/-- Extension order `⊑` = prefix order (what a Merkle log realizes). -/
def Ext {Entry : Type} (w w' : Record Entry) : Prop := ∃ u : List Entry, w' = w ++ u

@[inherit_doc] scoped infix:50 " ⊑ " => Ext

/-- Reflexivity, proved by induction rather than by `simp`, so that nothing
    built on `prefixGrowth` (the list model's `Monotone` among them) acquires
    an axiom from it. -/
theorem ext_refl {Entry : Type} (w : Record Entry) : w ⊑ w :=
  ⟨[], by induction w with
    | nil => rfl
    | cons a w ih => exact congrArg (a :: ·) ih⟩

theorem ext_trans {Entry : Type} {w w' w'' : Record Entry} (h1 : w ⊑ w') (h2 : w' ⊑ w'') :
    w ⊑ w'' := by
  obtain ⟨u, hu⟩ := h1
  obtain ⟨u', hu'⟩ := h2
  exact ⟨u ++ u', by rw [hu', hu, List.append_assoc]⟩

theorem ext_antisymm {Entry : Type} {w w' : Record Entry} (h1 : w ⊑ w') (h2 : w' ⊑ w) :
    w = w' := by
  obtain ⟨u, hu⟩ := h1
  obtain ⟨u', hu'⟩ := h2
  have hlen : w.length = w'.length := by
    have := congrArg List.length hu'
    simp only [hu, List.length_append] at this ⊢
    omega
  have : u = [] := by
    have hlu : w.length + u.length = w'.length := by rw [hu]; simp
    have : u.length = 0 := by omega
    exact List.length_eq_zero_iff.mp this
  rw [hu, this, List.append_nil]

/-- The list model's growth: records grow by appending, `⊑`. -/
def prefixGrowth (Entry : Type) : Factoring.Growth (Record Entry) := ⟨Ext, ext_refl⟩

/-- Worlds = R × Ξ, over an entry alphabet `Entry` and an ambient-context type
    `Context`. -/
abbrev World (Entry Context : Type) := Record Entry × Context

/-- A claim is a predicate over worlds. -/
abbrev Claim (Entry Context : Type) := Record Entry → Context → Prop

end EonEalm
