/-!
# Model — records, worlds, claims

No Mathlib dependency: the extension order `⊑` is the list-prefix relation, defined
and proved reflexive/transitive/antisymmetric directly rather than borrowed from a
`Preorder`/`List.IsPrefix` typeclass.

`Entry` (the entry alphabet Σ) and `Context` (the ambient-context type Ξ) are
parameters, not axioms: every declaration that needs them takes them as a
type argument — implicit on most, explicit where the declaration's own
statement names them (`Record`/`World`/`Claim` below) — so the development
adds no axiom of its own beyond Lean's own (`propext`, `Classical.choice`,
`Quot.sound`). Where a declaration needs a witness context, it takes
`[Nonempty Context]`, discharged via `Classical.ofNonempty`
(`Core/Axes.lean`'s `determinedProj`) — this reaches every declaration that
needs a witness context, not only the theorem that first consumed
`Context.inhabited`. `Context.nontrivial`'s former role becomes an explicit
hypothesis `∃ ξ ξ' : Context, ξ ≠ ξ'`, taken by every theorem across the
corpus that needs a genuinely separating context pair, rather than an axiom.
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

theorem ext_refl {Entry : Type} (w : Record Entry) : w ⊑ w := ⟨[], by simp⟩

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

/-- Worlds = R × Ξ, over an entry alphabet `Entry` and an ambient-context type
    `Context`. -/
abbrev World (Entry Context : Type) := Record Entry × Context

/-- A claim is a predicate over worlds. -/
abbrev Claim (Entry Context : Type) := Record Entry → Context → Prop

end EonEalm
