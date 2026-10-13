import Core.Foundation.Representation
import Mathlib.Topology.Order.UpperLowerSetTopology

/-!
# Effective.Adequacy — the operational notion agrees with the topological one

**Rank: structures (3), the computable stratum.** A corollary of one line of
the representation theorem, `Core.Foundation.Representation`'s
`non_crossing_hidden_oracle_G`, read through Mathlib's upper-set topology; it
contributes no theorem of its own, only the agreement with topology.

`non_crossing_hidden_oracle_G` reads enduring verification, at the oracle
with the context hidden, as determination and monotonicity over the
growth. Where growth is read off a preorder (`preGrowth`), monotonicity is
exactly upward closure, and an up-closed set is open in the preorder's own
upper-set (Alexandrov) topology — a notion Mathlib defines independently of
this development, after Smyth, Abramsky and Vickers's topology of
observations. `verifiable_iff_isOpen` is that agreement: a determined claim
is enduring exactly when each of its context slices is open.

Stated at a preorder, not an arbitrary growth: monotonicity along any
growth is monotonicity along its reflexive-transitive closure (`G.star`),
and that closure is already a preorder, so every growth reaches this
theorem through it. Mathlib's `Topology.IsUpperSet` itself asks a
`Preorder`; dropping transitivity would need a hand-built Alexandrov
topology for a cost this development has no use for.
-/

namespace Effective

open Factoring

variable {R X Comm : Type} [Preorder R]

/-- Growth read off a preorder. -/
def preGrowth (R : Type) [Preorder R] : Growth R := ⟨(· ≤ ·), le_refl⟩

/-- **Adequacy.** For any topology on records that is the upper-set topology
    of the preorder, and any commitment function cohesive along that growth
    (a commitment is one, `Commitment.cohesive`): a determined claim is
    enduring at the oracle exactly when, at each context, the set of records
    where it holds is open. -/
theorem verifiable_iff_isOpen [TopologicalSpace R] [Topology.IsUpperSet R]
    (κ : R → Comm) (hcoh : Cohesive (preGrowth R) κ) (φ : R → X → Prop)
    (hd : Determined φ) :
    Verifiable oracle ⟨⟩ κ (preGrowth R).grow φ ↔
      ∀ ξ, IsOpen {w | φ w ξ} := by
  rw [non_crossing_hidden_oracle_G κ hcoh φ]
  simp only [Topology.IsUpperSet.isOpen_iff_isUpperSet]
  refine ⟨fun ⟨_, hm⟩ ξ a b hab ha => hm a b ξ ha hab,
    fun h => ⟨hd, fun a b ξ ha hab => h ξ hab ha⟩⟩

end Effective
