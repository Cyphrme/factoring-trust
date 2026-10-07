import Core.Owed.Repairs
import Core.Verification.AtTheLog

/-!
# Part 4, at the log

Prefix growth's strict closure (`StrictStar (prefixGrowth Entry)`) is well
founded: strict growth strictly lengthens the record (`prefix_strict_wf`),
so no infinite strictly-descending chain of prefixes exists. The interval
of generating sets (`Core.Owed.Repairs.anchors_interval`) therefore applies
to every monotone claim of the log: its generating sets are exactly
`[min φ, φ]` (`log_anchors_interval`).
-/

namespace Factoring

variable {Entry : Type}

/-- Prefix growth's closure is the prefix order: `Growth.star` over `Ext`
    adds nothing to one step of appending, since appending composes. -/
theorem prefix_star_ext {w w' : Record Entry} (h : (prefixGrowth Entry).star w w') : w ⊑ w' := by
  induction h with
  | refl => exact ext_refl _
  | tail _ hg ih => exact ext_trans ih hg

/-- **Prefix growth's strict closure is well founded.** Strict growth
    strictly lengthens the record, and `Nat.lt` is well founded. -/
theorem prefix_strict_wf (Entry : Type) : WellFounded (StrictStar (prefixGrowth Entry)) := by
  refine Subrelation.wf (r := InvImage (· < ·) List.length) ?_ (InvImage.wf _ Nat.lt_wfRel.wf)
  intro w' w ⟨hs, hne⟩
  obtain ⟨u, rfl⟩ := prefix_star_ext hs
  show w'.length < (w' ++ u).length
  cases u with
  | nil => exact absurd (List.append_nil w').symm hne
  | cons _ _ => simp

/-- **At the log, the generating sets of a monotone claim are exactly
    `[min φ, φ]`.** -/
theorem log_anchors_interval {Context : Type} {φ : Claim Entry Context}
    (hm : Monotone (prefixGrowth Entry) φ) (A : Claim Entry Context) :
    (∀ w ξ, once (prefixGrowth Entry) A w ξ ↔ φ w ξ) ↔
      ((∀ w ξ, minimal (prefixGrowth Entry) φ w ξ → A w ξ) ∧ (∀ w ξ, A w ξ → φ w ξ)) :=
  anchors_interval (prefix_strict_wf Entry) hm A

end Factoring
