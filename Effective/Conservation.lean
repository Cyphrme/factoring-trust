import Transport.Transport
import Effective.Connectives

/-!
# Effective.Conservation — the certifiability clause of Conservation

Conservation says a neutral extension neither cures nor creates the trust a
claim owes. `Transport.Transport` states the extension as the coproduct
alphabet `EntryR ⊕ New` and the neutral move as the erasure pullback
`erasurePullback EntryR New φ = φ ∘ π`, where `π` strips the new entries, and
proves that the pullback preserves and reflects determination and
monotonicity (`erasurePullback_determined_iff`, `erasurePullback_monotone_iff`).
This module adds the third condition at the computable stratum:
the pullback preserves and reflects certifiability
(`erasurePullback_certifiable_iff`).

Both directions reindex a checker along a computable map of records.
Preservation reads the original checker at `π w'`; reflection reads the
pullback's checker at `ι̂ w`, the record embedded in the larger alphabet, and
`π ∘ ι̂ = id` (`pi_iotaHat`) brings it back to `w`.

This is not the carrying lift of `Effective.Lifting`: that lift reads a claim
through carried commitments and confers monotonicity, while the erasure
pullback leaves every condition where it was.
-/

namespace Effective.Conservation

open EonEalm Trichotomy.Transport TrichotomyComp

/-- Certifiability at the computable stratum pulls back along a computable map of
    records: `φ`'s checker, read at `f w`, decides `φ ∘ f`. The reindexing is
    `Effective.Connectives.computableMembership_comp`, applied to the record
    predicate `φ`'s checker accepts. -/
theorem certifiable_comp {E E' Context : Type} [Primcodable E] [Primcodable E']
    {φ : Claim E Context} {f : Record E' → Record E} (hf : Computable f)
    (h : Factoring.Certifiable computable (inferInstance : Primcodable (Record E)) φ) :
    Factoring.Certifiable computable (inferInstance : Primcodable (Record E'))
      (fun w ξ => φ (f w) ξ) := by
  obtain ⟨W, eW, Chk, hChk, hφ⟩ := h
  obtain ⟨W', eW', Chk', hChk', hiff⟩ :=
    Effective.Connectives.computableMembership_comp (ψ := fun w => ∃ t, Chk w t) hf
      ⟨W, eW, Chk, hChk, fun _ => Iff.rfl⟩
  exact ⟨W', eW', Chk', hChk', fun w ξ => (hφ (f w) ξ).trans (hiff w)⟩

variable (EntryR New : Type) [Primcodable EntryR] [Primcodable New] {Context : Type}

/-- The erasure `π` is computable: it keeps the left-tagged entries of a list. -/
theorem pi_computable : Computable (pi EntryR New) :=
  (Primrec.listFilterMap (g := fun _ e => Sum.casesOn e some fun _ => none) Primrec.id
    (Primrec.sumCasesOn Primrec.snd (Primrec.option_some.comp Primrec.snd).to₂
      (Primrec.const (none : Option EntryR)).to₂).to₂).to_comp.of_eq
    fun w => congrArg w.filterMap (funext fun e => by cases e <;> rfl)

/-- The record embedding `ι̂` is computable: it tags every entry on the left. -/
theorem iotaHat_computable : Computable (iotaHat EntryR New) :=
  (Primrec.list_map Primrec.id (Primrec.sumInl.comp Primrec.snd).to₂).to_comp.of_eq
    fun _ => rfl

/-- **Conservation, certifiability clause.** At the computable stratum, over
    `Primcodable` alphabets, the erasure pullback of `φ` is certifiable iff `φ`
    is: a checker reading only the enlarged record decides `φ ∘ π` exactly when
    a checker reading only the original record decides `φ`. So a neutral
    extension neither cures nor creates a certifiability failure. -/
theorem erasurePullback_certifiable_iff {φ : Claim EntryR Context} :
    Factoring.Certifiable computable (inferInstance : Primcodable (Record (EntryR' EntryR New)))
        (erasurePullback EntryR New φ) ↔
      Factoring.Certifiable computable (inferInstance : Primcodable (Record EntryR)) φ := by
  refine ⟨fun h => ?_, certifiable_comp (pi_computable EntryR New)⟩
  obtain ⟨W, eW, Chk, hChk, hφ⟩ := certifiable_comp (iotaHat_computable EntryR New) h
  exact ⟨W, eW, Chk, hChk, fun w ξ => by
    simpa only [erasurePullback, pi_iotaHat] using hφ w ξ⟩

end Effective.Conservation
