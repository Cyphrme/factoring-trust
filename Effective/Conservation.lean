import Effective.Computable

/-!
# Effective.Conservation — the certifiability clause of Conservation

**Rank: structures (3), the computable stratum.** It reads the maps'
Conservation (`Core.Maps.Reindex`) and its running example
(`Core.Maps.AtTheLog`), and contributes a realization: Conservation's
certifiability clause, which holds at a closed stratum given the maps'
computability, is met by the computable stratum's own erasure and embedding.

Conservation says a neutral extension neither cures nor creates the trust a
claim owes. `Core.Maps.AtTheLog` states the extension as the coproduct
alphabet `EntryR ⊕ New` and the neutral move as the erasure pullback
`erasurePullback EntryR New φ = φ ∘ π`, where `π` strips the new entries, and
proves that the pullback preserves and reflects determination and
monotonicity (`erasurePullback_determined_iff`, `erasurePullback_monotone_iff`).
This module adds the third condition at the computable stratum:
the pullback preserves and reflects certifiability
(`erasurePullback_certifiable_iff`). It is Conservation's certifiability
clause (`conservation_certifiable_iff`) at the retraction `π ∘ ι̂ = id`, both
maps computable.

This is not the carrying lift of `Effective.Lifting`: that lift reads a claim
through carried commitments and confers monotonicity, while the erasure
pullback leaves every condition where it was.
-/

namespace Effective.Conservation

open Factoring Effective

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
      Factoring.Certifiable computable (inferInstance : Primcodable (Record EntryR)) φ :=
  conservation_certifiable_iff computable_closed (pi EntryR New) (iotaHat EntryR New)
    (pi_iotaHat EntryR New) (pi_computable EntryR New) (iotaHat_computable EntryR New)

end Effective.Conservation
