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

variable (EntryR New : Type) [Primcodable EntryR] [Primcodable New] {Context : Type}

/-- **Conservation, certifiability clause.** At the computable stratum, over
    `Primcodable` alphabets, the erasure pullback of `φ` is certifiable iff `φ`
    is: a checker reading only the enlarged record decides `φ ∘ π` exactly when
    a checker reading only the original record decides `φ`. So a neutral
    extension neither cures nor creates a certifiability failure. -/
theorem erasurePullback_certifiable_iff {φ : Claim EntryR Context} :
    Factoring.Certifiable computable (inferInstance : Primcodable (Record (EntryR' EntryR New)))
        (erasurePullback EntryR New φ) ↔
      Factoring.Certifiable computable (inferInstance : Primcodable (Record EntryR)) φ := by
  sorry

end Effective.Conservation
