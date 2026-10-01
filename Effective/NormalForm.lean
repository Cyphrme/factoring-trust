import Effective.Computable

/-!
# Effective.NormalForm — the geometric normal form at the log and the evidence record

At a closed stratum where the closure of growth has a certifiable graph, a
claim is certifiable and monotone exactly when it is the image, along the
closure, of a certifiable set of anchors (`Factoring.normal_form`). This
module reads that at the computable stratum over its two growths.

* **At the log** (`log_normal_form`): a claim is certifiable and monotone
  exactly when a certifiable set of anchors `A` gives "some prefix of the
  record is an anchor".
* **At the evidence record** (`incl_normal_form`): a claim is certifiable and
  monotone under inclusion exactly when a certifiable family of finite fact
  sets gives "every fact of some member is present".
-/

namespace Effective.NormalForm

open Factoring

/-- **The normal form at the log, computable stratum.** -/
theorem log_normal_form {Entry X : Type} [Primcodable Entry] (φ : Record Entry → X → Prop) :
    (Certifiable computable (inferInstance : Primcodable (Record Entry)) φ ∧
        Monotone (prefixGrowth Entry) φ) ↔
      ∃ A : Record Entry → X → Prop,
        Certifiable computable (inferInstance : Primcodable (Record Entry)) A ∧
        ∀ w ξ, φ w ξ ↔ ∃ u, u ⊑ w ∧ A u ξ := by
  sorry

/-- **The normal form at the evidence record, computable stratum.** -/
theorem incl_normal_form {E X : Type} [Primcodable E] (φ : Record E → X → Prop) :
    (Certifiable computable (inferInstance : Primcodable (Record E)) φ ∧
        Monotone (inclGrowth E) φ) ↔
      ∃ A : Record E → X → Prop,
        Certifiable computable (inferInstance : Primcodable (Record E)) A ∧
        ∀ w ξ, φ w ξ ↔ ∃ u, (∀ e ∈ u, e ∈ w) ∧ A u ξ := by
  sorry

end Effective.NormalForm
