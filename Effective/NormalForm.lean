import Effective.Computable

/-!
# Effective.NormalForm — ◆ of a certifiable claim at the log

At a closed stratum where the closure of growth has a certifiable graph, a
claim is certifiable and monotone exactly when it is ◆ of a certifiable
claim (`Factoring.cert_mono_eq_once`). This module reads that at the
computable stratum over the log (`log_cert_mono_eq_once`): a claim is
certifiable and monotone exactly when it is ◆ of a certifiable set of
anchors `A`: some prefix of the record is an anchor.
-/

namespace Effective.NormalForm

open Factoring

/-! ## At the log -/

section Log

variable {Entry : Type}

/-- The closure of prefix growth is the prefix order. -/
theorem prefix_star_iff {u w : Record Entry} : (prefixGrowth Entry).star u w ↔ u ⊑ w :=
  ⟨fun h => by
    induction h with
    | refl => exact ext_refl _
    | tail _ hg ih => exact ext_trans ih hg,
   fun h => .tail (.refl u) h⟩

/-- The prefix order is certifiable: the certificate is the appended
    suffix. -/
theorem prefix_graph_certifiable [Primcodable Entry] :
    Certifiable computable (inferInstance : Primcodable (Record Entry × Record Entry))
      (fun p (_ : Unit) => (prefixGrowth Entry).star p.1 p.2) :=
  ⟨Record Entry, inferInstance, fun p s => p.2 = p.1 ++ s,
    (Primrec.eq.comp (Primrec.snd.comp Primrec.fst)
      (Primrec.list_append.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)).computablePred,
    fun p _ => by show (prefixGrowth Entry).star p.1 p.2 ↔ _; rw [prefix_star_iff]; rfl⟩

end Log

/-- **◆ of a certifiable claim, at the log, computable stratum.** -/
theorem log_cert_mono_eq_once {Entry X : Type} [Primcodable Entry] (φ : Record Entry → X → Prop) :
    (Certifiable computable (inferInstance : Primcodable (Record Entry)) φ ∧
        Monotone (prefixGrowth Entry) φ) ↔
      ∃ A : Record Entry → X → Prop,
        Certifiable computable (inferInstance : Primcodable (Record Entry)) A ∧
        φ = once (prefixGrowth Entry) A :=
  cert_mono_eq_once computable_closed prefix_graph_certifiable φ

end Effective.NormalForm
