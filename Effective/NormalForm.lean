import Effective.Computable

/-!
# Effective.NormalForm — ◆ of a certifiable claim at the log and the evidence record

**Rank: structures (3), the computable stratum.** It reads the maps' exits
(`Core.Maps.Exits`: ◆ and `Factoring.cert_mono_eq_once`) and contributes
their reading at the computable stratum over its two growths. The only fact
each needs beyond that theorem is that the closure of growth has a
certifiable graph: for the prefix order at the log
(`prefix_graph_certifiable`) and for inclusion at the evidence record
(`incl_graph_certifiable`), a realization of the premise.

At a closed stratum where the closure of growth has a certifiable graph, a
claim is certifiable from the record and monotone exactly when it is ◆ of a
claim certifiable from the record (`Factoring.cert_mono_eq_once`). This
module reads that at the computable stratum over its two growths.

* **At the log** (`log_cert_mono_eq_once`): a claim is certifiable from the
  record and monotone exactly when it is ◆ of a set of anchors `A`
  certifiable from the record: some prefix of the record is an anchor.
* **At the evidence record** (`incl_cert_mono_eq_once`): a claim is
  certifiable from the record and monotone under inclusion exactly when it
  is ◆ of a family of finite fact sets certifiable from the record: every
  fact of some member is present.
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

/-! ## At the evidence record -/

section Incl

variable {E : Type}

/-- Inclusion, witnessed: a list of positions in `w` that reads off `u`. -/
theorem incl_iff_positions {u w : Record E} :
    (∀ e ∈ u, e ∈ w) ↔ ∃ idx : List ℕ, idx.map (fun i => w[i]?) = u.map some := by
  constructor
  · intro h
    induction u with
    | nil => exact ⟨[], rfl⟩
    | cons a u ih =>
        obtain ⟨idx, hidx⟩ := ih (fun e he => h e (List.mem_cons_of_mem _ he))
        obtain ⟨i, hi, hget⟩ := List.getElem_of_mem (h a List.mem_cons_self)
        exact ⟨i :: idx, by simp [hidx, List.getElem?_eq_getElem hi, hget]⟩
  · rintro ⟨idx, hidx⟩ e he
    have : some e ∈ idx.map (fun i => w[i]?) := hidx ▸ List.mem_map_of_mem he
    obtain ⟨i, -, hi⟩ := List.mem_map.1 this
    exact List.mem_of_getElem? hi

/-- Inclusion is certifiable: the certificate is the list of positions. -/
theorem incl_graph_certifiable [Primcodable E] :
    Certifiable computable (inferInstance : Primcodable (Record E × Record E))
      (fun p (_ : Unit) => (inclGrowth E).star p.1 p.2) :=
  ⟨List ℕ, inferInstance, fun p idx => idx.map (fun i => p.2[i]?) = p.1.map some,
    (Primrec.eq.comp
      (Primrec.list_map Primrec.snd
        (Primrec.list_getElem?.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
          Primrec.snd).to₂)
      (Primrec.list_map (Primrec.fst.comp Primrec.fst)
        (Primrec.option_some.comp Primrec.snd).to₂)).computablePred,
    fun _ _ => inclGrowth_star_iff.trans incl_iff_positions⟩

end Incl

/-- **◆ of a certifiable claim, at the log, computable stratum.** A claim is
    certifiable from the record and monotone along prefix growth exactly
    when it is ◆ of a claim certifiable from the record: `cert_mono_eq_once`
    (`Core.Maps.Exits`) with the prefix order's certifiable graph
    (`prefix_graph_certifiable`). -/
theorem log_cert_mono_eq_once {Entry X : Type} [Primcodable Entry] (φ : Record Entry → X → Prop) :
    (Certifiable computable (inferInstance : Primcodable (Record Entry)) φ ∧
        Monotone (prefixGrowth Entry) φ) ↔
      ∃ A : Record Entry → X → Prop,
        Certifiable computable (inferInstance : Primcodable (Record Entry)) A ∧
        φ = once (prefixGrowth Entry) A :=
  cert_mono_eq_once computable_closed prefix_graph_certifiable φ

/-- **◆ of a certifiable claim, at the evidence record, computable
    stratum.** The same reading under inclusion, the growth of the evidence
    record: `cert_mono_eq_once` with the certifiable graph of inclusion
    (`incl_graph_certifiable`). -/
theorem incl_cert_mono_eq_once {E X : Type} [Primcodable E] (φ : Record E → X → Prop) :
    (Certifiable computable (inferInstance : Primcodable (Record E)) φ ∧
        Monotone (inclGrowth E) φ) ↔
      ∃ A : Record E → X → Prop,
        Certifiable computable (inferInstance : Primcodable (Record E)) A ∧
        φ = once (inclGrowth E) A :=
  cert_mono_eq_once computable_closed incl_graph_certifiable φ

end Effective.NormalForm
