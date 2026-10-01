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

/-- The closure of inclusion growth is inclusion. -/
theorem incl_star_iff {u w : Record E} : (inclGrowth E).star u w ↔ ∀ e ∈ u, e ∈ w :=
  ⟨fun h => by
    induction h with
    | refl => exact fun _ h => h
    | tail _ hg ih => exact fun e he => hg e (ih e he),
   fun h => .tail (.refl u) h⟩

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
    fun p _ => by show (inclGrowth E).star p.1 p.2 ↔ _; rw [incl_star_iff, incl_iff_positions]⟩

end Incl

/-- **The normal form at the log, computable stratum.** -/
theorem log_normal_form {Entry X : Type} [Primcodable Entry] (φ : Record Entry → X → Prop) :
    (Certifiable computable (inferInstance : Primcodable (Record Entry)) φ ∧
        Monotone (prefixGrowth Entry) φ) ↔
      ∃ A : Record Entry → X → Prop,
        Certifiable computable (inferInstance : Primcodable (Record Entry)) A ∧
        ∀ w ξ, φ w ξ ↔ ∃ u, u ⊑ w ∧ A u ξ := by
  rw [normal_form computable_closed prefix_graph_certifiable φ]
  simp only [image, prefix_star_iff]

/-- **The normal form at the evidence record, computable stratum.** -/
theorem incl_normal_form {E X : Type} [Primcodable E] (φ : Record E → X → Prop) :
    (Certifiable computable (inferInstance : Primcodable (Record E)) φ ∧
        Monotone (inclGrowth E) φ) ↔
      ∃ A : Record E → X → Prop,
        Certifiable computable (inferInstance : Primcodable (Record E)) A ∧
        ∀ w ξ, φ w ξ ↔ ∃ u, (∀ e ∈ u, e ∈ w) ∧ A u ξ := by
  rw [normal_form computable_closed incl_graph_certifiable φ]
  simp only [image, incl_star_iff]

end Effective.NormalForm
