import Effective.Computable

/-!
# Effective.Connectives — the connectives at the computable stratum

**Rank: structures (3), the computable stratum.** It reads the maps'
formers (`Core.Maps.Formers`) and contributes the realization of the one
premise they ask beyond a closed stratum. Certifiability closes under `∧`
at every closed stratum (`Factoring.certifiable_and`), and under `∨`
wherever checkers combine (`Factoring.CertifiableOr`); the computable
stratum is such a place: a checker for `φ ∨ ψ` takes a certificate of
either part, over the sum of their certificate types (`certifiable_or`,
`computable_certifiableOr`, `computable_decOr`). So the connective rule over
profiles (`Factoring.Profile.Holds.and`, `Profile.Holds.or`,
`Profile.Holds.not`) is sound there for all three connectives. The premise
is discharged here and cannot be dropped at a general stratum, which
encodes pairs but not sums.

This module also holds the tools the computable stratum's statements share:
certifiability pulls back along computable maps (`certifiable_comp`), and a
computable predicate is certifiable (`certifiable_of_computablePred`).

## Independent parts

The optimality witnesses (`Effective.Profiles`) live over the alphabet
`ℕ ⊕ ℕ` and the context `Bool × Bool`. Two claims over `ℕ` and `Bool` are
put on independent halves: the left reads the left-tagged entries and the
first context bit, the right the right-tagged entries and the second
(`join`). Independent parts compose bit by bit: `φ ∧ ψ` is determined,
certifiable or monotone exactly when both parts are, once each part is
satisfiable, and `φ ∨ ψ` likewise once each is falsifiable (`join_and_bits`,
`join_or_bits`). Without the hypothesis this fails: a constantly false part
decides a conjunction on its own, and a constantly true one a disjunction.
-/

namespace Effective.Connectives

open Factoring Effective

/-! ## Certifiability closes under `∨` -/

/-- **`∨`, computably.** The checker takes a certificate of either part, over
    the sum witness type (`Primcodable.sum`, an automatic instance): its
    `Bool`-valued computable indicator (`ComputablePred.computable_iff`, the same
    route `Effective.entryMemComputable` uses) is built by `Sum.casesOn` on
    the two parts' own indicators, computable by `Computable.sumCasesOn`. -/
theorem certifiable_or {R X : Type} [Primcodable R] {φ ψ : R → X → Prop}
    (h₁ : Factoring.Certifiable computable (inferInstance : Primcodable R) φ)
    (h₂ : Factoring.Certifiable computable (inferInstance : Primcodable R) ψ) :
    Factoring.Certifiable computable (inferInstance : Primcodable R)
      (fun w ξ => φ w ξ ∨ ψ w ξ) := by
  obtain ⟨W₁, hW₁, Chk₁, hChk₁, hiff₁⟩ := h₁
  obtain ⟨W₂, hW₂, Chk₂, hChk₂, hiff₂⟩ := h₂
  letI := hW₁
  letI := hW₂
  obtain ⟨g₁, hg₁, hgeq₁⟩ := ComputablePred.computable_iff.1 hChk₁
  obtain ⟨g₂, hg₂, hgeq₂⟩ := ComputablePred.computable_iff.1 hChk₂
  refine ⟨W₁ ⊕ W₂, inferInstance,
    fun w t => match t with
      | Sum.inl t1 => Chk₁ w t1
      | Sum.inr t2 => Chk₂ w t2, ?_, fun w ξ => ?_⟩
  · have hg1 : Computable₂ (fun (a : R × (W₁ ⊕ W₂)) (t1 : W₁) => g₁ (a.1, t1)) :=
      (hg₁.comp (Computable.pair (Computable.fst.comp Computable.fst) Computable.snd)).to₂
    have hg2 : Computable₂ (fun (a : R × (W₁ ⊕ W₂)) (t2 : W₂) => g₂ (a.1, t2)) :=
      (hg₂.comp (Computable.pair (Computable.fst.comp Computable.fst) Computable.snd)).to₂
    have hg := Computable.sumCasesOn
      (f := (Prod.snd : R × (W₁ ⊕ W₂) → W₁ ⊕ W₂)) Computable.snd hg1 hg2
    refine ComputablePred.computable_iff.2 ⟨_, hg, ?_⟩
    funext p
    rcases p with ⟨w, t | t⟩
    · exact congrFun hgeq₁ (w, t)
    · exact congrFun hgeq₂ (w, t)
  · constructor
    · rintro (h1 | h2)
      · obtain ⟨t1, ht1⟩ := (hiff₁ w ξ).mp h1
        exact ⟨Sum.inl t1, ht1⟩
      · obtain ⟨t2, ht2⟩ := (hiff₂ w ξ).mp h2
        exact ⟨Sum.inr t2, ht2⟩
    · rintro ⟨t, ht⟩
      cases t with
      | inl t1 => exact Or.inl ((hiff₁ w ξ).mpr ⟨t1, ht⟩)
      | inr t2 => exact Or.inr ((hiff₂ w ξ).mpr ⟨t2, ht⟩)

/-- The computable stratum meets `CertifiableOr`: the checker for `φ ∨ ψ`
    takes a certificate of either part, over the sum of their certificate
    types. -/
theorem computable_certifiableOr {R : Type} [Primcodable R] :
    CertifiableOr computable (inferInstance : Primcodable R) :=
  fun _ _ _ h₁ h₂ => certifiable_or h₁ h₂

/-- **`∨`, computably**, at the level of `ComputablePred` itself: the
    indicator of `p a ∨ q a` is built from `p` and `q`'s own indicators by
    De Morgan, `¬(¬p ∧ ¬q)`, each half closed (`ComputablePred.not`,
    `ComputablePred.and`). -/
theorem computable_dec_or {α : Type} [Primcodable α] {p q : α → Prop}
    (hp : ComputablePred p) (hq : ComputablePred q) :
    ComputablePred (fun a => p a ∨ q a) :=
  ComputablePred.of_eq (ComputablePred.not (ComputablePred.and hp.not hq.not))
    (fun a => by
      constructor
      · intro h; by_contra hc; exact h ⟨fun hpa => hc (Or.inl hpa), fun hqa => hc (Or.inr hqa)⟩
      · rintro (h | h) ⟨h1, h2⟩
        · exact h1 h
        · exact h2 h)

/-- **The computable stratum meets `Stratum.DecOr`**, elaborated rather than
    asserted: `computable_dec_or` read at `computable`'s own `Dec`. -/
theorem computable_decOr : Effective.computable.DecOr :=
  fun {_} {ea} {_ _} hp hq => @computable_dec_or _ ea _ _ hp hq

/-! ## Certifiability tools over an arbitrary alphabet -/

section Tools

variable {E : Type} [Primcodable E]

/-- Computable certifiability pulls back along a computable map of records and
    any map of contexts: the checker, read at `f w`, decides `φ (f w) (g ξ)`,
    since it never reads the context. -/
theorem certifiable_comp {R R' X X' : Type} [Primcodable R] [Primcodable R']
    {φ : R → X → Prop} {f : R' → R} (hf : Computable f) (g : X' → X)
    (h : Factoring.Certifiable computable (inferInstance : Primcodable R) φ) :
    Factoring.Certifiable computable (inferInstance : Primcodable R')
      (fun w ξ => φ (f w) (g ξ)) := by
  obtain ⟨W, hW, Chk, hChk, hiff⟩ := h
  letI := hW
  exact ⟨W, hW, fun w t => Chk (f w) t,
    ComputablePred.comp hChk (Computable.pair (hf.comp Computable.fst) Computable.snd),
    fun w ξ => hiff (f w) (g ξ)⟩

/-- A computable predicate of the record is computably certifiable, over the
    trivial certificate. -/
theorem certifiable_of_computablePred {X : Type} {ψ : Record E → Prop} (h : ComputablePred ψ) :
    Factoring.Certifiable computable (inferInstance : Primcodable (Record E))
      (fun w (_ : X) => ψ w) :=
  ⟨Unit, inferInstance, fun w _ => ψ w, ComputablePred.comp h Computable.fst,
    fun _ _ => ⟨fun h => ⟨(), h⟩, fun ⟨_, h⟩ => h⟩⟩

end Tools

/-! ## Independent parts -/

/-- The left-tagged entries of a record, in order. -/
def left (w : Record (ℕ ⊕ ℕ)) : Record ℕ := w.filterMap Sum.getLeft?

/-- The right-tagged entries of a record, in order. -/
def right (w : Record (ℕ ⊕ ℕ)) : Record ℕ := w.filterMap Sum.getRight?

/-- The record whose left entries are `u` and right entries are `v`. -/
def place (u v : Record ℕ) : Record (ℕ ⊕ ℕ) := u.map Sum.inl ++ v.map Sum.inr

@[simp] theorem left_append (w w' : Record (ℕ ⊕ ℕ)) : left (w ++ w') = left w ++ left w' :=
  List.filterMap_append

@[simp] theorem right_append (w w' : Record (ℕ ⊕ ℕ)) : right (w ++ w') = right w ++ right w' :=
  List.filterMap_append

@[simp] theorem left_inl (u : Record ℕ) : left (u.map Sum.inl) = u := by
  simp [left, List.filterMap_map]

@[simp] theorem right_inl (u : Record ℕ) : right (u.map Sum.inl) = [] := by
  simp [right, List.filterMap_map]

@[simp] theorem left_inr (v : Record ℕ) : left (v.map Sum.inr) = [] := by
  simp [left, List.filterMap_map]

@[simp] theorem right_inr (v : Record ℕ) : right (v.map Sum.inr) = v := by
  simp [right, List.filterMap_map]

theorem getLeft_primrec : Primrec (fun x : ℕ ⊕ ℕ => x.getLeft?) :=
  (Primrec.sumCasesOn Primrec.id (Primrec.option_some.comp Primrec.snd).to₂
    (Primrec.const (none : Option ℕ)).to₂).of_eq fun x => by cases x <;> rfl

theorem getRight_primrec : Primrec (fun x : ℕ ⊕ ℕ => x.getRight?) :=
  (Primrec.sumCasesOn Primrec.id (Primrec.const (none : Option ℕ)).to₂
    (Primrec.option_some.comp Primrec.snd).to₂).of_eq fun x => by cases x <;> rfl

theorem left_computable : Computable left :=
  (Primrec.listFilterMap Primrec.id (getLeft_primrec.comp Primrec.snd).to₂).to_comp

theorem right_computable : Computable right :=
  (Primrec.listFilterMap Primrec.id (getRight_primrec.comp Primrec.snd).to₂).to_comp

theorem place_left_computable (v : Record ℕ) : Computable fun u => place u v :=
  (Primrec.list_append.comp (Primrec.list_map Primrec.id (Primrec.sumInl.comp Primrec.snd).to₂)
    (Primrec.const _)).to_comp

theorem place_right_computable (u : Record ℕ) : Computable fun v => place u v :=
  (Primrec.list_append.comp (Primrec.const _)
    (Primrec.list_map Primrec.id (Primrec.sumInr.comp Primrec.snd).to₂)).to_comp

/-- Two claims over `ℕ` and `Bool` combined by `op` on independent halves of
    `ℕ ⊕ ℕ` and `Bool × Bool`: the left one reads the left entries and the
    first context bit, the right one the right entries and the second. -/
def join (op : Prop → Prop → Prop) (P Q : Claim ℕ Bool) : Claim (ℕ ⊕ ℕ) (Bool × Bool) :=
  fun w ξ => op (P (left w) ξ.1) (Q (right w) ξ.2)

theorem left_ext {w w' : Record (ℕ ⊕ ℕ)} (h : w ⊑ w') : left w ⊑ left w' := by
  obtain ⟨x, rfl⟩ := h
  exact ⟨left x, left_append w x⟩

theorem right_ext {w w' : Record (ℕ ⊕ ℕ)} (h : w ⊑ w') : right w ⊑ right w' := by
  obtain ⟨x, rfl⟩ := h
  exact ⟨right x, right_append w x⟩

/-- `φ` is determined, certified and monotone, each exactly when both `P`
    and `Q` are. -/
def SameBits {E C E' C' : Type} [Primcodable E] [Primcodable E']
    (φ : Claim E C) (P Q : Claim E' C') : Prop :=
  (Factoring.Determined φ ↔ Factoring.Determined P ∧ Factoring.Determined Q) ∧
    (Factoring.Certifiable computable (inferInstance : Primcodable (Record E)) φ ↔
      Factoring.Certifiable computable (inferInstance : Primcodable (Record E')) P ∧
      Factoring.Certifiable computable (inferInstance : Primcodable (Record E')) Q) ∧
    (Factoring.Monotone (prefixGrowth E) φ ↔ Factoring.Monotone (prefixGrowth E') P ∧
      Factoring.Monotone (prefixGrowth E') Q)

/-- **Independent satisfiable parts conjoin bit by bit.** -/
theorem join_and_bits {P Q : Claim ℕ Bool} (hP : ∃ u ξ, P u ξ) (hQ : ∃ v ζ, Q v ζ) :
    SameBits (join And P Q) P Q := by
  obtain ⟨u₀, ξ₀, hu₀⟩ := hP
  obtain ⟨v₀, ζ₀, hv₀⟩ := hQ
  have hD : Factoring.Determined (join And P Q) ↔ Factoring.Determined P ∧ Factoring.Determined Q := by
    refine ⟨fun h => ⟨fun u ξ ξ' => ?_, fun v ζ ζ' => ?_⟩,
      fun ⟨hP, hQ⟩ w ξ ξ' => and_congr (hP _ _ _) (hQ _ _ _)⟩
    · have := h (place u v₀) (ξ, ζ₀) (ξ', ζ₀)
      simp only [join, place, left_append, left_inl, left_inr, right_append, right_inl,
        right_inr, List.append_nil, List.nil_append] at this
      exact ⟨fun hp => (this.mp ⟨hp, hv₀⟩).1, fun hp => (this.mpr ⟨hp, hv₀⟩).1⟩
    · have := h (place u₀ v) (ξ₀, ζ) (ξ₀, ζ')
      simp only [join, place, left_append, left_inl, left_inr, right_append, right_inl,
        right_inr, List.append_nil, List.nil_append] at this
      exact ⟨fun hq => (this.mp ⟨hu₀, hq⟩).2, fun hq => (this.mpr ⟨hu₀, hq⟩).2⟩
  refine ⟨hD, ⟨fun hc => ?_, fun ⟨hcP, hcQ⟩ => ?_⟩, ?_⟩
  · refine ⟨certifiable_congr (fun u ξ => ?_)
      (certifiable_comp (place_left_computable v₀) (fun ξ => (ξ, ζ₀)) hc),
      certifiable_congr (fun v ζ => ?_)
      (certifiable_comp (place_right_computable u₀) (fun ζ => (ξ₀, ζ)) hc)⟩
    · simp only [join, place, left_append, left_inl, left_inr, right_append, right_inl,
        right_inr, List.append_nil, List.nil_append]
      exact ⟨fun hp => ⟨hp, hv₀⟩, fun h => h.1⟩
    · simp only [join, place, left_append, left_inl, left_inr, right_append, right_inl,
        right_inr, List.append_nil, List.nil_append]
      exact ⟨fun hq => ⟨hu₀, hq⟩, fun h => h.2⟩
  · exact certifiable_and computable_closed
      (certifiable_comp left_computable Prod.fst hcP) (certifiable_comp right_computable Prod.snd hcQ)
  · refine ⟨fun h => ⟨?_, ?_⟩, fun ⟨hmP, hmQ⟩ w w' ξ hj hext =>
      ⟨hmP _ _ _ hj.1 (left_ext hext), hmQ _ _ _ hj.2 (right_ext hext)⟩⟩
    · rintro u _ ξ hp ⟨x, rfl⟩
      have := h (place u v₀) (place u v₀ ++ x.map Sum.inl) (ξ, ζ₀)
        (by simpa [join, place] using ⟨hp, hv₀⟩) ⟨_, rfl⟩
      simpa [join, place] using this.1
    · rintro v _ ζ hq ⟨x, rfl⟩
      have := h (place u₀ v) (place u₀ v ++ x.map Sum.inr) (ξ₀, ζ)
        (by simpa [join, place] using ⟨hu₀, hq⟩) ⟨_, rfl⟩
      simpa [join, place] using this.2

/-- **Independent falsifiable parts disjoin bit by bit.** -/
theorem join_or_bits {P Q : Claim ℕ Bool} (hP : ∃ u ξ, ¬ P u ξ) (hQ : ∃ v ζ, ¬ Q v ζ) :
    SameBits (join Or P Q) P Q := by
  obtain ⟨u₀, ξ₀, hu₀⟩ := hP
  obtain ⟨v₀, ζ₀, hv₀⟩ := hQ
  have hD : Factoring.Determined (join Or P Q) ↔ Factoring.Determined P ∧ Factoring.Determined Q := by
    refine ⟨fun h => ⟨fun u ξ ξ' => ?_, fun v ζ ζ' => ?_⟩,
      fun ⟨hP, hQ⟩ w ξ ξ' => or_congr (hP _ _ _) (hQ _ _ _)⟩
    · have := h (place u v₀) (ξ, ζ₀) (ξ', ζ₀)
      simpa [join, place, hv₀] using this
    · have := h (place u₀ v) (ξ₀, ζ) (ξ₀, ζ')
      simpa [join, place, hu₀] using this
  refine ⟨hD, ⟨fun hc => ?_, fun ⟨hcP, hcQ⟩ => ?_⟩, ?_⟩
  · refine ⟨certifiable_congr (fun u ξ => ?_)
      (certifiable_comp (place_left_computable v₀) (fun ξ => (ξ, ζ₀)) hc),
      certifiable_congr (fun v ζ => ?_)
      (certifiable_comp (place_right_computable u₀) (fun ζ => (ξ₀, ζ)) hc)⟩
    · simp [join, place, hv₀]
    · simp [join, place, hu₀]
  · exact certifiable_or
      (certifiable_comp left_computable Prod.fst hcP) (certifiable_comp right_computable Prod.snd hcQ)
  · refine ⟨fun h => ⟨?_, ?_⟩, fun ⟨hmP, hmQ⟩ w w' ξ hj hext =>
      hj.imp (fun hp => hmP _ _ _ hp (left_ext hext)) (fun hq => hmQ _ _ _ hq (right_ext hext))⟩
    · rintro u _ ξ hp ⟨x, rfl⟩
      have := h (place u v₀) (place u v₀ ++ x.map Sum.inl) (ξ, ζ₀)
        (by simp [join, place, hp]) ⟨_, rfl⟩
      simpa [join, place, hv₀] using this
    · rintro v _ ζ hq ⟨x, rfl⟩
      have := h (place u₀ v) (place u₀ v ++ x.map Sum.inr) (ξ₀, ζ)
        (by simp [join, place, hq]) ⟨_, rfl⟩
      simpa [join, place, hu₀] using this

end Effective.Connectives
