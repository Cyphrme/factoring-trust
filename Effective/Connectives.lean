import Effective.PositionalHonest
import Effective.Composition
import Witness.Connectives

/-!
# Effective.Connectives — the connective rule at the computable stratum

`Witness.Connectives` gives every compound claim a cell by one rule from its
parts' cells (the meet for `∧` and `∨`, determination alone for `¬`), proves
the rule sound at every stratum under the closure each connective needs, and
proves no rule from the parts' cells exact. This module takes the rule to the
computable stratum, where the tag layer lives, and proves it optimal there.

## Soundness, and the tag layer

The computable stratum meets the `∨` hypothesis (`computable_certifiableOr`,
from `Effective.Composition.computableMembership_or`), so the rule is sound
there for all three connectives. At that stratum, "every bit the cell sets
holds" is exactly the pair of signatures the tag layer already checks
(`holds_iff_signature`): `Cell.positiveSignature` for determination and
monotonicity, `Effective.HonestGrammar.certSignature` for certifiability.
`Tagged` is the connective closure of the honest atoms, flat and positional,
each compound tagged by the rule; `Tagged.no_overclaim` states that every
such tag meets both signatures, so the tag layer's guarantee, a tag may
under-claim but never over-claim, extends from atomic terms to every compound.

## Optimality

No sound rule from the parts' cells can report more than this one. For every
pair of cells, `and_optimal` and `or_optimal` exhibit parts with exactly those
cells whose compound has exactly the meet; for every cell, `not_optimal`
exhibits a claim with exactly that cell whose negation has exactly its
`Cell.neg`. `sound_rules_below` draws the consequence: any rule sound on every
claim over this alphabet and context reports no bit the rule here does not.

The witnesses live over the alphabet `ℕ ⊕ ℕ` and the context `Bool × Bool`.
Each cell has a base claim over `ℕ` and `Bool` (`base`), whose certifiability
failures come from the halting problem (`Effective.NonCertifiable`). A
compound's parts are made independent by giving each its own half: the left
part reads the left-tagged entries and the first context bit, the right part
the right-tagged entries and the second (`join`). Independent parts compose
bit by bit: `φ ∧ ψ` has a property iff both parts do, once each part is
satisfiable, and `φ ∨ ψ` iff both do, once each is falsifiable
(`join_and_bits`, `join_or_bits`). Without the hypothesis this fails: a
constantly false part decides a conjunction on its own, and a constantly true
one a disjunction.

The negation witness for a certifiable cell needs a certifiable claim whose
negation is not certifiable, certifiability being of the claim over the
record, not a bounded certificate over a commitment: "some entry names a program that halts"
(`haltClaim`), recursively enumerable by searching for a halting step count,
whose negation is `Effective.NonCertifiable.unsettledClaim`.
-/

namespace Effective.Connectives

open EonEalm TrichotomyComp Witness.Grammar Witness.Composition Witness.Connectives
open Effective.HonestGrammar (certSignature computableMembership_congr)

/-! ## Soundness at the computable stratum -/

section Sound

variable {Entry Context : Type} [Primcodable Entry] [Nonempty Context]

/-- The computable stratum meets `CertifiableOr`: the checker for `ψ₁ ∨ ψ₂`
    takes a certificate of either part, over the sum of their certificate
    types. -/
theorem computable_certifiableOr :
    CertifiableOr computable (inferInstance : Primcodable (Record Entry)) :=
  fun _ _ h₁ h₂ => Effective.Composition.computableMembership_or h₁ h₂

/-- At the computable stratum, a cell holds of a claim exactly when the claim
    meets the cell's positive signature and its certifiability signature, the
    two halves the tag layer checks. -/
theorem holds_iff_signature (c : Cell) (φ : Claim Entry Context) :
    Holds computable inferInstance c φ ↔
      Cell.positiveSignature c φ ∧ certSignature c φ := by
  cases c <;>
    simp only [Holds, Certified, Cell.det, Cell.cert, Cell.mono, Cell.positiveSignature,
      certSignature, true_implies, Bool.false_eq_true, false_implies, and_true, true_and] <;>
    first
    | exact Iff.rfl
    | exact ⟨fun ⟨hd, hc, hm⟩ => ⟨⟨hd, hm⟩, hc⟩, fun ⟨⟨hd, hm⟩, hc⟩ => ⟨hd, hc, hm⟩⟩

/-- The connective closure of the honest atoms, each compound tagged by the
    rule: a flat or a positional term whose tag is honest (`CTerm`) is tagged
    by its own cell; `∧` and `∨` take the meet of their parts' tags; `¬` takes
    `Cell.neg`. -/
inductive Tagged : Cell → Claim Entry Context → Prop where
  | flat {M V : Type} {Γm : Instance.QueryProof.FoldMonoid M}
      (t : Effective.HonestGrammar.CTerm (Entry := Entry) (Context := Context) (V := V) Γm) :
      Tagged t.term.cell (denote Context t.term)
  | positional {M : Nat → Nat → Type} {Γm : Witness.Positional.PositionalMonoid M} {V : Type}
      (t : Effective.PositionalHonest.CTerm (Entry := Entry) (Context := Context) Γm V) :
      Tagged t.term.cell (Witness.PositionalGrammar.denote Context t.term)
  | and {a b : Cell} {φ ψ : Claim Entry Context} :
      Tagged a φ → Tagged b ψ → Tagged (a.meet b) (Claim.and φ ψ)
  | or {a b : Cell} {φ ψ : Claim Entry Context} :
      Tagged a φ → Tagged b ψ → Tagged (a.meet b) (Claim.or φ ψ)
  | not {a : Cell} {φ : Claim Entry Context} : Tagged a φ → Tagged a.neg (Claim.not φ)

/-- **No compound tag over-claims.** Every claim built from honest atoms by
    `∧`, `∨` and `¬`, tagged by the rule, meets its tag's positive signature
    (where the tag says determined or monotone, the claim is) and its
    certifiability signature (where the tag says checked, the claim's
    determined projection has a computable-membership checker). The atoms are
    `Effective.HonestGrammar.CTerm_no_overclaim` and
    `Effective.PositionalHonest.CTerm_no_overclaim`; each connective is
    `holds_and`, `holds_or` or `holds_not` at the computable stratum. -/
theorem Tagged.no_overclaim {c : Cell} {φ : Claim Entry Context} (h : Tagged c φ) :
    Cell.positiveSignature c φ ∧ certSignature c φ := by
  refine (holds_iff_signature c φ).mp ?_
  induction h with
  | flat t => exact (holds_iff_signature _ _).mpr (Effective.HonestGrammar.CTerm_no_overclaim t)
  | positional t =>
      exact (holds_iff_signature _ _).mpr (Effective.PositionalHonest.CTerm_no_overclaim t)
  | and _ _ ha hb => exact holds_and computable_closed ha hb
  | or _ _ ha hb => exact holds_or computable_certifiableOr ha hb
  | not _ ha => exact holds_not ha

end Sound

/-! ## Certifiability tools over an arbitrary alphabet -/

section Tools

variable {E E' : Type} [Primcodable E] [Primcodable E']

/-- Computable membership pulls back along a computable map of records. -/
theorem computableMembership_comp {ψ : Record E → Prop} {f : Record E' → Record E}
    (hf : Computable f) (h : ComputableMembership ψ) : ComputableMembership (fun w => ψ (f w)) := by
  obtain ⟨W, hW, Chk, hChk, hiff⟩ := h
  letI := hW
  exact ⟨W, hW, fun w t => Chk (f w) t,
    ComputablePred.comp hChk (Computable.pair (hf.comp Computable.fst) Computable.snd),
    fun w => hiff (f w)⟩

/-- A computable predicate has computable membership, over the trivial
    certificate. -/
theorem computableMembership_of_computablePred {ψ : Record E → Prop} (h : ComputablePred ψ) :
    ComputableMembership ψ :=
  ⟨Unit, inferInstance, fun w _ => ψ w, ComputablePred.comp h Computable.fst,
    fun _ => ⟨fun h => ⟨(), h⟩, fun ⟨_, h⟩ => h⟩⟩

variable {C : Type} [Nonempty C]

/-- A claim that ignores its context is certified at the computable stratum
    exactly when its record predicate has computable membership. -/
theorem certified_recordOnly_iff (ψ : Record E → Prop) :
    Certified computable inferInstance (fun w (_ : C) => ψ w) ↔ ComputableMembership ψ :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨fun _ _ _ => Iff.rfl, h⟩⟩

end Tools

/-! ## Optimality at the computable stratum -/

section Optimality

open Effective.NonCertifiable Nat.Partrec

/-- Exactness at the computable stratum. -/
abbrev ExactC {E C : Type} [Primcodable E] [Nonempty C] (c : Cell) (φ : Claim E C) : Prop :=
  Exact computable (inferInstance : Primcodable (Record E)) c φ

/-- `Certified` at the computable stratum. -/
abbrev CertifiedC {E C : Type} [Primcodable E] [Nonempty C] (φ : Claim E C) : Prop :=
  Certified computable (inferInstance : Primcodable (Record E)) φ

/-! ### A certifiable claim whose negation is not -/

/-- Some entry of the record names a program that halts on input `0`. Its
    negation is `unsettledClaim`, which is not certifiable. -/
def haltClaim : Claim ℕ Bool := fun w _ => ∃ e ∈ w, (Code.eval (entryCode e) 0).Dom

/-- `haltClaim` is recursively enumerable: a certificate is a step count
    within which some entry's program halts (`Code.evaln`, primitive
    recursive). -/
theorem haltClaim_computableMembership :
    ComputableMembership (fun w : Record ℕ => ∃ e ∈ w, (Code.eval (entryCode e) 0).Dom) := by
  refine ⟨ℕ, inferInstance, fun w k => ∃ e ∈ w, (Code.evaln k (entryCode e) 0).isSome = true,
    ?_, fun w => ?_⟩
  · have hcode : Primrec (entryCode : ℕ → Code) :=
      (Primrec.ofNat Code).comp Primrec.encode
    have hf : Primrec (fun p : ℕ × ℕ => (Code.evaln p.2 (entryCode p.1) 0).isSome) :=
      Primrec.option_isSome.comp (Code.primrec_evaln.comp
        (Primrec.pair (Primrec.pair Primrec.snd (hcode.comp Primrec.fst)) (Primrec.const 0)))
    have hR : PrimrecRel (fun (e k : ℕ) => (Code.evaln k (entryCode e) 0).isSome = true) :=
      PrimrecRel.comp Primrec.eq hf (Primrec.const true)
    exact PrimrecPred.computablePred (PrimrecRel.exists_mem_list hR)
  · constructor
    · rintro ⟨e, he, hdom⟩
      obtain ⟨x, hx⟩ := Part.dom_iff_mem.mp hdom
      obtain ⟨k, hk⟩ := Code.evaln_complete.mp hx
      exact ⟨k, e, he, Option.isSome_iff_exists.mpr ⟨x, hk⟩⟩
    · rintro ⟨k, e, he, hk⟩
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hk
      exact ⟨e, he, Part.dom_iff_mem.mpr ⟨x, Code.evaln_sound hx⟩⟩

/-! ### A base claim for each cell -/

/-- A claim over `ℕ` and `Bool` for each cell: some entry halts (Row 1); the
    context is `true` (Row 2); the record is empty (Row 3); some entry
    diverges (Row 4); the context is `true` and the record empty (Row 5); every
    entry diverges (Row 6). -/
def base : Cell → Claim ℕ Bool
  | .row1 => haltClaim
  | .row2 => contextClaim ℕ true
  | .row3 => emptyClaim ℕ Bool
  | .row4 => stuckClaim Bool
  | .row5 => fun w ξ => ξ = true ∧ w = []
  | .row6 => unsettledClaim Bool

theorem emptyRecord_computableMembership : ComputableMembership (fun w : Record ℕ => w = []) :=
  computableMembership_of_computablePred
    (PrimrecPred.computablePred (PrimrecRel.comp Primrec.eq Primrec.id (Primrec.const [])))

/-- Some entry diverges: otherwise `stuckClaim` would be constantly false, and
    so certifiable. -/
theorem exists_diverges : ∃ e : ℕ, Diverges e := by
  refine Classical.byContradiction fun hne =>
    stuckClaim_not_computableMembership (Entry := ℕ) Bool ?_
  refine computableMembership_congr (ψ' := fun _ => False) (fun w => ?_)
    (computableMembership_of_computablePred (ComputablePred.computable_iff.mpr
      ⟨fun _ => false, Computable.const false, by funext; simp⟩))
  exact ⟨fun ⟨e, _, he⟩ => hne ⟨e, he⟩, False.elim⟩

theorem base_exact (c : Cell) : ExactC c (base c) := by
  have hnd : ¬ Factoring.Determined (contextClaim ℕ true) :=
    fun h => Bool.false_ne_true ((h [] true false).mp rfl)
  cases c
  · refine ⟨⟨fun _ => rfl, fun _ _ _ _ => Iff.rfl⟩,
      ⟨fun _ => rfl, fun _ => (certified_recordOnly_iff _).mpr haltClaim_computableMembership⟩,
      ⟨fun _ => rfl, fun _ => ?_⟩⟩
    rintro w _ ξ ⟨e, he, hd⟩ ⟨u, rfl⟩
    exact ⟨e, List.mem_append_left u he, hd⟩
  · exact exact_row2 hnd fun _ _ _ h _ => h
  · refine ⟨⟨fun _ => rfl, fun _ _ _ _ => Iff.rfl⟩,
      ⟨fun _ => rfl, fun _ => (certified_recordOnly_iff _).mpr emptyRecord_computableMembership⟩,
      ⟨fun h => absurd h (emptyClaim_not_monotone 0), fun h => nomatch h⟩⟩
  · exact ⟨⟨fun _ => rfl, fun _ => stuckClaim_determined Bool⟩,
      ⟨fun ⟨_, h⟩ => absurd h (stuckClaim_not_computableMembership Bool), fun h => nomatch h⟩,
      ⟨fun _ => rfl, fun _ => stuckClaim_monotone Bool⟩⟩
  · have hnd5 : ¬ Factoring.Determined (base .row5) :=
      fun h => Bool.false_ne_true ((h [] true false).mp ⟨rfl, rfl⟩).1
    refine ⟨⟨fun h => absurd h hnd5, fun h => nomatch h⟩,
      ⟨fun ⟨hd, _⟩ => absurd hd hnd5, fun h => nomatch h⟩, ⟨fun h => ?_, fun h => nomatch h⟩⟩
    exact (List.cons_ne_nil 0 [] (h [] [0] true ⟨rfl, rfl⟩ ⟨[0], rfl⟩).2).elim
  · exact ⟨⟨fun _ => rfl, fun _ => unsettledClaim_determined Bool⟩,
      ⟨fun ⟨_, h⟩ => absurd h (unsettledClaim_not_computableMembership Bool), fun h => nomatch h⟩,
      ⟨fun h => absurd h (unsettledClaim_not_monotone true), fun h => nomatch h⟩⟩

theorem base_sat (c : Cell) : ∃ w ξ, base c w ξ := by
  cases c
  · exact ⟨[codeEntry Code.zero], true, _, List.mem_singleton_self _,
      Classical.byContradiction not_diverges_settledEntry⟩
  · exact ⟨[], true, rfl⟩
  · exact ⟨[], true, rfl⟩
  · obtain ⟨e, he⟩ := exists_diverges
    exact ⟨[e], true, e, List.mem_singleton_self _, he⟩
  · exact ⟨[], true, rfl, rfl⟩
  · exact ⟨[], true, fun _ h => nomatch h⟩

theorem base_fals (c : Cell) : ∃ w ξ, ¬ base c w ξ := by
  cases c
  · exact ⟨[], true, fun ⟨_, h, _⟩ => nomatch h⟩
  · exact ⟨[], false, Bool.false_ne_true⟩
  · exact ⟨[0], true, List.cons_ne_nil 0 []⟩
  · exact ⟨[], true, fun ⟨_, h, _⟩ => nomatch h⟩
  · exact ⟨[], false, fun h => Bool.false_ne_true h.1⟩
  · exact ⟨[codeEntry Code.zero], true,
      fun h => not_diverges_settledEntry (h _ (List.mem_singleton_self _))⟩

/-! ### Independent parts -/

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
def SameBits {E C E' C' : Type} [Primcodable E] [Nonempty C] [Primcodable E'] [Nonempty C']
    (φ : Claim E C) (P Q : Claim E' C') : Prop :=
  (Factoring.Determined φ ↔ Factoring.Determined P ∧ Factoring.Determined Q) ∧ (CertifiedC φ ↔ CertifiedC P ∧ CertifiedC Q) ∧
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
  refine ⟨hD, ⟨fun ⟨hd, hc⟩ => ?_, fun ⟨⟨hdP, hcP⟩, ⟨hdQ, hcQ⟩⟩ => ?_⟩, ?_⟩
  · obtain ⟨hdP, hdQ⟩ := hD.mp hd
    refine ⟨⟨hdP, computableMembership_congr (fun u => ?_)
      (computableMembership_comp (place_left_computable v₀) hc)⟩,
      ⟨hdQ, computableMembership_congr (fun v => ?_)
      (computableMembership_comp (place_right_computable u₀) hc)⟩⟩
    · rw [determinedProj_iff hdP u true, determinedProj_iff hd _ (true, ζ₀)]
      simp only [join, place, left_append, left_inl, left_inr, right_append, right_inl,
        right_inr, List.append_nil, List.nil_append]
      exact ⟨fun hp => ⟨hp, hv₀⟩, fun h => h.1⟩
    · rw [determinedProj_iff hdQ v true, determinedProj_iff hd _ (ξ₀, true)]
      simp only [join, place, left_append, left_inl, left_inr, right_append, right_inl,
        right_inr, List.append_nil, List.nil_append]
      exact ⟨fun hq => ⟨hu₀, hq⟩, fun h => h.2⟩
  · have hd := hD.mpr ⟨hdP, hdQ⟩
    refine ⟨hd, computableMembership_congr (fun w => ?_)
      (Effective.Composition.computableMembership_and
        (computableMembership_comp left_computable hcP)
        (computableMembership_comp right_computable hcQ))⟩
    rw [determinedProj_iff hd w (true, true), determinedProj_iff hdP _ true,
      determinedProj_iff hdQ _ true]
    rfl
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
  refine ⟨hD, ⟨fun ⟨hd, hc⟩ => ?_, fun ⟨⟨hdP, hcP⟩, ⟨hdQ, hcQ⟩⟩ => ?_⟩, ?_⟩
  · obtain ⟨hdP, hdQ⟩ := hD.mp hd
    have hv₀' : ∀ ζ, ¬ Q v₀ ζ := fun ζ h => hv₀ ((hdQ v₀ ζ ζ₀).mp h)
    have hu₀' : ∀ ξ, ¬ P u₀ ξ := fun ξ h => hu₀ ((hdP u₀ ξ ξ₀).mp h)
    refine ⟨⟨hdP, computableMembership_congr (fun u => ?_)
      (computableMembership_comp (place_left_computable v₀) hc)⟩,
      ⟨hdQ, computableMembership_congr (fun v => ?_)
      (computableMembership_comp (place_right_computable u₀) hc)⟩⟩
    · rw [determinedProj_iff hdP u true, determinedProj_iff hd _ (true, true)]
      simp [join, place, hv₀']
    · rw [determinedProj_iff hdQ v true, determinedProj_iff hd _ (true, true)]
      simp [join, place, hu₀']
  · have hd := hD.mpr ⟨hdP, hdQ⟩
    refine ⟨hd, computableMembership_congr (fun w => ?_)
      (Effective.Composition.computableMembership_or
        (computableMembership_comp left_computable hcP)
        (computableMembership_comp right_computable hcQ))⟩
    rw [determinedProj_iff hd w (true, true), determinedProj_iff hdP _ true,
      determinedProj_iff hdQ _ true]
    rfl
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

/-- Bitwise agreement with two exact parts gives the exact meet. -/
theorem exact_meet_of_bits {E C : Type} [Primcodable E] [Nonempty C] {φ : Claim E C}
    {P Q : Claim ℕ Bool} {a b : Cell} (h : SameBits φ P Q) (ha : ExactC a P) (hb : ExactC b Q) :
    ExactC (a.meet b) φ := by
  simp only [ExactC, Exact, Cell.meet_det, Cell.meet_cert, Cell.meet_mono, Bool.and_eq_true]
  exact ⟨h.1.trans (and_congr ha.1 hb.1), h.2.1.trans (and_congr ha.2.1 hb.2.1),
    h.2.2.trans (and_congr ha.2.2 hb.2.2)⟩

theorem trueClaim_exact : ExactC .row1 (trueClaim ℕ Bool) :=
  ⟨⟨fun _ => rfl, fun _ => trueClaim_determined⟩,
    ⟨fun _ => rfl, fun _ => (certified_recordOnly_iff (fun _ => True)).mpr
      (computableMembership_of_computablePred (ComputablePred.computable_iff.mpr
        ⟨fun _ => true, Computable.const true, by funext; simp⟩))⟩,
    ⟨fun _ => rfl, fun _ => trueClaim_monotone⟩⟩

/-- The part carrying cell `a`, on the left half. -/
def leftPart (a : Cell) : Claim (ℕ ⊕ ℕ) (Bool × Bool) := join And (base a) (trueClaim ℕ Bool)

/-- The part carrying cell `b`, on the right half. -/
def rightPart (b : Cell) : Claim (ℕ ⊕ ℕ) (Bool × Bool) := join And (trueClaim ℕ Bool) (base b)

theorem leftPart_exact (a : Cell) : ExactC a (leftPart a) := by
  simpa using exact_meet_of_bits (join_and_bits (base_sat a) ⟨[], true, trivial⟩)
    (base_exact a) trueClaim_exact

theorem rightPart_exact (b : Cell) : ExactC b (rightPart b) := by
  simpa using exact_meet_of_bits (join_and_bits ⟨[], true, trivial⟩ (base_sat b))
    trueClaim_exact (base_exact b)

/-- **The meet is optimal for `∧`.** For every pair of cells, parts with
    exactly those cells whose conjunction has exactly their meet. -/
theorem and_optimal (a b : Cell) : ∃ φ ψ : Claim (ℕ ⊕ ℕ) (Bool × Bool),
    ExactC a φ ∧ ExactC b ψ ∧ ExactC (a.meet b) (Claim.and φ ψ) := by
  refine ⟨leftPart a, rightPart b, leftPart_exact a, rightPart_exact b, ?_⟩
  have heq : Claim.and (leftPart a) (rightPart b) = join And (base a) (base b) := by
    funext w ξ
    simp [Claim.and, leftPart, rightPart, join, trueClaim]
  rw [heq]
  exact exact_meet_of_bits (join_and_bits (base_sat a) (base_sat b)) (base_exact a) (base_exact b)

/-- **The meet is optimal for `∨`.** For every pair of cells, parts with
    exactly those cells whose disjunction has exactly their meet. -/
theorem or_optimal (a b : Cell) : ∃ φ ψ : Claim (ℕ ⊕ ℕ) (Bool × Bool),
    ExactC a φ ∧ ExactC b ψ ∧ ExactC (a.meet b) (Claim.or φ ψ) := by
  refine ⟨leftPart a, rightPart b, leftPart_exact a, rightPart_exact b, ?_⟩
  have heq : Claim.or (leftPart a) (rightPart b) = join Or (base a) (base b) := by
    funext w ξ
    simp [Claim.or, leftPart, rightPart, join, trueClaim]
  rw [heq]
  exact exact_meet_of_bits (join_or_bits (base_fals a) (base_fals b)) (base_exact a) (base_exact b)

/-- **`Cell.neg` is optimal for `¬`.** For every cell, a claim with exactly that
    cell whose negation has exactly its `Cell.neg`. The claim is the cell's
    base claim or "some right entry halts"; its negation is the base claim's
    negation and "every right entry diverges"; that conjunct is not
    certifiable and not monotone, so the negation's certifiability and
    monotonicity bits are clear whatever the base claim is, and its
    determination bit is the base claim's. For the two
    certifiable cells this negates a certifiable claim into one that is not. -/
theorem not_optimal (a : Cell) : ∃ φ : Claim (ℕ ⊕ ℕ) (Bool × Bool),
    ExactC a φ ∧ ExactC a.neg (Claim.not φ) := by
  refine ⟨join Or (base a) haltClaim, ?_, ?_⟩
  · simpa using exact_meet_of_bits (join_or_bits (base_fals a) ⟨[], true, fun ⟨_, h, _⟩ => nomatch h⟩)
      (base_exact a) (base_exact .row1)
  · have heq : Claim.not (join Or (base a) haltClaim) =
        join And (Claim.not (base a)) (unsettledClaim Bool) := by
      funext w ξ
      simp [Claim.not, join, haltClaim, unsettledClaim, Diverges, not_or]
    rw [heq]
    obtain ⟨u, ξ, hu⟩ := base_fals a
    have hb := join_and_bits (P := Claim.not (base a)) ⟨u, ξ, hu⟩ (base_sat .row6)
    have h6 := base_exact .row6
    simp only [ExactC, Exact, Cell.neg_det, Cell.neg_cert, Cell.neg_mono]
    refine ⟨hb.1.trans ?_, hb.2.1.trans ?_, hb.2.2.trans ?_⟩
    · rw [not_determined_iff, ← (base_exact a).1]
      exact and_iff_left (h6.1.mpr rfl)
    · exact ⟨(fun h => nomatch h6.2.1.mp h.2), (fun h => nomatch h)⟩
    · exact ⟨(fun h => nomatch h6.2.2.mp h.2), (fun h => nomatch h)⟩

/-- **No sound rule reports more.** A rule for `∧` or `∨` from the parts'
    cells that is sound on every claim over this alphabet and context
    reports, for every pair of cells, no bit their meet does not; a rule for
    `¬` sound on the same claims reports no bit `Cell.neg` does not. -/
theorem sound_rules_below :
    (∀ R : Cell → Cell → Cell, (∀ (a b : Cell) (φ ψ : Claim (ℕ ⊕ ℕ) (Bool × Bool)),
      ExactC a φ → ExactC b ψ →
        Holds computable inferInstance (R a b) (Claim.and φ ψ)) →
      ∀ a b, (R a b).le (a.meet b)) ∧
    (∀ R : Cell → Cell → Cell, (∀ (a b : Cell) (φ ψ : Claim (ℕ ⊕ ℕ) (Bool × Bool)),
      ExactC a φ → ExactC b ψ →
        Holds computable inferInstance (R a b) (Claim.or φ ψ)) →
      ∀ a b, (R a b).le (a.meet b)) ∧
    (∀ R : Cell → Cell, (∀ (a : Cell) (φ : Claim (ℕ ⊕ ℕ) (Bool × Bool)),
      ExactC a φ → Holds computable inferInstance (R a) (Claim.not φ)) →
      ∀ a, (R a).le a.neg) := by
  refine ⟨fun R hR a b => ?_, fun R hR a b => ?_, fun R hR a => ?_⟩
  · obtain ⟨φ, ψ, hφ, hψ, h⟩ := and_optimal a b
    exact (hR a b φ ψ hφ hψ).le_of_exact h
  · obtain ⟨φ, ψ, hφ, hψ, h⟩ := or_optimal a b
    exact (hR a b φ ψ hφ hψ).le_of_exact h
  · obtain ⟨φ, hφ, h⟩ := not_optimal a
    exact (hR a φ hφ).le_of_exact h

end Optimality

end Effective.Connectives
