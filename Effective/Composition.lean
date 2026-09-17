import Effective.Trichotomy
import Witness.Composition

/-!
# Effective.Composition — composition preserves computable membership

`Witness.Composition.and_closed_row1`/`or_closed_row1` close Row 1's full
triple (`Determined ∧ HasChecker ∧ Monotone`) under `∧`/`∨`, at the oracle
stratum where `HasChecker` is trivial. This module is the same closure at the
computable stratum: `HasChecker` replaced by `TrichotomyComp.
ComputableMembership`, which is genuinely NOT trivial (an arbitrary checker
need not be `ComputablePred`), so `computableMembership_and`/`_or` below are
real content — the "certificate for the composite constructible from the
parts" obligation, discharged by an explicit `Primcodable`-witness-pairing
construction, the same shape `hasChecker_and`/`hasChecker_or` already use, now
carrying a `ComputablePred` proof for the paired/summed checker rather than
nothing at all. `and_closed_row1_comp`/`or_closed_row1_comp` assemble them with
`Witness.Composition`'s own `and_determined`/`and_monotone`/`determinedProj_and`
(unchanged, reused), exactly mirroring `and_closed_row1`'s own assembly.
-/

namespace Effective.Composition

open EonEalm TrichotomyComp Witness.Composition

variable {Entry Context : Type} [Primcodable Entry] [Nonempty Context]

/-- `ComputableMembership` travels along a pointwise iff — needed below to
    transport `computableMembership_and`/`_or` (stated on the raw pointwise
    `∧`/`∨`) across `determinedProj_and`/`_or`'s own iff onto the composite
    claim's actual projection. -/
theorem computableMembership_congr {ψ ψ' : Record Entry → Prop} (h : ∀ w, ψ w ↔ ψ' w)
    (hc : ComputableMembership ψ') : ComputableMembership ψ := by
  obtain ⟨W, hW, Chk, hChk, hiff⟩ := hc
  exact ⟨W, hW, Chk, hChk, fun w => (h w).trans (hiff w)⟩

/-! ## The checker pairs/sums, now `ComputablePred` -/

/-- **`∧`, computably.** A checker pairing `Chk₁`/`Chk₂` (`Witness.Composition.
    hasChecker_and`'s own construction) is `ComputablePred` when both parts are:
    the paired predicate `fun p => Chk₁ p.1 p.2.1 ∧ Chk₂ p.1 p.2.2` composes each
    part with a `Computable` projection, then closes under `∧`
    (`TrichotomyComp.ComputablePred.and`). -/
theorem computableMembership_and {ψ₁ ψ₂ : Record Entry → Prop}
    (h₁ : ComputableMembership ψ₁) (h₂ : ComputableMembership ψ₂) :
    ComputableMembership (fun w => ψ₁ w ∧ ψ₂ w) := by
  obtain ⟨W₁, hW₁, Chk₁, hChk₁, hiff₁⟩ := h₁
  obtain ⟨W₂, hW₂, Chk₂, hChk₂, hiff₂⟩ := h₂
  letI := hW₁
  letI := hW₂
  refine ⟨W₁ × W₂, inferInstance, fun w t => Chk₁ w t.1 ∧ Chk₂ w t.2, ?_, fun w => ?_⟩
  · show ComputablePred (fun p : Record Entry × (W₁ × W₂) => Chk₁ p.1 p.2.1 ∧ Chk₂ p.1 p.2.2)
    apply ComputablePred.and
    · exact ComputablePred.comp hChk₁
        (Computable.pair Computable.fst (Computable.fst.comp Computable.snd))
    · exact ComputablePred.comp hChk₂
        (Computable.pair Computable.fst (Computable.snd.comp Computable.snd))
  · constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨t1, ht1⟩ := (hiff₁ w).mp h1
      obtain ⟨t2, ht2⟩ := (hiff₂ w).mp h2
      exact ⟨(t1, t2), ht1, ht2⟩
    · rintro ⟨⟨t1, t2⟩, ht1, ht2⟩
      exact ⟨(hiff₁ w).mpr ⟨t1, ht1⟩, (hiff₂ w).mpr ⟨t2, ht2⟩⟩

/-- **`∨`, computably.** The dual construction, over the sum witness type
    (`Primcodable.sum`, an automatic instance): the checker's `Bool`-valued
    computable indicator (`ComputablePred.computable_iff`, the same route
    `TrichotomyComp.entryMemComputable` uses) is built by `Sum.casesOn` on the
    two parts' own indicators, computable by `Computable.sumCasesOn`. -/
theorem computableMembership_or {ψ₁ ψ₂ : Record Entry → Prop}
    (h₁ : ComputableMembership ψ₁) (h₂ : ComputableMembership ψ₂) :
    ComputableMembership (fun w => ψ₁ w ∨ ψ₂ w) := by
  obtain ⟨W₁, hW₁, Chk₁, hChk₁, hiff₁⟩ := h₁
  obtain ⟨W₂, hW₂, Chk₂, hChk₂, hiff₂⟩ := h₂
  letI := hW₁
  letI := hW₂
  obtain ⟨g₁, hg₁, hgeq₁⟩ := ComputablePred.computable_iff.1 hChk₁
  obtain ⟨g₂, hg₂, hgeq₂⟩ := ComputablePred.computable_iff.1 hChk₂
  refine ⟨W₁ ⊕ W₂, inferInstance,
    fun w t => match t with
      | Sum.inl t1 => Chk₁ w t1
      | Sum.inr t2 => Chk₂ w t2, ?_, fun w => ?_⟩
  · have hg1 : Computable₂ (fun (a : Record Entry × (W₁ ⊕ W₂)) (t1 : W₁) => g₁ (a.1, t1)) :=
      (hg₁.comp (Computable.pair (Computable.fst.comp Computable.fst) Computable.snd)).to₂
    have hg2 : Computable₂ (fun (a : Record Entry × (W₁ ⊕ W₂)) (t2 : W₂) => g₂ (a.1, t2)) :=
      (hg₂.comp (Computable.pair (Computable.fst.comp Computable.fst) Computable.snd)).to₂
    have hg := Computable.sumCasesOn
      (f := (Prod.snd : Record Entry × (W₁ ⊕ W₂) → W₁ ⊕ W₂)) Computable.snd hg1 hg2
    refine ComputablePred.computable_iff.2 ⟨_, hg, ?_⟩
    funext p
    rcases p with ⟨w, t | t⟩
    · exact congrFun hgeq₁ (w, t)
    · exact congrFun hgeq₂ (w, t)
  · constructor
    · rintro (h1 | h2)
      · obtain ⟨t1, ht1⟩ := (hiff₁ w).mp h1
        exact ⟨Sum.inl t1, ht1⟩
      · obtain ⟨t2, ht2⟩ := (hiff₂ w).mp h2
        exact ⟨Sum.inr t2, ht2⟩
    · rintro ⟨t, ht⟩
      cases t with
      | inl t1 => exact Or.inl ((hiff₁ w).mpr ⟨t1, ht⟩)
      | inr t2 => exact Or.inr ((hiff₂ w).mpr ⟨t2, ht⟩)

/-! ## Positive closure at Row 1, computably -/

/-- **Row 1 closes under `∧`, at the computable stratum.** Two claims each
    carrying `Determined ∧ ComputableMembership ∧ Monotone` compose to a claim
    carrying the same triple. `and_determined`/`and_monotone`
    (`Witness.Composition`, unchanged) close the D/M halves; the new content is
    `computableMembership_and`, transported across the composite's own
    projection via `determinedProj_and` exactly as `and_hasChecker` transports
    `hasChecker_and`. -/
theorem and_closed_row1_comp {φ ψ : Claim Entry Context} (hφd : Determined φ) (hψd : Determined ψ)
    (hφc : ComputableMembership (determinedProj φ hφd)) (hψc : ComputableMembership (determinedProj ψ hψd))
    (hφm : Monotone φ) (hψm : Monotone ψ) :
    ∃ hand : Determined (Claim.and φ ψ),
      ComputableMembership (determinedProj (Claim.and φ ψ) hand) ∧ Monotone (Claim.and φ ψ) := by
  refine ⟨and_determined hφd hψd, ?_, and_monotone hφm hψm⟩
  have hcomp : ComputableMembership (fun w => determinedProj φ hφd w ∧ determinedProj ψ hψd w) :=
    computableMembership_and hφc hψc
  exact computableMembership_congr
    (fun w => (determinedProj_and hφd hψd (and_determined hφd hψd) w).symm) hcomp

/-- The `∨` counterpart, identical shape. -/
theorem or_closed_row1_comp {φ ψ : Claim Entry Context} (hφd : Determined φ) (hψd : Determined ψ)
    (hφc : ComputableMembership (determinedProj φ hφd)) (hψc : ComputableMembership (determinedProj ψ hψd))
    (hφm : Monotone φ) (hψm : Monotone ψ) :
    ∃ hor : Determined (Claim.or φ ψ),
      ComputableMembership (determinedProj (Claim.or φ ψ) hor) ∧ Monotone (Claim.or φ ψ) := by
  refine ⟨or_determined hφd hψd, ?_, or_monotone hφm hψm⟩
  have hcomp : ComputableMembership (fun w => determinedProj φ hφd w ∨ determinedProj ψ hψd w) :=
    computableMembership_or hφc hψc
  exact computableMembership_congr
    (fun w => (determinedProj_or hφd hψd (or_determined hφd hψd) w).symm) hcomp

end Effective.Composition
