import Effective.Trichotomy
import Effective.HonestGrammar
import Witness.Composition
import Witness.Connectives

/-!
# Effective.Composition — composition preserves computable certifiability

`Witness.Composition.and_closed_row1`/`or_closed_row1` close Row 1's full
triple (`Determined ∧ Certifiable ∧ Monotone`) under `∧`/`∨` at the oracle
stratum, where certifiability is determination. This module is the same
closure at the computable stratum, where certifiability is genuinely not
trivial (an arbitrary checker need not be `ComputablePred`), so the
certificate for the composite, constructible from the parts, is real content.
For `∧` it is `Witness.Connectives.certifiable_and` at `computable_closed`,
which pairs certificates at every closed stratum; for `∨` it is
`certifiable_or` below, which sums them, a construction `Stratum` cannot
express, now carrying a `ComputablePred` proof for the summed checker.
`and_closed_row1_comp`/`or_closed_row1_comp` assemble them with
`Witness.Composition`'s own `and_monotone`/`or_monotone`, exactly mirroring
`and_closed_row1`'s own assembly.
-/

namespace Effective.Composition

open EonEalm TrichotomyComp Witness.Composition

variable {Entry Context : Type} [Primcodable Entry]

/-! ## The checker sum, now `ComputablePred` -/

/-- **`∨`, computably.** The checker takes a certificate of either part, over
    the sum witness type (`Primcodable.sum`, an automatic instance): its
    `Bool`-valued computable indicator (`ComputablePred.computable_iff`, the same
    route `TrichotomyComp.entryMemComputable` uses) is built by `Sum.casesOn` on
    the two parts' own indicators, computable by `Computable.sumCasesOn`. -/
theorem certifiable_or {X : Type} {φ ψ : Record Entry → X → Prop}
    (h₁ : Factoring.Certifiable computable (inferInstance : Primcodable (Record Entry)) φ)
    (h₂ : Factoring.Certifiable computable (inferInstance : Primcodable (Record Entry)) ψ) :
    Factoring.Certifiable computable (inferInstance : Primcodable (Record Entry))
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
      · obtain ⟨t1, ht1⟩ := (hiff₁ w ξ).mp h1
        exact ⟨Sum.inl t1, ht1⟩
      · obtain ⟨t2, ht2⟩ := (hiff₂ w ξ).mp h2
        exact ⟨Sum.inr t2, ht2⟩
    · rintro ⟨t, ht⟩
      cases t with
      | inl t1 => exact Or.inl ((hiff₁ w ξ).mpr ⟨t1, ht⟩)
      | inr t2 => exact Or.inr ((hiff₂ w ξ).mpr ⟨t2, ht⟩)

/-! ## Positive closure at Row 1, computably -/

/-- **Row 1 closes under `∧`, at the computable stratum.** Two claims each
    computably certifiable and monotone compose to a claim that is both.
    `and_monotone` (`Witness.Composition`, unchanged) closes the monotone half;
    the certifiable half is `Witness.Connectives.certifiable_and` at the
    computable stratum, and determination follows from either
    (`Factoring.Certifiable.determined`). -/
theorem and_closed_row1_comp {φ ψ : Claim Entry Context}
    (hφc : Factoring.Certifiable computable (inferInstance : Primcodable (Record Entry)) φ)
    (hψc : Factoring.Certifiable computable (inferInstance : Primcodable (Record Entry)) ψ)
    (hφm : Factoring.Monotone (prefixGrowth Entry) φ) (hψm : Factoring.Monotone (prefixGrowth Entry) ψ) :
    Factoring.Certifiable computable (inferInstance : Primcodable (Record Entry)) (Claim.and φ ψ) ∧
      Factoring.Monotone (prefixGrowth Entry) (Claim.and φ ψ) :=
  ⟨Witness.Connectives.certifiable_and computable_closed hφc hψc, and_monotone hφm hψm⟩

/-- The `∨` counterpart, identical shape, through `certifiable_or`. -/
theorem or_closed_row1_comp {φ ψ : Claim Entry Context}
    (hφc : Factoring.Certifiable computable (inferInstance : Primcodable (Record Entry)) φ)
    (hψc : Factoring.Certifiable computable (inferInstance : Primcodable (Record Entry)) ψ)
    (hφm : Factoring.Monotone (prefixGrowth Entry) φ) (hψm : Factoring.Monotone (prefixGrowth Entry) ψ) :
    Factoring.Certifiable computable (inferInstance : Primcodable (Record Entry)) (Claim.or φ ψ) ∧
      Factoring.Monotone (prefixGrowth Entry) (Claim.or φ ψ) :=
  ⟨certifiable_or hφc hψc, or_monotone hφm hψm⟩

end Effective.Composition
