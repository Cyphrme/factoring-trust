import Core
import Log.ListModel

/-!
# Log.Witnesses — witness claims at the log

**Rank: structures (3), the log; the verdict side.** These are realizations:
they read the model's definitions (`Factoring.Determined`,
`Factoring.Monotone`) and exhibit values of trust owed that the log
realizes, adding no law. The determined profiles' witnesses are the
running examples of `Core.Foundation.AtTheLog`.

Claims at the log whose failures are exhibited rather than assumed, for the
undetermined profiles:

* `exists_undetermined_monotone`: given two contexts, a claim that is
  monotone and not determined, "the context is `ξ₁`", which never reads the
  record;
* `authoredAbsentClaim`: "authored by `ξ₁` and `e` is absent", neither
  determined (`authoredAbsentClaim_not_determined`, given two contexts) nor
  monotone (`authoredAbsentClaim_not_monotone`).

The determined profiles' witnesses are the foundation's running examples
(`Factoring.present`, `Factoring.absenceClaim`) and, where certifiability
fails, `Effective.NonCertifiable`'s divergence claims. That every profile is
some claim's is `Effective.Profiles.cube_realized`.

The separating pair is taken as the explicit hypothesis
`hnt : ∃ ξ ξ' : Context, ξ ≠ ξ'`, and each witness is stated afresh rather
than extracted from `Factoring.exists_undetermined_claim`'s existential,
whose bound witness is opaque and cannot be shown monotone.
-/

namespace Log.Witnesses

open Factoring

variable {Entry Context : Type}

/-- "The context is `ξ₁`", given a second context: monotone, since it never
    reads the record, and not determined. The same shape recurs, under a
    hypothesis rather than unconditionally, as the surety instance's binding
    claim (`Evidence.SuretyLite.bindingClaim`). -/
theorem exists_undetermined_monotone (hnt : ∃ ξ ξ' : Context, ξ ≠ ξ') :
    ∃ φ : Claim Entry Context, ¬ Factoring.Determined φ ∧ Factoring.Monotone (prefixGrowth Entry) φ := by
  obtain ⟨ξ₁, ξ₂, hne⟩ := hnt
  refine ⟨fun _ ξ => ξ = ξ₁, fun hdet => hne (((hdet [] ξ₁ ξ₂).mp rfl).symm), ?_⟩
  intro w w' ξ h _hext
  exact h

/-- Authored by `ξ₁`, and `e` is absent. -/
def authoredAbsentClaim (ξ₁ : Context) (e : Entry) : Claim Entry Context := fun w ξ => ξ = ξ₁ ∧ e ∉ w

/-- Not determined: at the empty record `e` is absent, so only the context
    decides the claim there. -/
theorem authoredAbsentClaim_not_determined (hnt : ∃ ξ ξ' : Context, ξ ≠ ξ') (e : Entry) :
    ∃ ξ₁ : Context, ¬ Factoring.Determined (authoredAbsentClaim ξ₁ e) := by
  obtain ⟨ξ₁, ξ₂, hne⟩ := hnt
  refine ⟨ξ₁, fun hdet => ?_⟩
  have h1 : authoredAbsentClaim ξ₁ e [] ξ₁ := ⟨rfl, by simp⟩
  have h2 := (hdet [] ξ₁ ξ₂).mp h1
  exact hne h2.1.symm

/-- Not monotone: appending `e` to the empty record refutes it. -/
theorem authoredAbsentClaim_not_monotone (ξ₁ : Context) (e : Entry) :
    ¬ Factoring.Monotone (prefixGrowth Entry) (authoredAbsentClaim ξ₁ e) := by
  intro hmono
  have h0 : authoredAbsentClaim ξ₁ e [] ξ₁ := ⟨rfl, by simp⟩
  have hext : ([] : Record Entry) ⊑ [e] := ⟨[e], by simp⟩
  exact (hmono [] [e] ξ₁ h0 hext).2 (by simp)

end Log.Witnesses
