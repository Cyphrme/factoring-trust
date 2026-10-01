import Effective.Connectives

/-!
# Effective.NoBestRepair — certifiability has no best repair

Determination and monotonicity each have a best repair from either side
(`Factoring.det_above`, `det_below`, `mono_above`, `mono_below`). At the
computable stratum certifiability has neither: a claim that is not
certifiable has no least certifiable claim above it (`no_least_above`) and
no greatest one below it (`no_greatest_below`). The argument uses only
finite modification: removing or adding one record keeps a claim
certifiable (`ne_certifiable`, `point_certifiable`), and any certifiable
claim above (below) can be so tightened toward the claim, which it differs
from somewhere.
-/

namespace Effective.NoBestRepair

open Factoring Effective

variable {Entry : Type} [Primcodable Entry]

/-- "The record is `x`" is certifiable at the computable stratum. -/
theorem point_certifiable (x : Record Entry) :
    Certifiable computable (inferInstance : Primcodable (Record Entry))
      (fun (w : Record Entry) (_ : Unit) => w = x) :=
  ⟨Unit, inferInstance, fun w _ => w = x,
    (Primrec.eq.comp Primrec.fst (Primrec.const x)).computablePred,
    fun _ _ => ⟨fun h => ⟨(), h⟩, fun ⟨_, h⟩ => h⟩⟩

/-- "The record is not `x`" is certifiable at the computable stratum. -/
theorem ne_certifiable (x : Record Entry) :
    Certifiable computable (inferInstance : Primcodable (Record Entry))
      (fun (w : Record Entry) (_ : Unit) => w ≠ x) :=
  ⟨Unit, inferInstance, fun w _ => w ≠ x,
    (Primrec.eq.comp Primrec.fst (Primrec.const x)).computablePred.not,
    fun _ _ => ⟨fun h => ⟨(), h⟩, fun ⟨_, h⟩ => h⟩⟩

/-- **No least certifiable claim above**, at the computable stratum: a
    certifiable claim above a non-certifiable one holds at some record where
    the claim fails, and removing that record leaves a smaller certifiable
    claim still above it. -/
theorem no_least_above {φ : Claim Entry Unit}
    (hφ : ¬ Certifiable computable (inferInstance : Primcodable (Record Entry)) φ) :
    ¬ ∃ ψ : Claim Entry Unit, Certifiable computable (inferInstance : Primcodable (Record Entry)) ψ ∧
      (∀ w, φ w () → ψ w ()) ∧
      ∀ χ : Claim Entry Unit, Certifiable computable (inferInstance : Primcodable (Record Entry)) χ →
        (∀ w, φ w () → χ w ()) → ∀ w, ψ w () → χ w () := by
  rintro ⟨ψ, hψ, hle, hleast⟩
  have : ∃ x, ψ x () ∧ ¬ φ x () := by
    by_contra hno
    push Not at hno
    exact hφ (by
      obtain ⟨W, eW, Chk, hChk, hiff⟩ := hψ
      exact ⟨W, eW, Chk, hChk, fun w ξ => by
        cases ξ; exact ⟨fun h => (hiff w ()).1 (hle w h),
          fun h => hno w ((hiff w ()).2 h)⟩⟩)
  obtain ⟨x, hx, hnx⟩ := this
  have hχ := certifiable_and computable_closed hψ (ne_certifiable (Entry := Entry) x)
  have := hleast _ hχ (fun w h => ⟨hle w h, fun he => hnx (he ▸ h)⟩) x hx
  exact this.2 rfl

/-- **No greatest certifiable claim below**, at the computable stratum: a
    certifiable claim below a non-certifiable one misses some record where
    the claim holds, and adding that record gives a larger certifiable claim
    still below it. -/
theorem no_greatest_below {φ : Claim Entry Unit}
    (hφ : ¬ Certifiable computable (inferInstance : Primcodable (Record Entry)) φ) :
    ¬ ∃ ψ : Claim Entry Unit, Certifiable computable (inferInstance : Primcodable (Record Entry)) ψ ∧
      (∀ w, ψ w () → φ w ()) ∧
      ∀ χ : Claim Entry Unit, Certifiable computable (inferInstance : Primcodable (Record Entry)) χ →
        (∀ w, χ w () → φ w ()) → ∀ w, χ w () → ψ w () := by
  rintro ⟨ψ, hψ, hle, hgreatest⟩
  have : ∃ x, φ x () ∧ ¬ ψ x () := by
    by_contra hno
    push Not at hno
    exact hφ (by
      obtain ⟨W, eW, Chk, hChk, hiff⟩ := hψ
      exact ⟨W, eW, Chk, hChk, fun w ξ => by
        cases ξ; exact ⟨fun h => (hiff w ()).1 (hno w h),
          fun h => hle w ((hiff w ()).2 h)⟩⟩)
  obtain ⟨x, hx, hnx⟩ := this
  have hχ := Effective.Connectives.certifiable_or hψ (point_certifiable (Entry := Entry) x)
  have := hgreatest _ hχ (fun w h => h.elim (hle w) (fun he => he ▸ hx)) x (Or.inr rfl)
  exact hnx this

end Effective.NoBestRepair
