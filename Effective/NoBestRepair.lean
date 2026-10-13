import Effective.Connectives
import Effective.NonCertifiable

/-!
# Effective.NoBestRepair — certifiability has no best repair

**Rank: structures (3), the computable stratum.** It reads the maps' exits
(`Core.Maps.Exits`, the best repairs of the other two conditions) and the
characterization's certifiability condition, and contributes an independent
theorem about the stratum: certifiability, the one condition that depends on
the verifier's power, has no best exit there. The role of
`iInter_member_not_certifiable` is the contrast with monotonicity, which is
closed under every intersection.

Determination and monotonicity each have a best repair from either side
(`Factoring.det_above`, `det_below`, `mono_above`, `mono_below`). At the
computable stratum certifiability has neither: over any encodable record
type, a claim that is not certifiable has no least certifiable claim above
it (`no_least_above`) and no greatest one below it (`no_greatest_below`).
The argument uses only finite modification: removing or adding one record
keeps a claim certifiable (`ne_certifiable`, `point_certifiable`), and any
certifiable claim above (below) can be so tightened toward the claim, which
it differs from somewhere. Read at records paired with contexts, the two
theorems say the same of certifiability given the context
(`no_least_above_given`, `no_greatest_below_given`).

## Certifiable claims are not closed under countable intersection

Monotone claims are closed under every intersection; certifiable claims are
not closed even under countable ones. Over an alphabet that names programs,
the `c`-th member (`member`) says "if the record is the one entry naming
program `c`, that program diverges". Each member is certifiable
(`member_certifiable`): classically it is either the true claim or "the
record is not this one" (`ne_certifiable`), both decidable. Their
intersection is not (`iInter_member_not_certifiable`): on one-entry records
it is divergence, the complement of the halting set.
-/

namespace Effective.NoBestRepair

open Factoring Effective

variable {R : Type} [Primcodable R]

/-- "The record is `x`" is certifiable at the computable stratum. -/
theorem point_certifiable (x : R) :
    Certifiable computable (inferInstance : Primcodable R) (fun (w : R) (_ : Unit) => w = x) :=
  ⟨Unit, inferInstance, fun w _ => w = x,
    (Primrec.eq.comp Primrec.fst (Primrec.const x)).computablePred,
    fun _ _ => ⟨fun h => ⟨(), h⟩, fun ⟨_, h⟩ => h⟩⟩

/-- "The record is not `x`" is certifiable at the computable stratum. -/
theorem ne_certifiable (x : R) :
    Certifiable computable (inferInstance : Primcodable R) (fun (w : R) (_ : Unit) => w ≠ x) :=
  ⟨Unit, inferInstance, fun w _ => w ≠ x,
    (Primrec.eq.comp Primrec.fst (Primrec.const x)).computablePred.not,
    fun _ _ => ⟨fun h => ⟨(), h⟩, fun ⟨_, h⟩ => h⟩⟩

/-- **No least certifiable claim above**, at the computable stratum over any
    encodable record type: a certifiable claim above a non-certifiable one
    holds at some record where the claim fails, and removing that record
    leaves a smaller certifiable claim still above it. -/
theorem no_least_above {φ : R → Unit → Prop}
    (hφ : ¬ Certifiable computable (inferInstance : Primcodable R) φ) :
    ¬ ∃ ψ : R → Unit → Prop, Certifiable computable (inferInstance : Primcodable R) ψ ∧
      (∀ w, φ w () → ψ w ()) ∧
      ∀ χ : R → Unit → Prop, Certifiable computable (inferInstance : Primcodable R) χ →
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
  have hχ := certifiable_and computable_closed hψ (ne_certifiable x)
  have := hleast _ hχ (fun w h => ⟨hle w h, fun he => hnx (he ▸ h)⟩) x hx
  exact this.2 rfl

/-- **No greatest certifiable claim below**, at the computable stratum over
    any encodable record type: a certifiable claim below a non-certifiable
    one misses some record where the claim holds, and adding that record
    gives a larger certifiable claim still below it. -/
theorem no_greatest_below {φ : R → Unit → Prop}
    (hφ : ¬ Certifiable computable (inferInstance : Primcodable R) φ) :
    ¬ ∃ ψ : R → Unit → Prop, Certifiable computable (inferInstance : Primcodable R) ψ ∧
      (∀ w, ψ w () → φ w ()) ∧
      ∀ χ : R → Unit → Prop, Certifiable computable (inferInstance : Primcodable R) χ →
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
  have hχ := Effective.Connectives.certifiable_or hψ (point_certifiable x)
  have := hgreatest _ hχ (fun w h => h.elim (hle w) (fun he => he ▸ hx)) x (Or.inr rfl)
  exact hnx this

/-! ## Given the context

Certifiability given the context is, by definition, certifiability over
records paired with contexts (`Factoring.CertifiableGiven`). -/

section Given

variable {Entry Context : Type} [Primcodable Entry] [Primcodable Context]

/-- **No least claim certifiable given the context above** one that is not:
    `no_least_above` at `Record Entry × Context`. -/
theorem no_least_above_given {φ : Claim Entry Context}
    (hφ : ¬ CertifiableGiven computable inferInstance (inferInstance : Primcodable Context) φ) :
    ¬ ∃ ψ : Claim Entry Context,
      CertifiableGiven computable inferInstance (inferInstance : Primcodable Context) ψ ∧
      (∀ w ξ, φ w ξ → ψ w ξ) ∧
      ∀ χ : Claim Entry Context,
        CertifiableGiven computable inferInstance (inferInstance : Primcodable Context) χ →
        (∀ w ξ, φ w ξ → χ w ξ) → ∀ w ξ, ψ w ξ → χ w ξ := by
  rintro ⟨ψ, hψ, hle, hleast⟩
  exact no_least_above (R := Record Entry × Context) hφ
    ⟨fun p _ => ψ p.1 p.2, hψ, fun p h => hle p.1 p.2 h,
      fun χ hχ hχle p hp => hleast (fun w ξ => χ (w, ξ) ()) hχ (fun w ξ h => hχle (w, ξ) h)
        p.1 p.2 hp⟩

/-- **No greatest claim certifiable given the context below** one that is
    not: `no_greatest_below` at `Record Entry × Context`. -/
theorem no_greatest_below_given {φ : Claim Entry Context}
    (hφ : ¬ CertifiableGiven computable inferInstance (inferInstance : Primcodable Context) φ) :
    ¬ ∃ ψ : Claim Entry Context,
      CertifiableGiven computable inferInstance (inferInstance : Primcodable Context) ψ ∧
      (∀ w ξ, ψ w ξ → φ w ξ) ∧
      ∀ χ : Claim Entry Context,
        CertifiableGiven computable inferInstance (inferInstance : Primcodable Context) χ →
        (∀ w ξ, χ w ξ → φ w ξ) → ∀ w ξ, χ w ξ → ψ w ξ := by
  rintro ⟨ψ, hψ, hle, hgreatest⟩
  exact no_greatest_below (R := Record Entry × Context) hφ
    ⟨fun p _ => ψ p.1 p.2, hψ, fun p h => hle p.1 p.2 h,
      fun χ hχ hχle p hp => hgreatest (fun w ξ => χ (w, ξ) ()) hχ (fun w ξ h => hχle (w, ξ) h)
        p.1 p.2 hp⟩

end Given

/-! ## Certifiable claims are not closed under countable intersection -/

section Intersection

open Effective.NonCertifiable

variable {Entry : Type} [Denumerable Entry]

/-- The `c`-th member: if the record is the one entry naming program `c`,
    that program diverges. -/
def member (c : Nat.Partrec.Code) : Claim Entry Unit :=
  fun w _ => w = [codeEntry c] → Diverges (codeEntry (Entry := Entry) c)

/-- Every member is certifiable: it is the true claim when the program
    diverges, and "the record is not this one" when it halts. -/
theorem member_certifiable (c : Nat.Partrec.Code) :
    Certifiable computable (inferInstance : Primcodable (Record Entry)) (member (Entry := Entry) c) := by
  by_cases hd : Diverges (codeEntry (Entry := Entry) c)
  · exact ⟨Unit, inferInstance, fun _ _ => True,
      ComputablePred.computable_iff.2 ⟨fun _ => true, Computable.const _, by funext; simp⟩,
      fun _ _ => ⟨fun _ => ⟨(), trivial⟩, fun _ _ => hd⟩⟩
  · obtain ⟨W, eW, Chk, hChk, hiff⟩ :=
      ne_certifiable (R := Record Entry) [codeEntry c]
    exact ⟨W, eW, Chk, hChk, fun w ξ =>
      ⟨fun h => (hiff w ξ).1 fun he => hd (h he), fun h he => absurd he ((hiff w ξ).2 h)⟩⟩

/-- **The intersection of the members is not certifiable**: on one-entry
    records it is divergence, the complement of the halting set. -/
theorem iInter_member_not_certifiable :
    ¬ Certifiable computable (inferInstance : Primcodable (Record Entry))
      (fun w ξ => ∀ c, member (Entry := Entry) c w ξ) := by
  intro h
  refine ComputablePred.halting_problem_not_re 0 ?_
  refine REPred.of_eq (rePred_comp (certifiable_rePred h ()) singletonRecord_computable)
    fun c => ?_
  have hinj : ∀ c c' : Nat.Partrec.Code, codeEntry (Entry := Entry) c = codeEntry c' → c = c' :=
    fun c c' he => by
      have := congrArg (entryCode (Entry := Entry)) he
      rwa [entryCode_codeEntry, entryCode_codeEntry] at this
  constructor
  · intro hall
    have := hall c rfl
    simpa [Diverges, entryCode_codeEntry] using this
  · intro hdiv c' he
    have : c = c' := hinj _ _ (List.cons.inj he).1
    subst this
    simpa [Diverges, entryCode_codeEntry] using hdiv

end Intersection

end Effective.NoBestRepair
