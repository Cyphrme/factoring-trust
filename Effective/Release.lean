import Evidence.Closure
import Effective.Language
import Effective.NormalForm

/-!
# Effective.Release — a closure whose payloads are terms of the calculus

**Rank: structures (3), the computable stratum.** It reads the evidence
record (`Evidence`: `attainable_iff`, the coupling corollary
`standsOnSeeds_verifiable`) and the calculus's complete language
(`Effective.Language`), and contributes the coupling at the computable
stratum, a domain reading: a sound closing check read off the calculated
type passes only full types (`Effective.Language.owesNothing_forced`), so
standing on the seeds couples to endurance for terms, and fails for a term
that reads the context.

The evidence record (`Evidence`) reads the general results for what a set of
artifacts stands on, and the monimic calculus types claims by form
(`Log.Calculus`, completed at the computable stratum by
`Effective.Language`). This module joins them at the computable stratum,
over the log: the payloads of a closure are terms of the calculus, and the
closing check is the one the calculated type supports, `owesNothing` of the
term's type.

The instance has four artifacts. A specification is a declared seed. Lemma
L is derived from it, written by a term. A test run is derived from it,
written by a term. The release is derived from Lemma L and the test run.

* **Lemma L verifies** (`lemmaL_verifies`). When L's term is typed full, L's
  closure meets the conditions under which some evidence record brings it to
  stand on its seeds (`Evidence.attainable_iff`: no failed seed, every
  derived part well formed and passing the closing check, and an admitted
  voucher, the paper's attester, and corroborator). There, its claim is
  certifiable and monotone, so it is an enduring claim over the identity
  commitment (`Evidence.standsOnSeeds_verifiable`).
* **The release never stands** (`release_never_stands`). If the test run's
  term denotes a claim that is not determined, because its test run reads the
  context, then at no evidence record does the release's closure stand on
  its seeds. Standing on the seeds would make the test run's term owe
  nothing (`attainable_iff`), hence denote a certifiable claim
  (`Log.Calculus.full_endures`), hence a determined one.
* **The instance is inhabited** (`inhabited`): a term owing nothing exists,
  presenting "entry `e` is present", and a term reading the context exists,
  presenting "the context is `true`"; the first by the class equation
  (`Effective.Language.class_equation`), the second by the complete
  language's exact presentation
  (`Effective.Language.exact_presentation_computable`).

The library `Evidence` is Mathlib-free, so the instance lives in `Effective`,
which already imports Mathlib and may import `Evidence`. -/

open Factoring Log Log.Calculus Effective Effective.Language Evidence

namespace Effective.Release

variable {Entry : Type} [Primcodable Entry]

/-- The payloads: terms over the log's fold host, contexts `Bool`. -/
abbrev Tm (Entry : Type) [Primcodable Entry] :=
  Term (foldHost (codeLang (Entry := Entry) (X := Bool)) computable_closed)

/-- Every term is well formed. -/
def wf : Tm Entry → Bool := fun _ => true
/-- Labels are trivial. -/
def lab : Tm Entry → Unit := fun _ => ()
/-- The policy admits every voucher and corroborator. The closing check is
    `owesNothing Term.ty`. -/
def P : Policy Unit := ⟨fun _ => true, fun _ => true⟩

/-- The specification: a declared seed. -/
def spec : Node (Tm Entry) := .ground 0 true
/-- Lemma L, derived from the specification. -/
def lemmaL (tL : Tm Entry) : Node (Tm Entry) := .derived 1 tL [spec]
/-- The test run, derived from the specification. -/
def testRun (tT : Tm Entry) : Node (Tm Entry) := .derived 2 tT [spec]
/-- The release, derived from Lemma L and the test run. -/
def release (tL tT tR : Tm Entry) : Node (Tm Entry) :=
  .derived 3 tR [lemmaL tL, testRun tT]

/-- **L's closure stands on its seeds, and then is enduring.** For a
    term owing nothing, some evidence record brings Lemma L's closure to
    stand on its seeds (`attainable_iff`), and there its claim, read at any
    context, is enduring over the identity commitment
    (`standsOnSeeds_verifiable`). -/
theorem lemmaL_verifies (tL : Tm Entry) (hL : tL.ty = Profile.full) (z : Bool) :
    ∃ σ : EvidenceRecord Unit Unit,
      StandsOnSeeds wf lab (owesNothing Term.ty) P σ [lemmaL tL] ∧
      Verifiable computable (inferInstance : Primcodable (Record Entry))
        (idCommitment (Entry := Entry)).C (prefixGrowth Entry).grow
        (fun x (_ : Unit) => ∀ r ∈ [lemmaL tL], r.claim (fun u y => u.den y z) x) := by
  have hparts : parts [lemmaL tL] = [lemmaL tL, spec] := by
    simp [parts, lemmaL, spec, depclosure]
  have hatt : (∀ m ∈ parts [lemmaL tL], ∀ i, m ≠ .ground i false) ∧
      (∀ m ∈ parts [lemmaL tL], ∀ i p xs, m = .derived i p xs →
        wf p = true ∧ owesNothing Term.ty p = true) ∧
      ((∃ m ∈ parts [lemmaL tL], ∃ i p xs, m = Node.derived i p xs) →
        (∃ s, P.admittedVoucher s = true) ∧ (∃ s, P.admittedCorroborator s = true)) := by
    rw [hparts]
    refine ⟨?_, ?_, fun _ => ⟨⟨(), rfl⟩, ⟨(), rfl⟩⟩⟩
    · intro m hm i
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl <;> simp [lemmaL, spec]
    · intro m hm i p xs he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · simp only [lemmaL, Node.derived.injEq] at he
        obtain ⟨-, rfl, -⟩ := he
        exact ⟨rfl, by simp [owesNothing, hL]⟩
      · simp [spec] at he
  obtain ⟨σ, hσ⟩ := (attainable_iff wf lab (owesNothing Term.ty) P [lemmaL tL]).mpr hatt
  refine ⟨σ, hσ, ?_⟩
  exact standsOnSeeds_verifiable computable_closed wf lab Connectives.computable_decOr
    NormalForm.prefix_graph_certifiable idCommitment.C idCommitment_C_computable
    computable_dec_eq idCommitment.cohesive P σ hσ
    ⟨lemmaL tL, by rw [hparts]; simp, 1, tL, [spec], rfl⟩ z

/-- **The release's closure stands on its seeds at no evidence record.** Its
    test run's term reads the context. Standing on the seeds would make that
    term owe nothing (`attainable_iff`), hence denote a certifiable claim
    (`full_endures`), hence a determined one. -/
theorem release_never_stands (tL tT tR : Tm Entry) (hT : ¬ Determined tT.den)
    (σ : EvidenceRecord Unit Unit) :
    ¬ StandsOnSeeds wf lab (owesNothing Term.ty) P σ [release tL tT tR] := by
  intro h
  have hchk := ((attainable_iff wf lab (owesNothing Term.ty) P _).mp ⟨σ, h⟩).2.1
  have hmem : testRun tT ∈ parts [release tL tT tR] := by
    simp [parts, release, testRun, depclosure]
  have hfull : tT.ty = Profile.full := by
    simpa [owesNothing] using (hchk _ hmem 2 tT [spec] rfl).2
  exact hT (full_endures computable_closed Connectives.computable_decOr
    NormalForm.prefix_graph_certifiable tT hfull).1.determined

/-- **The instance is inhabited.** A term owing nothing exists, presenting
    "entry `e` is present", and a term reading the context exists,
    presenting "the context is `true`". -/
theorem inhabited (e : Entry) :
    (∃ tL : Tm Entry, tL.ty = Profile.full ∧ tL.den = present Bool e) ∧
      (∃ tT : Tm Entry, tT.den = (fun _ ξ => ξ = true) ∧ ¬ Determined tT.den) := by
  refine ⟨?_, ?_⟩
  · exact (class_equation (present Bool e)).mpr ⟨present_certifiable Bool e, present_monotone e⟩
  · obtain ⟨t, hden, -⟩ := exact_presentation_computable (Entry := Entry) (X := Bool)
      (fun _ ξ => ξ = true)
    refine ⟨t, hden, fun hd => ?_⟩
    rw [hden] at hd
    simpa using (hd [] true false).mp rfl

end Effective.Release
