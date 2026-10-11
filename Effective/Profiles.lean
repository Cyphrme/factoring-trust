import Effective.Connectives
import Effective.NonCertifiable
import Mathlib.Data.Finite.Prod
import Mathlib.Tactic.DeriveFintype

/-!
# Effective.Profiles — the cube of profiles, realized at the computable stratum

A claim's profile is three bits: determined, certifiable given the context,
monotone (`Factoring.Profile`). Part 3 states the connective rule over it,
sound at every stratum (`Factoring.Profile.Holds.and`, `Profile.Holds.or`, `Profile.Holds.not`).
This module takes the cube to the computable stratum and shows that it is
the right index: every one of its eight points occurs, the rule cannot be
improved, and no rule from the parts' profiles is exact.

## What this part forces, and what it takes as given

Nothing here is a new component of the model. The part takes the computable
stratum as the setting's value, an alphabet that can name programs
(`Denumerable Entry`) and two contexts, and reads part 4's statements there.
What it adds is the image of the representation. All eight profiles occur
(`cube_realized`; at the contexts `Bool × Bool`, `cube_realized_pair`), so
the verdict vectors are exactly the local vectors (`completeness`) and none
of the three conditions can be dropped. With
part 4's faithfulness (`Factoring.verdicts_iff_profile`) the profile, whose
complement is the trust owed, is a minimal sufficient statistic of
verification (`profile_minimal_sufficient`), and the lines of the
representation theorem (`non_crossing`) are the complete theory of a
claim's verdicts (`verdicts_complete`).

## Certifiability is derived

Certifiability over the record alone is not a fourth coordinate. At the
computable stratum it is determination and certifiability given the context
(`cert_iff_det_given`, part 3's `Factoring.certifiable_iff_det_given_at` at
`computable_closed`). So the image of the cube under
`(d, g, m) ↦ (d, d ∧ g, m)` is exactly the six triples of determination,
certifiability and monotonicity a claim can have, those whose certifiability
bit implies its determination bit (`conditions_realized_iff`).

## Eight base claims

Each profile has a base claim over the alphabet and `Bool` (`baseClaim`). The
four determined ones read the record alone: some entry names a program that
halts (`haltClaim`, everything); the record is empty (not monotone); some
entry names a program that diverges (not certifiable); every entry does
(neither). Certifiability failures come from the halting problem
(`Effective.NonCertifiable`). The four undetermined ones are the determined
ones conjoined with "the context is `true`" (`onTrue`), which keeps the other
two bits.

## The verdict patterns

A claim's verdict pattern is the live pattern of its profile
(`Factoring.verdictVector_eq_live`), and a profile is read off its live
pattern at the three single-condition settings (`Factoring.localVector_iff`),
so a claim's eight verdicts and its profile determine each other
(`Factoring.verdicts_iff_profile`). Every live pattern is some claim's
(`cube_realized`), so the patterns are exactly the local vectors
(`completeness`), and a Boolean statement about the patterns holds of every
claim exactly when it holds of every profile (`verdicts_complete`). Each
single-failure profile occurs (`owedBits_only`, through `owedBits`, a
claim's trust owed as bits on `Factor`); that is the hypothesis of
`Core.Owed.NonCrossing`'s rank theorems (`no_two_cover`,
`three_cover_unique`), met here. Read at the settings, the same claims show
that each parameter moves a verdict: the claim owing only `k` verifies at
the trivial setting and fails once only `k`'s parameter changes
(`each_parameter_moves`).

## The rule is optimal, and no rule is exact

Over the alphabet `ℕ ⊕ ℕ` and the context `Bool × Bool`, two base claims on
independent halves (`Effective.Connectives.join`) compose bit by bit, once
each part is satisfiable for `∧` and falsifiable for `∨`. So for every pair
of profiles there are parts with exactly those profiles whose compound has
exactly the meet (`and_optimal`, `or_optimal`), and for every profile a claim
whose negation has exactly `Profile.neg` of it (`not_optimal`); any rule
sound on every claim reports no bit these do not (`sound_rules_below`).
Every profile above the meet occurs too: the profiles of `φ ∧ ψ`, and of
`φ ∨ ψ`, for parts of exact profiles `a` and `b` are exactly those at least
`a ⊓ b` (`and_realized_iff`, `or_realized_iff`), the parts built on three
regions of records keyed by the first entry. The images of ◆ and `¬` are
exact too (`once_realized_iff`, `not_realized_iff`): ◆ of a monotone claim
is itself, and a claim monotone with a monotone negation reads the context
alone.
No rule from the parts' profiles is exact (`no_exact_profile_rule`): "the context is
`true`" and its negation share a profile, yet conjoined with the first they
differ in determination. The same holds of the three conditions with
certifiability over the record, at every stratum and context
(`Factoring.no_exact_rule`), and negation is exact once the summary carries
its negation's two bits (`Factoring.exact_not_rule`).
-/

namespace Effective.Profiles

universe u

open Factoring Effective Effective.NonCertifiable Nat.Partrec Log
open Effective.Connectives (certifiable_or certifiable_comp certifiable_of_computablePred join left right place
  left_append left_inl left_inr right_append right_inl right_inr left_computable right_computable
  place_left_computable place_right_computable join_and_bits join_or_bits)

/-! ## Certifiability is determination and certifiability given the context -/

/-- **Certifiable from the record is determination together with
    certifiability given the context, at the computable stratum**: part 3's
    `Factoring.certifiable_iff_det_given_at` at `computable_closed`. -/
theorem cert_iff_det_given {R X : Type} [Primcodable R] [Primcodable X]
    {φ : R → X → Prop} :
    Certifiable computable (inferInstance : Primcodable R) φ ↔
      Determined φ ∧ CertifiableGiven computable inferInstance (inferInstance : Primcodable X) φ :=
  certifiable_iff_det_given_at computable_closed inferInstance

/-! ## The profile relations at the log -/

section Relations

variable {E C : Type} [Primcodable E] [Primcodable C]

/-- Every bit `p` sets holds of `φ`, at the computable stratum over the log. -/
abbrev Holds (p : Profile) (φ : Claim E C) : Prop :=
  Profile.Holds (S := computable) inferInstance inferInstance (prefixGrowth E) p φ

/-- `p` is `φ`'s profile, at the computable stratum over the log. -/
abbrev Exact (p : Profile) (φ : Claim E C) : Prop :=
  Profile.Exact (S := computable) inferInstance inferInstance (prefixGrowth E) p φ

/-- A profile that holds of a claim sets no bit its exact profile does not. -/
theorem Holds.le_of_exact {p q : Profile} {φ : Claim E C} (h : Holds p φ) (he : Exact q φ) :
    p.le q :=
  ⟨fun hc => he.1.mp (h.1 hc), fun hc => he.2.1.mp (h.2.1 hc), fun hc => he.2.2.mp (h.2.2 hc)⟩

/-- A claim has one exact profile. -/
theorem Exact.unique {p q : Profile} {φ : Claim E C} (hp : Exact p φ) (hq : Exact q φ) :
    p = q := by
  obtain ⟨d, g, m⟩ := p
  obtain ⟨d', g', m'⟩ := q
  have h1 := Bool.eq_iff_iff.mpr (hp.1.symm.trans hq.1)
  have h2 := Bool.eq_iff_iff.mpr (hp.2.1.symm.trans hq.2.1)
  have h3 := Bool.eq_iff_iff.mpr (hp.2.2.symm.trans hq.2.2)
  simp_all

/-- A predicate decidable on the record and the context together is
    certifiable given the context. -/
theorem given_of_computablePred {ψ : Record E × C → Prop} (h : ComputablePred ψ) :
    CertifiableGiven computable inferInstance (inferInstance : Primcodable C)
      (fun w ξ => ψ (w, ξ)) :=
  ⟨Unit, inferInstance, fun p _ => ψ p, ComputablePred.comp h Computable.fst,
    fun _ _ => ⟨fun h => ⟨(), h⟩, fun ⟨_, h⟩ => h⟩⟩

end Relations

/-! ## The base claims -/

section Base

variable {Entry : Type} [Denumerable Entry]

/-- Some entry of the record names a program that halts on input `0`. Its
    negation is `Effective.NonCertifiable.unsettledClaim`, which is not
    certifiable. -/
def haltClaim (Context : Type) : Claim Entry Context :=
  fun w _ => ∃ e ∈ w, (Code.eval (entryCode e) 0).Dom

/-- `haltClaim` is recursively enumerable: a certificate is a step count
    within which some entry's program halts (`Code.evaln`, primitive
    recursive). -/
theorem haltClaim_certifiable (Context : Type) :
    Certifiable computable (inferInstance : Primcodable (Record Entry)) (haltClaim Context) := by
  refine ⟨ℕ, inferInstance, fun w k => ∃ e ∈ w, (Code.evaln k (entryCode e) 0).isSome = true,
    ?_, fun w _ => ?_⟩
  · have hcode : Primrec (entryCode : Entry → Code) :=
      (Primrec.ofNat Code).comp Primrec.encode
    have hf : Primrec (fun p : Entry × ℕ => (Code.evaln p.2 (entryCode p.1) 0).isSome) :=
      Primrec.option_isSome.comp (Code.primrec_evaln.comp
        (Primrec.pair (Primrec.pair Primrec.snd (hcode.comp Primrec.fst)) (Primrec.const 0)))
    have hR : PrimrecRel (fun (e : Entry) (k : ℕ) => (Code.evaln k (entryCode e) 0).isSome = true) :=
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

omit [Denumerable Entry] in
/-- "The record is empty" is computably certifiable. -/
theorem emptyClaim_certifiable [Primcodable Entry] (Context : Type) :
    Certifiable computable (inferInstance : Primcodable (Record Entry)) (emptyClaim Entry Context) :=
  certifiable_of_computablePred
    (PrimrecPred.computablePred (PrimrecRel.comp Primrec.eq Primrec.id (Primrec.const [])))

/-- Some entry diverges: otherwise `stuckClaim` would be constantly false, and
    so certifiable. -/
theorem exists_diverges : ∃ e : Entry, Diverges e := by
  refine Classical.byContradiction fun hne =>
    stuckClaim_not_certifiable (Entry := Entry) Bool ?_
  refine certifiable_congr (ψ := fun _ (_ : Bool) => False) (fun w _ => ?_)
    (certifiable_of_computablePred (ComputablePred.computable_iff.mpr
      ⟨fun _ => false, Computable.const false, by funext; simp⟩))
  exact ⟨fun ⟨e, _, he⟩ => hne ⟨e, he⟩, False.elim⟩

/-- The determined base claim with the given certifiability and monotonicity
    bits. -/
def detClaim : Bool → Bool → Claim Entry Bool
  | true, true => haltClaim Bool
  | true, false => emptyClaim Entry Bool
  | false, true => stuckClaim Bool
  | false, false => unsettledClaim Bool

/-- **The determined base claim has exactly its profile.** The claim
    `detClaim g m` is determined, and its certifiability and monotonicity
    bits are `g` and `m`: each of the four determined claims (the halting
    claim, the empty claim, the stuck claim and the unsettled claim) fails
    exactly the conditions its profile says. -/
theorem detClaim_exact (g m : Bool) : Exact ⟨true, g, m⟩ (detClaim (Entry := Entry) g m) := by
  have hcg : ∀ {φ : Claim Entry Bool}, Determined φ →
      (CertifiableGiven computable inferInstance (inferInstance : Primcodable Bool) φ ↔
        Certifiable computable (inferInstance : Primcodable (Record Entry)) φ) :=
    fun hd => ⟨fun h => cert_iff_det_given.mpr ⟨hd, h⟩, fun h => (cert_iff_det_given.mp h).2⟩
  cases g <;> cases m
  · have hd := unsettledClaim_determined (Entry := Entry) Bool
    exact ⟨iff_of_true hd rfl, (hcg hd).trans (iff_of_false (unsettledClaim_not_certifiable Bool)
      Bool.false_ne_true), iff_of_false (unsettledClaim_not_monotone (Context := Bool)) Bool.false_ne_true⟩
  · have hd := stuckClaim_determined (Entry := Entry) Bool
    exact ⟨iff_of_true hd rfl, (hcg hd).trans (iff_of_false (stuckClaim_not_certifiable Bool)
      Bool.false_ne_true), iff_of_true (stuckClaim_monotone Bool) rfl⟩
  · have hd : Determined (emptyClaim Entry Bool) := fun _ _ _ => Iff.rfl
    exact ⟨iff_of_true hd rfl, (hcg hd).trans (iff_of_true (emptyClaim_certifiable Bool) rfl),
      iff_of_false (emptyClaim_not_monotone (Context := Bool) (Denumerable.ofNat Entry 0))
        Bool.false_ne_true⟩
  · have hd : Determined (haltClaim (Entry := Entry) Bool) := fun _ _ _ => Iff.rfl
    refine ⟨iff_of_true hd rfl, (hcg hd).trans (iff_of_true (haltClaim_certifiable Bool) rfl),
      iff_of_true ?_ rfl⟩
    rintro w _ ξ ⟨e, he, hd⟩ ⟨u, rfl⟩
    exact ⟨e, List.mem_append_left u he, hd⟩

theorem detClaim_sat (g m : Bool) : ∃ w ξ, detClaim (Entry := Entry) g m w ξ := by
  cases g <;> cases m
  · exact ⟨[], true, fun _ h => nomatch h⟩
  · obtain ⟨e, he⟩ := exists_diverges (Entry := Entry)
    exact ⟨[e], true, e, List.mem_singleton_self _, he⟩
  · exact ⟨[], true, rfl⟩
  · exact ⟨[codeEntry Code.zero], true, _, List.mem_singleton_self _,
      Classical.byContradiction not_diverges_settledEntry⟩

theorem detClaim_fals (g m : Bool) : ∃ w ξ, ¬ detClaim (Entry := Entry) g m w ξ := by
  cases g <;> cases m
  · exact ⟨[codeEntry Code.zero], true,
      fun h => not_diverges_settledEntry (h _ (List.mem_singleton_self _))⟩
  · exact ⟨[], true, fun ⟨_, h, _⟩ => nomatch h⟩
  · exact ⟨[Denumerable.ofNat Entry 0], true, List.cons_ne_nil _ _⟩
  · exact ⟨[], true, fun ⟨_, h, _⟩ => nomatch h⟩

/-- The context is `true`, and `B` holds. -/
def onTrue (B : Claim Entry Bool) : Claim Entry Bool := fun w ξ => ξ = true ∧ B w ξ

/-- Conjoining a determined, satisfiable claim with "the context is `true`"
    loses determination and keeps the other two bits. -/
theorem onTrue_exact {B : Claim Entry Bool} {g m : Bool} (hB : Exact ⟨true, g, m⟩ B)
    (hs : ∃ w ξ, B w ξ) : Exact ⟨false, g, m⟩ (onTrue B) := by
  obtain ⟨w₀, ξ₀, h₀⟩ := hs
  have hd : Determined B := hB.1.mpr rfl
  have hiso : CertifiableGiven computable inferInstance (inferInstance : Primcodable Bool)
      (onTrue B) ↔ CertifiableGiven computable inferInstance (inferInstance : Primcodable Bool) B := by
    constructor
    · intro h
      have hp := certifiable_comp (R := Record Entry × Bool) (R' := Record Entry × Bool)
        (φ := fun p (_ : Unit) => onTrue B p.1 p.2)
        (f := fun p => (p.1, true)) (Computable.pair Computable.fst (Computable.const true)) id h
      exact certifiable_congr (fun p _ =>
        ⟨fun hb => ⟨rfl, (hd p.1 p.2 true).mp hb⟩, fun hb => (hd p.1 p.2 true).mpr hb.2⟩) hp
    · intro h
      have hT := given_of_computablePred (E := Entry) (C := Bool) (ψ := fun p => p.2 = true)
        (PrimrecPred.computablePred (PrimrecRel.comp Primrec.eq Primrec.snd (Primrec.const true)))
      exact certifiable_and computable_closed hT h
  have hmono : Monotone (prefixGrowth Entry) (onTrue B) ↔ Monotone (prefixGrowth Entry) B :=
    ⟨fun h w w' ξ hb hx => (hd w' true ξ).mp (h w w' true ⟨rfl, (hd w ξ true).mp hb⟩ hx).2,
      fun h w w' ξ hb hx => ⟨hb.1, h w w' ξ hb.2 hx⟩⟩
  refine ⟨⟨fun h => ?_, fun h => nomatch h⟩, hiso.trans hB.2.1, hmono.trans hB.2.2⟩
  have := (h w₀ true false).mp ⟨rfl, (hd w₀ ξ₀ true).mp h₀⟩
  exact absurd this.1 Bool.false_ne_true

/-- The base claim of each profile. -/
def baseClaim (p : Profile) : Claim Entry Bool :=
  if p.det then detClaim p.given p.mono else onTrue (detClaim p.given p.mono)

theorem baseClaim_exact (p : Profile) : Exact p (baseClaim (Entry := Entry) p) := by
  obtain ⟨d, g, m⟩ := p
  cases d
  · exact onTrue_exact (detClaim_exact g m) (detClaim_sat g m)
  · exact detClaim_exact g m

theorem baseClaim_sat (p : Profile) : ∃ w ξ, baseClaim (Entry := Entry) p w ξ := by
  obtain ⟨d, g, m⟩ := p
  obtain ⟨w, ξ, h⟩ := detClaim_sat (Entry := Entry) g m
  cases d
  · exact ⟨w, true, rfl, ((detClaim_exact g m).1.mpr rfl w ξ true).mp h⟩
  · exact ⟨w, ξ, h⟩

theorem baseClaim_fals (p : Profile) : ∃ w ξ, ¬ baseClaim (Entry := Entry) p w ξ := by
  obtain ⟨d, g, m⟩ := p
  cases d
  · exact ⟨[], false, fun h => Bool.false_ne_true h.1⟩
  · exact detClaim_fals g m

/-- **All eight profiles are realized**, at the computable stratum, over any
    alphabet that can name programs and the contexts `Bool`: the three
    conditions vary independently, so the cube is free. -/
theorem cube_realized (p : Profile) : ∃ φ : Claim Entry Bool, Exact p φ :=
  ⟨_, baseClaim_exact p⟩

/-- **All eight profiles are realized at the contexts `Bool × Bool`**, at
    the computable stratum over any alphabet that can name programs: the
    cube is free at the context type the typing is forced at
    (`Effective.Language.typing_least`). A base claim over `Bool` read at
    the first context has the profile it had, since a second context the
    claim never reads neither makes it undetermined nor changes what a
    checker or growth sees. -/
theorem cube_realized_pair (p : Profile) :
    ∃ φ : Claim Entry (Bool × Bool), Exact p φ := by
  sorry

/-- **The rule for once is best at every input, at the computable
    stratum**, at the contexts `Bool × Bool`. Any rule sound for the once
    operator there reports at most `⟨d, g, true⟩` on input `⟨d, g, m⟩`, for
    every input: the monotone face is full there (`cube_realized_pair`), so
    `Factoring.once_rule_best`'s side condition always holds over the log. -/
theorem once_rule_best_computable (r : Profile → Profile)
    (hr : ∀ (p : Profile) (φ : Claim Entry (Bool × Bool)), Holds p φ →
      Holds (r p) (Factoring.once (prefixGrowth Entry) φ))
    (p : Profile) : (r p).le ⟨p.det, p.given, true⟩ :=
  let ⟨φ, hex⟩ := cube_realized_pair (Entry := Entry) ⟨p.det, p.given, true⟩
  Factoring.once_rule_best r hr p φ (hex.2.2.mpr rfl) hex

/-- **The six triples of determination, certifiability and monotonicity are
    the cube's image.** A triple is some claim's exactly when its
    certifiability bit implies its determination bit: the image of the cube
    under `(d, g, m) ↦ (d, d ∧ g, m)` (`cert_iff_det_given`). -/
theorem conditions_realized_iff (d c m : Bool) :
    (∃ φ : Claim Entry Bool, (Determined φ ↔ d = true) ∧
      (Certifiable computable (inferInstance : Primcodable (Record Entry)) φ ↔ c = true) ∧
        (Monotone (prefixGrowth Entry) φ ↔ m = true)) ↔ (c = true → d = true) := by
  refine ⟨fun ⟨φ, hd, hc, _⟩ h => hd.mp (hc.mpr h).determined, fun h => ?_⟩
  obtain ⟨φ, hd, hg, hm⟩ := cube_realized (Entry := Entry) ⟨d, c, m⟩
  refine ⟨φ, hd, ?_, hm⟩
  rw [cert_iff_det_given, hd, hg]
  cases c <;> cases d <;> simp_all

end Base

/-! ## The profile is a minimal sufficient statistic of verification -/

section Statistic

variable {Entry : Type} [Denumerable Entry]

/-- **The profile is a minimal sufficient statistic of verification**, at the
    computable stratum, over the log with the identity commitment. Sufficient
    and recoverable: two claims receive the same verdict at all eight
    settings exactly when they have the same profile
    (`Factoring.verdicts_iff_profile`). Minimal: its three coordinates vary
    independently, every profile being some claim's (`cube_realized`). -/
theorem profile_minimal_sufficient :
    (∀ φ ψ : Claim Entry Bool,
      ((Verifiable computable inferInstance (idCommitment (Entry := Entry)).C
            (prefixGrowth Entry).grow φ ↔
          Verifiable computable inferInstance idCommitment.C (prefixGrowth Entry).grow ψ) ∧
        (Verifiable computable inferInstance (idCommitment (Entry := Entry)).C Eq φ ↔
          Verifiable computable inferInstance idCommitment.C Eq ψ) ∧
        (Verifiable oracle () (idCommitment (Entry := Entry)).C (prefixGrowth Entry).grow φ ↔
          Verifiable oracle () idCommitment.C (prefixGrowth Entry).grow ψ) ∧
        (Verifiable oracle () (idCommitment (Entry := Entry)).C Eq φ ↔
          Verifiable oracle () idCommitment.C Eq ψ) ∧
        (Verifiable computable (computable.prod inferInstance inferInstance)
            ((idCommitment (Entry := Entry)).withCtx (X := Bool)).C
            (withCtx (prefixGrowth Entry)).grow (recorded φ) ↔
          Verifiable computable (computable.prod inferInstance inferInstance)
            ((idCommitment (Entry := Entry)).withCtx (X := Bool)).C
            (withCtx (prefixGrowth Entry)).grow (recorded ψ)) ∧
        (Verifiable computable (computable.prod inferInstance inferInstance)
            ((idCommitment (Entry := Entry)).withCtx (X := Bool)).C Eq (recorded φ) ↔
          Verifiable computable (computable.prod inferInstance inferInstance)
            ((idCommitment (Entry := Entry)).withCtx (X := Bool)).C Eq (recorded ψ)) ∧
        (Verifiable oracle () ((idCommitment (Entry := Entry)).withCtx (X := Bool)).C
            (withCtx (prefixGrowth Entry)).grow (recorded φ) ↔
          Verifiable oracle () ((idCommitment (Entry := Entry)).withCtx (X := Bool)).C
            (withCtx (prefixGrowth Entry)).grow (recorded ψ)) ∧
        (Verifiable oracle () ((idCommitment (Entry := Entry)).withCtx (X := Bool)).C Eq
            (recorded φ) ↔
          Verifiable oracle () ((idCommitment (Entry := Entry)).withCtx (X := Bool)).C Eq
            (recorded ψ))) ↔
      ((Determined φ ↔ Determined ψ) ∧
        (CertifiableGiven computable inferInstance (inferInstance : Primcodable Bool) φ ↔
          CertifiableGiven computable inferInstance (inferInstance : Primcodable Bool) ψ) ∧
        (Monotone (prefixGrowth Entry) φ ↔ Monotone (prefixGrowth Entry) ψ))) ∧
    ∀ p : Profile, ∃ φ : Claim Entry Bool, Exact p φ :=
  by
  refine ⟨fun φ ψ => ?_, cube_realized⟩
  have hvp := verdicts_iff_profile (S := computable) (prefixGrowth Entry)
    (idCommitment (Entry := Entry)).C inferInstance inferInstance
    (inferInstance : Primcodable Bool) computable_closed
    idCommitment_C_computable (fun _ _ h => h)
    (PrimrecPred.computablePred (Primrec.eq : PrimrecRel (@Eq (Record Entry))))
    (PrimrecPred.computablePred (Primrec.eq : PrimrecRel (@Eq Bool))) φ ψ
  have hprof : profileOf computable inferInstance
      (inferInstance : Primcodable Bool) (prefixGrowth Entry) φ =
      profileOf computable inferInstance
      (inferInstance : Primcodable Bool) (prefixGrowth Entry) ψ ↔
      ((Determined φ ↔ Determined ψ) ∧
        (CertifiableGiven computable inferInstance
          (inferInstance : Primcodable Bool) φ ↔
          CertifiableGiven computable inferInstance
          (inferInstance : Primcodable Bool) ψ) ∧
        (Monotone (prefixGrowth Entry) φ ↔
          Monotone (prefixGrowth Entry) ψ)) := by
    classical
    simp [profileOf, Owes, determinedUnder_const_iff]
  refine Iff.trans ?_ hprof
  refine Iff.trans ?_ hvp
  refine ⟨fun h s => ?_, fun h =>
    ⟨h ⟨true, true, true⟩, h ⟨true, true, false⟩, h ⟨true, false, true⟩,
      h ⟨true, false, false⟩, h ⟨false, true, true⟩, h ⟨false, true, false⟩,
      h ⟨false, false, true⟩, h ⟨false, false, false⟩⟩⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  obtain ⟨a, b, c⟩ := s
  cases a <;> cases b <;> cases c <;> assumption

/-- The verdict on `φ` at a setting (`Factoring.verdictAt`), at the computable
    stratum over the log with the identity commitment function. -/
def verdict (s : Setting) (φ : Claim Entry Bool) : Prop :=
  verdictAt (S := computable) (prefixGrowth Entry)
      (idCommitment (Entry := Entry)).C
    inferInstance (inferInstance : Primcodable Bool) s φ

/-- **A claim verifies at a setting exactly when no condition live there
    fails**: the representation theorem's verdict form
    (`Factoring.verdictAt_iff_live`) at the computable stratum, where the
    identity commitment function, binding and computed, meets every
    setting's premises (`Factoring.Setting.premises_of_full`). -/
theorem verdict_iff_live (s : Setting) (φ : Claim Entry Bool) :
    verdict s φ ↔
      ((s.hidden = true → Determined φ) ∧
        (s.stratum = true → CertifiableGiven computable inferInstance (inferInstance : Primcodable Bool) φ) ∧
        (s.growth = true → Factoring.Monotone (prefixGrowth Entry) φ)) :=
  verdictAt_iff_live (S := computable) (prefixGrowth Entry)
      (idCommitment (Entry := Entry)).C
    inferInstance inferInstance (inferInstance : Primcodable Bool) s
    (Setting.premises_of_full _ _ _ _ _ computable_closed
      idCommitment_C_computable
      (fun _ _ h => h)
      (PrimrecPred.computablePred
        (Primrec.eq : PrimrecRel (@Eq (Record Entry))))
      (PrimrecPred.computablePred (Primrec.eq : PrimrecRel (@Eq Bool))) s) φ

open Classical in
/-- A claim's exact profile, classically: the three bits its conditions
    decide. -/
noncomputable def prof (φ : Claim Entry Bool) : Profile :=
  ⟨decide (Determined φ), decide (CertifiableGiven computable inferInstance
    (inferInstance : Primcodable Bool) φ), decide (Factoring.Monotone (prefixGrowth Entry) φ)⟩

/-- At this instance a claim's verdict at a setting is its profile read
    through `Setting.live` (`verdict_iff_live`). -/
private theorem verdict_iff_live_prof (φ : Claim Entry Bool) (s : Setting) :
    verdict s φ ↔ s.live (prof φ) = true := by
  rw [verdict_iff_live]
  obtain ⟨h, st, gr⟩ := s
  cases h <;> cases st <;> cases gr <;> simp [Setting.live, prof, and_assoc]

/-- Every profile is some claim's (`cube_realized`). -/
private theorem prof_onto (p : Profile) :
    ∃ φ : Claim Entry Bool, prof φ = p := by
  obtain ⟨φ, hd, hg, hm⟩ := cube_realized (Entry := Entry) p
  refine ⟨φ, ?_⟩
  obtain ⟨d, g, m⟩ := p
  simp only [prof] at *
  cases d <;> cases g <;> cases m <;> simp_all

open Classical in
/-- **Completeness: the image of the representation is every local vector.**
    (i) At every fully admissible instance, at any stratum and over any
    records, contexts, growth and commitment function (the stratum closed,
    computing the commitment function and deciding equality of its values
    and of contexts, the commitment function binding), every claim's verdict
    vector is local: it is the live pattern of the claim's profile
    (`Factoring.verdictVector_eq_live`), and every live pattern is local
    (`Factoring.localVector_iff`). (ii) At this instance, the computable
    stratum over a log whose entries name programs, a vector is local
    exactly when some claim's verdict vector is that vector: every local
    vector is a profile's live pattern, every profile is some claim's
    (`cube_realized`), and that claim's verdict vector is the profile's live
    pattern. So the verdict vectors realized at fully admissible instances
    are exactly the local vectors, and this one instance attains them all.
    `verdicts_complete` is the corollary for Boolean laws: a law holds of
    every claim's verdicts exactly when it follows from locality.

    The completeness is relative to the formulation. The verdicts are those
    of the model's settings, and the theorem does not say that the model is
    the only notion of verification, nor that every true statement about
    trust is derivable; it says that within the model the three conditions
    lose nothing and gain nothing. It covers one claim's verdicts only: the
    profile of a compound claim is not a function of its parts' profiles
    (`Log.Calculus.no_exact_profile_rule`). And every local vector occurs
    below the oracle: at the oracle stratum the image is the four-element
    face without the voucher, so (ii) is a property of the computable
    stratum. -/
theorem completeness :
    (∀ {R X Comm : Type} {S : Stratum.{u}} (G : Growth R) (κ : R → Comm)
      (eR : S.Enc R) (eC : S.Enc Comm) (eX : S.Enc X),
      S.Closed → S.Fn eR eC κ → Binding κ →
      S.Dec (S.prod eC eC) (fun p => p.1 = p.2) →
      S.Dec (S.prod eX eX) (fun p => p.1 = p.2) →
      ∀ φ : R → X → Prop,
        LocalVector (fun s => decide (verdictAt G κ eC eX s φ))) ∧
    ∀ v : Setting → Bool,
      LocalVector v ↔ ∃ φ : Claim Entry Bool,
          (fun s => decide (verdict s φ)) = v := by
  have hlive : ∀ φ : Claim Entry Bool,
      (fun s => decide (verdict s φ)) = fun s => s.live (prof φ) :=
    fun φ => funext fun s => Bool.eq_iff_iff.2
      (by simpa using verdict_iff_live_prof φ s)
  refine ⟨fun G κ eR eC eX hS hC hbind hEq hEqX φ' => ?_,
    fun v => ⟨fun hv => ?_, ?_⟩⟩
  · exact (localVector_iff _).2.1.2
      ⟨_, funext (verdictVector_eq_live G κ eR eC eX hS hC hbind hEq hEqX φ')⟩
  · obtain ⟨p, rfl⟩ := ((localVector_iff v).2.1).1 hv
    obtain ⟨φ, hφ⟩ := prof_onto (Entry := Entry) p
    exact ⟨φ, (hlive φ).trans (by rw [hφ])⟩
  · rintro ⟨φ, rfl⟩
    exact (localVector_iff _).2.1.2 ⟨prof φ, hlive φ⟩

open Classical in
/-- **The lines of the representation theorem are the complete theory of a
    claim's verdicts.** A Boolean statement about a claim's verdicts at the
    eight settings holds of every claim exactly when it holds at the eight
    profiles, that is, exactly when it follows from the lines of the
    representation theorem (`non_crossing`). Both directions read
    `completeness` at this instance: every profile's live pattern is local,
    so it is some claim's verdict vector; and every claim's verdict vector
    is local, so it is some profile's live pattern (`localVector_iff`). -/
theorem verdicts_complete (f : (Setting → Bool) → Bool) :
    (∀ φ : Claim Entry Bool, f (fun s => decide (verdict s φ)) = true) ↔
      ∀ p : Profile, f (fun s => s.live p) = true := by
  refine ⟨fun h p => ?_, fun h φ => ?_⟩
  · obtain ⟨φ, hφ⟩ := ((completeness.{0} (Entry := Entry)).2 _).1
      ((localVector_iff _).2.1.2 ⟨p, rfl⟩)
    rw [← hφ]; exact h φ
  · obtain ⟨p, hp⟩ := (localVector_iff _).2.1.1
      (((completeness.{0} (Entry := Entry)).2 _).2 ⟨φ, rfl⟩)
    rw [hp]; exact h p

/-- A claim's trust owed, as bits on `Factor`: classically, `Factoring.Owes`
    at the bare record, read as whether the claim fails determination,
    certifiability given the context, or monotonicity. Each bit is the
    negation of the matching bit of `prof`, so a claim owes the same trust
    as another exactly when it has the same profile. -/
noncomputable def owedBits (φ : Claim Entry Bool) : Factor → Bool
  | .determination => !(prof φ).det
  | .certifiability => !(prof φ).given
  | .monotonicity => !(prof φ).mono

/-- **The single-failure profiles occur.** For each condition, some claim
    owes exactly that one party: `cube_realized` supplies a claim exact to
    the profile that fails only `k`, and `owedBits` reads that claim's
    trust owed off its exact profile, matching `(Setting.only k).liveAt`.
    This is `Core.Owed.NonCrossing`'s `no_two_cover` and
    `three_cover_unique` hypothesis, met at the computable stratum. -/
theorem owedBits_only :
    ∀ k : Factor, ∃ φ : Claim Entry Bool, owedBits (Entry := Entry) φ = (Setting.only k).liveAt
  | .determination => by
      obtain ⟨φ, hd, hg, hm⟩ := cube_realized (Entry := Entry) ⟨false, true, true⟩
      exact ⟨φ, funext fun j => by cases j <;> simp_all [owedBits, Setting.only, Setting.liveAt, prof]⟩
  | .certifiability => by
      obtain ⟨φ, hd, hg, hm⟩ := cube_realized (Entry := Entry) ⟨true, false, true⟩
      exact ⟨φ, funext fun j => by cases j <;> simp_all [owedBits, Setting.only, Setting.liveAt, prof]⟩
  | .monotonicity => by
      obtain ⟨φ, hd, hg, hm⟩ := cube_realized (Entry := Entry) ⟨true, true, false⟩
      exact ⟨φ, funext fun j => by cases j <;> simp_all [owedBits, Setting.only, Setting.liveAt, prof]⟩

/-- **Each parameter moves a verdict.** At the computable stratum over the
    log, for each condition `k` some claim verifies at the setting with
    every parameter at its trivial value (the context recorded, the oracle,
    the record frozen) and fails once only `k`'s parameter is changed
    (`Setting.only k`): the split for determination, the power for
    certifiability, the reach for monotonicity. The claim is one owing
    exactly `k` (`owedBits_only`), read through the verdict form of the
    representation theorem (`verdict_iff_live`): no condition is live at the
    trivial setting, and only `k` is live at `Setting.only k`. One instance
    serves all three parameters. With
    `Factoring.verdictAt_commitment_invariant`, which drops the commitment,
    this is the count: within admission the verdict is a function of the
    claim and the three parameters, and it depends on each of the three. The
    statement is existential, about this instance; it does not say that
    every instance moves every verdict. -/
theorem each_parameter_moves :
    ∀ k : Factor, ∃ φ : Claim Entry Bool,
      verdict ⟨false, false, false⟩ φ ∧ ¬ verdict (Setting.only k) φ := by
  intro k
  obtain ⟨φ, h⟩ := owedBits_only (Entry := Entry) k
  have hd := congrFun h .determination
  have hg := congrFun h .certifiability
  have hm := congrFun h .monotonicity
  refine ⟨φ, ?_, ?_⟩ <;> rw [verdict_iff_live] <;>
    cases k <;> simp_all [owedBits, Setting.only, Setting.liveAt, prof]

/-- The four hidden-context lines of `non_crossing` over the log, at the
    computable stratum and the oracle, read on a claim's profile. -/
theorem hidden_lines (φ : Claim Entry Bool) :
    (Verifiable computable inferInstance (idCommitment (Entry := Entry)).C
        (prefixGrowth Entry).grow φ ↔
      Determined φ ∧ CertifiableGiven computable inferInstance (inferInstance : Primcodable Bool) φ ∧
        Monotone (prefixGrowth Entry) φ) ∧
    (Verifiable computable inferInstance (idCommitment (Entry := Entry)).C Eq φ ↔
      Determined φ ∧ CertifiableGiven computable inferInstance (inferInstance : Primcodable Bool) φ) ∧
    (Verifiable oracle () (idCommitment (Entry := Entry)).C (prefixGrowth Entry).grow φ ↔
      Determined φ ∧ Monotone (prefixGrowth Entry) φ) ∧
    (Verifiable oracle () (idCommitment (Entry := Entry)).C Eq φ ↔ Determined φ) :=
  ⟨(verifiable_iff_certifiable_monotone computable_closed idCommitment.C
      idCommitment_C_computable
      (PrimrecPred.computablePred
        (Primrec.eq : PrimrecRel (@Eq (Record Entry))))
      (cohesive_of_binding _ fun _ _ h => h) φ).trans
      (by rw [cert_iff_det_given, and_assoc]),
    (non_crossing_hidden_S_eq computable_closed idCommitment.C idCommitment_C_computable
      (fun _ _ h => h) (PrimrecPred.computablePred (Primrec.eq : PrimrecRel (@Eq (Record Entry))))
      φ).trans cert_iff_det_given,
    non_crossing_hidden_oracle_G idCommitment.C
        (cohesive_of_binding _ fun _ _ h => h) φ,
    non_crossing_hidden_oracle_eq idCommitment.C (fun _ _ h => h) φ⟩

/-- **The four hidden lines take exactly five verdict patterns.** Over the
    log, at the computable stratum and the oracle, along the growth and along
    equality, the verdicts `(computable, growth)`, `(computable, equality)`,
    `(oracle, growth)`, `(oracle, equality)` of some claim are exactly one of:
    none; the oracle at equality only; both equality lines; both oracle
    lines; all four. These are the five patterns: the lines read
    the profile as determination, then certifiability given the context or
    monotonicity, then both (`hidden_lines`), and every profile is some
    claim's (`cube_realized`). -/
theorem hidden_patterns (v : Bool × Bool × Bool × Bool) :
    (∃ φ : Claim Entry Bool,
      (Verifiable computable inferInstance (idCommitment (Entry := Entry)).C
          (prefixGrowth Entry).grow φ ↔ v.1 = true) ∧
      (Verifiable computable inferInstance (idCommitment (Entry := Entry)).C Eq φ ↔
          v.2.1 = true) ∧
      (Verifiable oracle () (idCommitment (Entry := Entry)).C (prefixGrowth Entry).grow φ ↔
          v.2.2.1 = true) ∧
      (Verifiable oracle () (idCommitment (Entry := Entry)).C Eq φ ↔ v.2.2.2 = true)) ↔
    v ∈ [(false, false, false, false), (false, false, false, true), (false, true, false, true),
      (false, false, true, true), (true, true, true, true)] := by
  constructor
  · rintro ⟨φ, h1, h2, h3, h4⟩
    obtain ⟨l1, l2, l3, l4⟩ := hidden_lines φ
    obtain ⟨a, b, c, d⟩ := v
    by_cases hd : Determined φ <;>
    by_cases hg : CertifiableGiven computable inferInstance (inferInstance : Primcodable Bool) φ <;>
    by_cases hm : Monotone (prefixGrowth Entry) φ <;>
    · cases a <;> cases b <;> cases c <;> cases d <;> simp_all
  · intro hv
    have real : ∀ p : Profile, ∃ φ : Claim Entry Bool, Exact p φ := fun p => cube_realized p
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · obtain ⟨φ, hd, -, -⟩ := real ⟨false, false, false⟩
      obtain ⟨l1, l2, l3, l4⟩ := hidden_lines φ
      exact ⟨φ, by simp_all, by simp_all, by simp_all, by simp_all⟩
    · obtain ⟨φ, hd, hg, hm⟩ := real ⟨true, false, false⟩
      obtain ⟨l1, l2, l3, l4⟩ := hidden_lines φ
      exact ⟨φ, by simp_all, by simp_all, by simp_all, by simp_all⟩
    · obtain ⟨φ, hd, hg, hm⟩ := real ⟨true, true, false⟩
      obtain ⟨l1, l2, l3, l4⟩ := hidden_lines φ
      exact ⟨φ, by simp_all, by simp_all, by simp_all, by simp_all⟩
    · obtain ⟨φ, hd, hg, hm⟩ := real ⟨true, false, true⟩
      obtain ⟨l1, l2, l3, l4⟩ := hidden_lines φ
      exact ⟨φ, by simp_all, by simp_all, by simp_all, by simp_all⟩
    · obtain ⟨φ, hd, hg, hm⟩ := real Profile.full
      obtain ⟨l1, l2, l3, l4⟩ := hidden_lines φ
      exact ⟨φ, by simp_all, by simp_all, by simp_all, by simp_all⟩

end Statistic

/-! ## Optimality and inexactness over the cube -/

section Optimality

/-- Certifiability given the context pulls back along a computable map of
    records and contexts. -/
theorem given_comp {E C E' C' : Type} [Primcodable E] [Primcodable C] [Primcodable E']
    [Primcodable C'] {φ : Claim E C} {h : Record E' × C' → Record E × C} (hh : Computable h)
    (hc : CertifiableGiven computable inferInstance (inferInstance : Primcodable C) φ) :
    CertifiableGiven computable inferInstance (inferInstance : Primcodable C')
      (fun w ξ => φ (h (w, ξ)).1 (h (w, ξ)).2) := by
  unfold CertifiableGiven at hc ⊢
  exact certifiable_comp hh id hc

/-- Independent satisfiable parts conjoin bit by bit in certifiability given
    the context. -/
theorem join_and_given {P Q : Claim ℕ Bool} (hP : ∃ u ξ, P u ξ) (hQ : ∃ v ζ, Q v ζ) :
    CertifiableGiven computable inferInstance (inferInstance : Primcodable (Bool × Bool))
        (join And P Q) ↔
      CertifiableGiven computable inferInstance (inferInstance : Primcodable Bool) P ∧
        CertifiableGiven computable inferInstance (inferInstance : Primcodable Bool) Q := by
  obtain ⟨u₀, ξ₀, hu₀⟩ := hP
  obtain ⟨v₀, ζ₀, hv₀⟩ := hQ
  refine ⟨fun h => ⟨?_, ?_⟩, fun ⟨hp, hq⟩ => ?_⟩
  · refine certifiable_congr (fun p _ => ?_) (given_comp
      (h := fun p : Record ℕ × Bool => (place p.1 v₀, (p.2, ζ₀)))
      (Computable.pair ((place_left_computable v₀).comp Computable.fst)
        (Computable.pair Computable.snd (Computable.const ζ₀))) h)
    simp only [join, place, left_append, left_inl, left_inr, right_append, right_inl,
      right_inr, List.append_nil, List.nil_append]
    exact ⟨fun hp => ⟨hp, hv₀⟩, fun h => h.1⟩
  · refine certifiable_congr (fun p _ => ?_) (given_comp
      (h := fun p : Record ℕ × Bool => (place u₀ p.1, (ξ₀, p.2)))
      (Computable.pair ((place_right_computable u₀).comp Computable.fst)
        (Computable.pair (Computable.const ξ₀) Computable.snd)) h)
    simp only [join, place, left_append, left_inl, left_inr, right_append, right_inl,
      right_inr, List.append_nil, List.nil_append]
    exact ⟨fun hq => ⟨hu₀, hq⟩, fun h => h.2⟩
  · exact certifiable_and computable_closed
      (given_comp (h := fun p : Record (ℕ ⊕ ℕ) × (Bool × Bool) => (left p.1, p.2.1))
        (Computable.pair (left_computable.comp Computable.fst)
          (Computable.fst.comp Computable.snd)) hp)
      (given_comp (h := fun p : Record (ℕ ⊕ ℕ) × (Bool × Bool) => (right p.1, p.2.2))
        (Computable.pair (right_computable.comp Computable.fst)
          (Computable.snd.comp Computable.snd)) hq)

/-- Independent falsifiable parts disjoin bit by bit in certifiability given
    the context. -/
theorem join_or_given {P Q : Claim ℕ Bool} (hP : ∃ u ξ, ¬ P u ξ) (hQ : ∃ v ζ, ¬ Q v ζ) :
    CertifiableGiven computable inferInstance (inferInstance : Primcodable (Bool × Bool))
        (join Or P Q) ↔
      CertifiableGiven computable inferInstance (inferInstance : Primcodable Bool) P ∧
        CertifiableGiven computable inferInstance (inferInstance : Primcodable Bool) Q := by
  obtain ⟨u₀, ξ₀, hu₀⟩ := hP
  obtain ⟨v₀, ζ₀, hv₀⟩ := hQ
  refine ⟨fun h => ⟨?_, ?_⟩, fun ⟨hp, hq⟩ => ?_⟩
  · refine certifiable_congr (fun p _ => ?_) (given_comp
      (h := fun p : Record ℕ × Bool => (place p.1 v₀, (p.2, ζ₀)))
      (Computable.pair ((place_left_computable v₀).comp Computable.fst)
        (Computable.pair Computable.snd (Computable.const ζ₀))) h)
    simp [join, place, hv₀]
  · refine certifiable_congr (fun p _ => ?_) (given_comp
      (h := fun p : Record ℕ × Bool => (place u₀ p.1, (ξ₀, p.2)))
      (Computable.pair ((place_right_computable u₀).comp Computable.fst)
        (Computable.pair (Computable.const ξ₀) Computable.snd)) h)
    simp [join, place, hu₀]
  · exact certifiable_or
      (given_comp (h := fun p : Record (ℕ ⊕ ℕ) × (Bool × Bool) => (left p.1, p.2.1))
        (Computable.pair (left_computable.comp Computable.fst)
          (Computable.fst.comp Computable.snd)) hp)
      (given_comp (h := fun p : Record (ℕ ⊕ ℕ) × (Bool × Bool) => (right p.1, p.2.2))
        (Computable.pair (right_computable.comp Computable.fst)
          (Computable.snd.comp Computable.snd)) hq)

/-- Bitwise agreement in the three conditions gives the exact meet. -/
theorem exact_meet {φ : Claim (ℕ ⊕ ℕ) (Bool × Bool)} {P Q : Claim ℕ Bool} {a b : Profile}
    (hD : Determined φ ↔ Determined P ∧ Determined Q)
    (hG : CertifiableGiven computable inferInstance (inferInstance : Primcodable (Bool × Bool)) φ ↔
      CertifiableGiven computable inferInstance (inferInstance : Primcodable Bool) P ∧
        CertifiableGiven computable inferInstance (inferInstance : Primcodable Bool) Q)
    (hM : Monotone (prefixGrowth (ℕ ⊕ ℕ)) φ ↔
      Monotone (prefixGrowth ℕ) P ∧ Monotone (prefixGrowth ℕ) Q)
    (ha : Exact a P) (hb : Exact b Q) : Exact (a.meet b) φ := by
  simp only [Exact, Profile.Exact, Profile.meet, Bool.and_eq_true]
  exact ⟨hD.trans (and_congr ha.1 hb.1), hG.trans (and_congr ha.2.1 hb.2.1),
    hM.trans (and_congr ha.2.2 hb.2.2)⟩

theorem and_exact {P Q : Claim ℕ Bool} {a b : Profile} (ha : Exact a P) (hb : Exact b Q)
    (hP : ∃ u ξ, P u ξ) (hQ : ∃ v ζ, Q v ζ) : Exact (a.meet b) (join And P Q) :=
  have hj := join_and_bits hP hQ
  exact_meet hj.1 (join_and_given hP hQ) hj.2.2 ha hb

theorem or_exact {P Q : Claim ℕ Bool} {a b : Profile} (ha : Exact a P) (hb : Exact b Q)
    (hP : ∃ u ξ, ¬ P u ξ) (hQ : ∃ v ζ, ¬ Q v ζ) : Exact (a.meet b) (join Or P Q) :=
  have hj := join_or_bits hP hQ
  exact_meet hj.1 (join_or_given hP hQ) hj.2.2 ha hb

/-- The top profile: every condition holds. -/
theorem trueClaim_exact : Exact Profile.full (trueClaim ℕ Bool) :=
  ⟨iff_of_true trueClaim_determined rfl,
    iff_of_true (given_of_computablePred (E := ℕ) (C := Bool) (ψ := fun _ => True)
      (ComputablePred.computable_iff.mpr ⟨fun _ => true, Computable.const true, by funext; simp⟩)) rfl,
    iff_of_true trueClaim_monotone rfl⟩

theorem meet_top (a : Profile) : a.meet Profile.full = a := by
  obtain ⟨d, g, m⟩ := a; simp [Profile.meet]

theorem top_meet (a : Profile) : Profile.meet Profile.full a = a := by
  obtain ⟨d, g, m⟩ := a; simp [Profile.meet]

/-- The part with profile `a`, on the left half. -/
def leftPart (a : Profile) : Claim (ℕ ⊕ ℕ) (Bool × Bool) := join And (baseClaim a) (trueClaim ℕ Bool)

/-- The part with profile `b`, on the right half. -/
def rightPart (b : Profile) : Claim (ℕ ⊕ ℕ) (Bool × Bool) := join And (trueClaim ℕ Bool) (baseClaim b)

theorem leftPart_exact (a : Profile) : Exact a (leftPart a) := by
  have := and_exact (baseClaim_exact a) trueClaim_exact (baseClaim_sat a) ⟨[], true, trivial⟩
  rwa [meet_top] at this

theorem rightPart_exact (b : Profile) : Exact b (rightPart b) := by
  have := and_exact trueClaim_exact (baseClaim_exact b) ⟨[], true, trivial⟩ (baseClaim_sat b)
  rwa [top_meet] at this

/-- **The meet is optimal for `∧` over the cube.** For every pair of
    profiles, parts with exactly those profiles whose conjunction has exactly
    their meet. -/
theorem and_optimal (a b : Profile) : ∃ φ ψ : Claim (ℕ ⊕ ℕ) (Bool × Bool),
    Exact a φ ∧ Exact b ψ ∧ Exact (a.meet b) (Claim.and φ ψ) := by
  refine ⟨leftPart a, rightPart b, leftPart_exact a, rightPart_exact b, ?_⟩
  have heq : Claim.and (leftPart a) (rightPart b) = join And (baseClaim a) (baseClaim b) := by
    funext w ξ; simp [Claim.and, leftPart, rightPart, join, trueClaim]
  rw [heq]
  exact and_exact (baseClaim_exact a) (baseClaim_exact b) (baseClaim_sat a) (baseClaim_sat b)

/-- **The meet is optimal for `∨` over the cube.** -/
theorem or_optimal (a b : Profile) : ∃ φ ψ : Claim (ℕ ⊕ ℕ) (Bool × Bool),
    Exact a φ ∧ Exact b ψ ∧ Exact (a.meet b) (Claim.or φ ψ) := by
  refine ⟨leftPart a, rightPart b, leftPart_exact a, rightPart_exact b, ?_⟩
  have heq : Claim.or (leftPart a) (rightPart b) = join Or (baseClaim a) (baseClaim b) := by
    funext w ξ; simp [Claim.or, leftPart, rightPart, join, trueClaim]
  rw [heq]
  exact or_exact (baseClaim_exact a) (baseClaim_exact b) (baseClaim_fals a) (baseClaim_fals b)

/-- **`Profile.neg` is optimal for `¬` over the cube.** -/
theorem not_optimal (a : Profile) : ∃ φ : Claim (ℕ ⊕ ℕ) (Bool × Bool),
    Exact a φ ∧ Exact a.neg (Claim.not φ) := by
  have hhalt := detClaim_exact (Entry := ℕ) true true
  refine ⟨join Or (baseClaim a) (haltClaim (Entry := ℕ) Bool), ?_, ?_⟩
  · have := or_exact (baseClaim_exact a) hhalt (baseClaim_fals a) (detClaim_fals true true)
    rwa [meet_top] at this
  · have heq : Claim.not (join Or (baseClaim a) (haltClaim Bool)) =
        join And (Claim.not (baseClaim a)) (unsettledClaim (Entry := ℕ) Bool) := by
      funext w ξ
      simp [Claim.not, join, haltClaim, unsettledClaim, Diverges, not_or]
    rw [heq]
    have h6 := detClaim_exact (Entry := ℕ) false false
    obtain ⟨u, ξ, hu⟩ := baseClaim_fals (Entry := ℕ) a
    have hj := join_and_bits (P := Claim.not (baseClaim a)) ⟨u, ξ, hu⟩ (detClaim_sat false false)
    have hg := join_and_given (P := Claim.not (baseClaim a)) ⟨u, ξ, hu⟩ (detClaim_sat false false)
    simp only [Exact, Profile.Exact, Profile.neg]
    refine ⟨hj.1.trans ?_, hg.trans ?_, hj.2.2.trans ?_⟩
    · rw [not_determined_iff, ← (baseClaim_exact (Entry := ℕ) a).1]
      exact and_iff_left (h6.1.mpr rfl)
    · exact ⟨(fun h => nomatch h6.2.1.mp h.2), (fun h => nomatch h)⟩
    · exact ⟨(fun h => nomatch h6.2.2.mp h.2), (fun h => nomatch h)⟩

/-- **No sound rule over the cube reports more.** -/
theorem sound_rules_below :
    (∀ R : Profile → Profile → Profile, (∀ (a b : Profile) (φ ψ : Claim (ℕ ⊕ ℕ) (Bool × Bool)),
      Exact a φ → Exact b ψ → Holds (R a b) (Claim.and φ ψ)) →
      ∀ a b, (R a b).le (a.meet b)) ∧
    (∀ R : Profile → Profile → Profile, (∀ (a b : Profile) (φ ψ : Claim (ℕ ⊕ ℕ) (Bool × Bool)),
      Exact a φ → Exact b ψ → Holds (R a b) (Claim.or φ ψ)) →
      ∀ a b, (R a b).le (a.meet b)) ∧
    (∀ R : Profile → Profile, (∀ (a : Profile) (φ : Claim (ℕ ⊕ ℕ) (Bool × Bool)),
      Exact a φ → Holds (R a) (Claim.not φ)) → ∀ a, (R a).le a.neg) := by
  refine ⟨fun R hR a b => ?_, fun R hR a b => ?_, fun R hR a => ?_⟩
  · obtain ⟨φ, ψ, hφ, hψ, h⟩ := and_optimal a b
    exact (hR a b φ ψ hφ hψ).le_of_exact h
  · obtain ⟨φ, ψ, hφ, hψ, h⟩ := or_optimal a b
    exact (hR a b φ ψ hφ hψ).le_of_exact h
  · obtain ⟨φ, hφ, h⟩ := not_optimal a
    exact (hR a φ hφ).le_of_exact h

/-- **The image of `∧` is exactly the profiles above the meet.** Over
    `ℕ ⊕ ℕ` and the contexts `Bool × Bool`, a profile `c` is that of `φ ∧ ψ`
    for some `φ` of exact profile `a` and `ψ` of exact profile `b` exactly
    when `c` is at least `a ⊓ b`. In trust owed, for owed sets `A` and `B`
    every `C ⊆ A ∪ B` occurs as what `φ ∧ ψ` owes, and nothing else does.

    `→` is soundness (`Profile.Holds.and`, read against the exact profile).
    `←` builds the parts on three regions of records, keyed by the first
    entry: each region is determined, decidable and permanent once the
    first entry exists, and every claim built is false at the empty record,
    so no step out of it breaks monotonicity, and what a claim owes is the
    union of what it owes on each region. Split `C` as `C_A ∪ C_B` with
    `C_A ⊆ A` and `C_B ⊆ B`. On the first region `φ` owes exactly `A` and
    `ψ` is false; on the second `φ` is false and `ψ` owes exactly `B`; on
    the third `φ` and `ψ` read independent halves of the alphabet and of
    the context and owe exactly `C_A` and `C_B` (`and_exact`). Then `φ` owes
    `A ∪ C_A = A`, `ψ` owes `B ∪ C_B = B`, and `φ ∧ ψ`, false on the first
    two regions, owes `C_A ∪ C_B = C`. -/
theorem and_realized_iff (a b c : Profile) :
    (∃ φ ψ : Claim (ℕ ⊕ ℕ) (Bool × Bool),
        Exact a φ ∧ Exact b ψ ∧ Exact c (Claim.and φ ψ)) ↔ (a.meet b).le c := by
  sorry

/-- **The image of `∨` is exactly the profiles above the meet**, dually:
    over `ℕ ⊕ ℕ` and the contexts `Bool × Bool`, `c` is the profile of
    `φ ∨ ψ` for some `φ` of exact profile `a` and `ψ` of exact profile `b`
    exactly when `c` is at least `a ⊓ b`; every `C ⊆ A ∪ B` occurs as what
    `φ ∨ ψ` owes, and nothing else does.

    `→` is soundness (`Profile.Holds.or`, the computable stratum's checkers
    combining). `←` is `and_realized_iff`'s three regions with the false
    part replaced by the region itself: on the first region `φ` owes
    exactly `A` and `ψ` holds, so `φ ∨ ψ` holds there and owes nothing;
    the second is symmetric; on the third the independent halves owe
    exactly `C_A` and `C_B` (`or_exact`). -/
theorem or_realized_iff (a b c : Profile) :
    (∃ φ ψ : Claim (ℕ ⊕ ℕ) (Bool × Bool),
        Exact a φ ∧ Exact b ψ ∧ Exact c (Claim.or φ ψ)) ↔ (a.meet b).le c := by
  sorry

/-- **The image of ◆.** Over `ℕ ⊕ ℕ` and the contexts `Bool × Bool`, `c` is
    the profile of ◆`φ` for some `φ` of exact profile `a` exactly when: `c`
    is `a` itself, if `a` is monotone; otherwise `c` is at least
    `⟨a.det, a.given, true⟩`. In trust owed, ◆ of a claim owing `A` owes
    exactly `A` when `𝖬 ∉ A`, and otherwise any `C ⊆ A ∖ {𝖬}`.

    `→`: a monotone claim is its own ◆ (`Factoring.once_of_monotone`), and
    ◆ keeps determination, keeps certifiability given the context at the
    log, and is monotone. `←`, for `a` not monotone: take `χ` monotone of
    exact profile `c` — decidable when `c` is certifiable, a halting-problem
    claim when not — and `φ := first(χ) ∨ (χ ∧ θ) ∨ (χ ∧ η)`, where
    `first(χ)` holds at the records where `χ` holds and no strict prefix
    satisfies it, `θ` is a decidable context test present only when `a` is
    undetermined, and `η` a determined last-entry test that is not Σ⁰₁,
    present only when `a` is not certifiable and `c` is. Each disjunct
    implies `χ`, and ◆`first(χ)` is `χ` over well-founded prefix growth
    (`Factoring.anchors_interval`), so ◆`φ` is `χ`; `first(χ)` fails just
    above a first record, so `φ` is not monotone, and `θ` and `η` set its
    determination and certifiability to `a`'s. -/
theorem once_realized_iff (a c : Profile) :
    (∃ φ : Claim (ℕ ⊕ ℕ) (Bool × Bool),
        Exact a φ ∧ Exact c (once (prefixGrowth _) φ)) ↔
      (if a.mono then c = a else (⟨a.det, a.given, true⟩ : Profile).le c) := by
  sorry

/-! ### The image of `¬`: twins

Negation keeps and reflects determination, so the image splits by the
shared determination bit. For sufficiency a *twin* is a satisfiable claim
over `ℕ` and `Bool` that carries the exact profile of itself and of its
negation. Two twins on independent halves conjoin to a claim whose profile
and whose negation's profile are the bitwise meets of the twins' own and of
the twins' negations (`Twin.join_exact`: the negation of the conjunction is
the disjunction of the negations). Seven twins have, between them, every
quadruple of given and monotone bits of a claim and its negation that
the image allows, as the meet of at most two of them
(`Atom.cover`); conjoining one of them with "the context is `true`"
(`Twin.onTrue`) leaves those four bits and makes the claim and its
negation undetermined. -/

section NotImage

/-- Profiles transport along pointwise agreement of claims. -/
theorem Exact.congr {E C : Type} [Primcodable E] [Primcodable C] {p : Profile}
    {φ ψ : Claim E C} (h : ∀ w ξ, φ w ξ ↔ ψ w ξ) (hφ : Exact p φ) :
    Exact p ψ := by
  have : φ = ψ := funext fun w => funext fun ξ => propext (h w ξ)
  exact this ▸ hφ

/-- A claim decided by a finite context is computable. -/
theorem computablePred_finite {α : Type} [Primcodable α] [Finite α]
    (g : α → Prop) : ComputablePred g :=
  open Classical in
  ComputablePred.computable_iff.mpr
    ⟨fun x => decide (g x), (Primrec.dom_finite _).to_comp, by funext x; simp⟩

/-- **The collapse.** A claim and its negation both monotone along prefix
    growth read the context alone: `[]` is a prefix of every record, so
    truth at `[]` passes up by the claim's monotonicity and falsity at `[]`
    by the negation's. -/
theorem collapse {φ : Claim (ℕ ⊕ ℕ) (Bool × Bool)}
    (h : Monotone (prefixGrowth (ℕ ⊕ ℕ)) φ)
    (hn : Monotone (prefixGrowth (ℕ ⊕ ℕ)) (Claim.not φ)) (w : Record (ℕ ⊕ ℕ))
    (ξ : Bool × Bool) : φ w ξ ↔ φ [] ξ :=
  have hext : ([] : Record (ℕ ⊕ ℕ)) ⊑ w := ⟨w, (List.nil_append w).symm⟩
  ⟨fun hw => Classical.byContradiction fun h0 => hn [] w ξ h0 hext hw,
    fun h0 => h [] w ξ h0 hext⟩

/-- **A claim and its negation both monotone are both certifiable given
    the context.** By the collapse each reads the context alone, and the
    contexts `Bool × Bool` are finite, so each is decided by a computable
    predicate of the context. -/
theorem given_of_both_monotone {φ : Claim (ℕ ⊕ ℕ) (Bool × Bool)}
    (h : Monotone (prefixGrowth (ℕ ⊕ ℕ)) φ)
    (hn : Monotone (prefixGrowth (ℕ ⊕ ℕ)) (Claim.not φ)) :
    CertifiableGiven computable inferInstance
        (inferInstance : Primcodable (Bool × Bool)) φ ∧
      CertifiableGiven computable inferInstance
        (inferInstance : Primcodable (Bool × Bool)) (Claim.not φ) :=
  ⟨certifiable_congr (fun p _ => (collapse h hn p.1 p.2))
      (given_of_computablePred (E := ℕ ⊕ ℕ) (C := Bool × Bool)
        (ψ := fun p => φ [] p.2)
        (ComputablePred.comp (p := fun ξ : Bool × Bool => φ [] ξ)
          (computablePred_finite _)
          Computable.snd)),
    certifiable_congr (fun p _ => not_congr (collapse h hn p.1 p.2))
      (given_of_computablePred (E := ℕ ⊕ ℕ) (C := Bool × Bool)
        (ψ := fun p => ¬ φ [] p.2)
        (ComputablePred.comp (p := fun ξ : Bool × Bool => ¬ φ [] ξ)
          (computablePred_finite _)
          Computable.snd))⟩

/-- **Necessity.** A claim of exact profile `a` whose negation has exact
    profile `c` shares determination with it (`Factoring.not_determined_iff`),
    and if both are monotone, both are certifiable given the context
    (`given_of_both_monotone`). -/
theorem not_realized_necessary {φ : Claim (ℕ ⊕ ℕ) (Bool × Bool)} {a c : Profile}
    (ha : Exact a φ) (hc : Exact c (Claim.not φ)) :
    c.det = a.det ∧
      (a.mono = true → c.mono = true → a.given = true ∧ c.given = true) :=
  ⟨Bool.eq_iff_iff.mpr (hc.1.symm.trans (not_determined_iff.trans ha.1)),
    fun hma hmc =>
      let hg := given_of_both_monotone (ha.2.2.mpr hma) (hc.2.2.mpr hmc)
      ⟨ha.2.1.mp hg.1, hc.2.1.mp hg.2⟩⟩

/-- A satisfiable claim over `ℕ` and `Bool`, with the exact profile of itself
    and of its negation (which share determination). -/
structure Twin where
  claim : Claim ℕ Bool
  det : Bool
  given : Bool
  mono : Bool
  givenNot : Bool
  monoNot : Bool
  isExact : Exact ⟨det, given, mono⟩ claim
  isExactNot : Exact ⟨det, givenNot, monoNot⟩ (Claim.not claim)
  sat : ∃ w ξ, claim w ξ

/-- **The negation of a twin whose claim is falsifiable** is a twin, with
    the two profiles exchanged: the claim is the negation's negation. -/
def Twin.flip (P : Twin) (h : ∃ w ξ, ¬ P.claim w ξ) : Twin where
  claim := Claim.not P.claim
  det := P.det
  given := P.givenNot
  mono := P.monoNot
  givenNot := P.given
  monoNot := P.mono
  isExact := P.isExactNot
  isExactNot := Exact.congr (fun w ξ => by simp [Claim.not]) P.isExact
  sat := h

/-- **A negation conjoined with "the context is `true`" has its negation's
    profile, undetermined.** For `B` satisfiable with determined negation,
    `¬(ξ = true ∧ B)` is determined by neither the record nor anything but
    the context, and keeps both of `¬B`'s other bits: a checker for `¬B`
    given the context is one for it (test the context first), and
    monotonicity of either is read at the context `true`. -/
theorem not_onTrue_exact {B : Claim ℕ Bool} {g m : Bool}
    (hB : Exact ⟨true, g, m⟩ (Claim.not B)) (hs : ∃ w ξ, B w ξ) :
    Exact ⟨false, g, m⟩ (Claim.not (onTrue B)) := by
  obtain ⟨w₀, ξ₀, h₀⟩ := hs
  have hd : Determined B := not_determined_iff.mp (hB.1.mpr rfl)
  have hiff : ∀ w ξ, Claim.not (onTrue B) w true ↔ Claim.not B w ξ := fun w ξ =>
    ⟨fun hn hb => hn ⟨rfl, (hd w ξ true).mp hb⟩,
      fun hn ⟨_, hb⟩ => hn ((hd w ξ true).mpr hb)⟩
  refine ⟨⟨fun h => ?_, fun h => nomatch h⟩, ?_, ?_⟩
  · have := not_determined_iff.mp h w₀ true false
    exact absurd (this.mp ⟨rfl, (hd _ _ true).mp h₀⟩).1 Bool.false_ne_true
  · refine Iff.trans ⟨fun h => ?_, fun h => ?_⟩ hB.2.1
    · have hp := certifiable_comp (R := Record ℕ × Bool) (R' := Record ℕ × Bool)
        (φ := fun p (_ : Unit) => Claim.not (onTrue B) p.1 p.2)
        (f := fun p => (p.1, true))
        (Computable.pair Computable.fst (Computable.const true)) id h
      exact certifiable_congr (fun p _ => (hiff p.1 p.2).symm) hp
    · have hF := given_of_computablePred (E := ℕ) (C := Bool)
        (ψ := fun p => p.2 = false)
        (PrimrecPred.computablePred
          (PrimrecRel.comp Primrec.eq Primrec.snd (Primrec.const false)))
      refine certifiable_congr (fun p _ => ?_) (certifiable_or hF h)
      obtain ⟨w, ξ⟩ := p
      cases ξ <;> simp [Claim.not, onTrue]
  · refine Iff.trans ⟨fun h w w' ξ hn hx => ?_,
      fun h w w' ξ hn hx hb => ?_⟩ hB.2.2
    · exact fun hb =>
        h w w' true ((hiff w ξ).mpr hn) hx ⟨rfl, (hd w' ξ true).mp hb⟩
    · exact h w w' ξ (fun hb' => hn ⟨hb.1, hb'⟩) hx hb.2

/-- A determined twin's profiles, with determination spelled `true`. -/
theorem Twin.isExact_of_det (P : Twin) (h : P.det = true) :
    Exact ⟨true, P.given, P.mono⟩ P.claim :=
  h ▸ P.isExact

/-- A determined twin's negation's profile, likewise. -/
theorem Twin.isExactNot_of_det (P : Twin) (h : P.det = true) :
    Exact ⟨true, P.givenNot, P.monoNot⟩ (Claim.not P.claim) :=
  h ▸ P.isExactNot

/-- A twin conjoined with "the context is `true`", for a determined one:
    the same four bits, undetermined. -/
def Twin.onTrue (P : Twin) (h : P.det = true) : Twin where
  claim := Effective.Profiles.onTrue P.claim
  det := false
  given := P.given
  mono := P.mono
  givenNot := P.givenNot
  monoNot := P.monoNot
  isExact := onTrue_exact (Twin.isExact_of_det P h) P.sat
  isExactNot := not_onTrue_exact (Twin.isExactNot_of_det P h) P.sat
  sat :=
    let ⟨w, ξ, hw⟩ := P.sat
    ⟨w, true, rfl, ((Twin.isExact_of_det P h).1.mpr rfl w ξ true).mp hw⟩

/-- **Twins on independent halves conjoin to the meets**: the conjunction
    has the meet of the twins' profiles, and its negation, the disjunction
    of the negations (`or_exact`), the meet of theirs. -/
theorem Twin.join_exact (P Q : Twin) :
    Exact ⟨P.det && Q.det, P.given && Q.given, P.mono && Q.mono⟩
        (join And P.claim Q.claim) ∧
      Exact ⟨P.det && Q.det, P.givenNot && Q.givenNot, P.monoNot && Q.monoNot⟩
        (Claim.not (join And P.claim Q.claim)) := by
  refine ⟨and_exact P.isExact Q.isExact P.sat Q.sat, ?_⟩
  have heq : Claim.not (join And P.claim Q.claim) =
      join Or (Claim.not P.claim) (Claim.not Q.claim) := by
    funext w ξ; exact propext not_and_or
  rw [heq]
  obtain ⟨u, ξ, hu⟩ := P.sat
  obtain ⟨v, ζ, hv⟩ := Q.sat
  exact or_exact P.isExactNot Q.isExactNot ⟨u, ξ, not_not.mpr hu⟩
    ⟨v, ζ, not_not.mpr hv⟩

/-- The twin of the constant claims: `True`, whose negation `False` has the
    full profile too. -/
def Twin.truth : Twin where
  claim := trueClaim ℕ Bool
  det := true
  given := true
  mono := true
  givenNot := true
  monoNot := true
  isExact := trueClaim_exact
  isExactNot :=
    ⟨iff_of_true (fun _ _ _ => Iff.rfl) rfl,
      iff_of_true (certifiable_congr
        (fun _ _ => ⟨fun h => h trivial, False.elim⟩)
        (given_of_computablePred (E := ℕ) (C := Bool) (ψ := fun _ => False)
          (ComputablePred.computable_iff.mpr
            ⟨fun _ => false, Computable.const false, by funext; simp⟩))) rfl,
      iff_of_true (fun _ _ _ h _ => (h trivial).elim) rfl⟩
  sat := ⟨[], true, trivial⟩

/-- "Some entry names a halting program": determined, certifiable, monotone;
    its negation, that every entry diverges, is determined only. -/
def Twin.halt : Twin where
  claim := haltClaim (Entry := ℕ) Bool
  det := true
  given := true
  mono := true
  givenNot := false
  monoNot := false
  isExact := detClaim_exact (Entry := ℕ) true true
  isExactNot := Exact.congr (φ := unsettledClaim (Entry := ℕ) Bool)
    (fun w ξ => by simp [unsettledClaim, Claim.not, haltClaim, Diverges])
    (detClaim_exact (Entry := ℕ) false false)
  sat := detClaim_sat (Entry := ℕ) true true

/-- **A common step count for finitely many halting entries**: a certificate
    for "every entry halts" is one bound within which all of them do. -/
theorem exists_common_steps (w : Record ℕ)
    (h : ∀ e ∈ w, (Code.eval (entryCode e) 0).Dom) :
    ∃ k, ∀ e ∈ w, (Code.evaln k (entryCode e) 0).isSome = true := by
  induction w with
  | nil => exact ⟨0, by simp⟩
  | cons e w ih =>
    obtain ⟨k, hk⟩ := ih (fun e' he' => h e' (List.mem_cons_of_mem _ he'))
    obtain ⟨x, hx⟩ := Part.dom_iff_mem.mp (h e List.mem_cons_self)
    obtain ⟨k₁, hk₁⟩ := Code.evaln_complete.mp hx
    refine ⟨max k k₁, fun e' he' => ?_⟩
    rcases List.mem_cons.mp he' with rfl | he'
    · exact Option.isSome_iff_exists.mpr
        ⟨x, Code.evaln_mono (le_max_right _ _) hk₁⟩
    · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hk e' he')
      exact Option.isSome_iff_exists.mpr
        ⟨y, Code.evaln_mono (le_max_left _ _) hy⟩

/-- "Every entry names a halting program": determined, certifiable by one
    step count (`exists_common_steps`), and not monotone, since a diverging
    entry may be appended to the empty record. -/
theorem allHalt_exact :
    Exact ⟨true, true, false⟩ (Claim.not (stuckClaim (Entry := ℕ) Bool)) := by
  have hiff : ∀ w : Record ℕ, ¬ (∃ e ∈ w, Diverges e) ↔
      ∀ e ∈ w, (Code.eval (entryCode e) 0).Dom :=
    fun w => by simp [Diverges]
  refine ⟨iff_of_true (fun _ _ _ => Iff.rfl) rfl, iff_of_true ?_ rfl,
    iff_of_false ?_ (by simp)⟩
  · refine ⟨ℕ, inferInstance,
      fun p k => ∀ e ∈ p.1, (Code.evaln k (entryCode e) 0).isSome = true,
      ?_, fun p _ => ?_⟩
    · have hcode : Primrec (entryCode : ℕ → Code) :=
        (Primrec.ofNat Code).comp Primrec.encode
      have hf : Primrec
          (fun q : ℕ × ℕ => (Code.evaln q.2 (entryCode q.1) 0).isSome) :=
        Primrec.option_isSome.comp (Code.primrec_evaln.comp
          (Primrec.pair (Primrec.pair Primrec.snd (hcode.comp Primrec.fst))
            (Primrec.const 0)))
      have hR : PrimrecRel (fun (e : ℕ) (k : ℕ) =>
          (Code.evaln k (entryCode e) 0).isSome = true) :=
        PrimrecRel.comp Primrec.eq hf (Primrec.const true)
      exact PrimrecPred.computablePred
        ((PrimrecRel.forall_mem_list hR).comp
          (Primrec.fst.comp Primrec.fst) Primrec.snd)
    · simp only [Claim.not, stuckClaim]
      rw [hiff]
      refine ⟨exists_common_steps _, fun ⟨k, hk⟩ e he => ?_⟩
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hk e he)
      exact Part.dom_iff_mem.mpr ⟨x, Code.evaln_sound hx⟩
  · intro hm
    obtain ⟨e, he⟩ := exists_diverges (Entry := ℕ)
    exact hm [] [e] true (fun ⟨_, h, _⟩ => nomatch h) ⟨[e], rfl⟩
      ⟨e, List.mem_singleton_self _, he⟩

/-- "Some entry diverges": determined and monotone, not certifiable; its
    negation, that every entry halts, is determined and certifiable only. -/
def Twin.stuck : Twin where
  claim := stuckClaim (Entry := ℕ) Bool
  det := true
  given := false
  mono := true
  givenNot := true
  monoNot := false
  isExact := detClaim_exact (Entry := ℕ) false true
  isExactNot := allHalt_exact
  sat := detClaim_sat (Entry := ℕ) false true

/-- "The record is empty": determined and certifiable, not monotone; its
    negation, that it is not, has the full profile. -/
def Twin.empty : Twin where
  claim := emptyClaim ℕ Bool
  det := true
  given := true
  mono := false
  givenNot := true
  monoNot := true
  isExact := detClaim_exact (Entry := ℕ) true false
  isExactNot :=
    ⟨iff_of_true (fun _ _ _ => Iff.rfl) rfl,
      iff_of_true (given_of_computablePred (E := ℕ) (C := Bool)
        (ψ := fun p => p.1 ≠ [])
        (ComputablePred.not (PrimrecPred.computablePred
          (PrimrecRel.comp Primrec.eq Primrec.fst (Primrec.const []))))) rfl,
      iff_of_true (fun w w' _ h ⟨x, hx⟩ => by
        subst hx; exact fun hc => h (List.append_eq_nil_iff.mp hc).1) rfl⟩
  sat := detClaim_sat (Entry := ℕ) true false

/-- The seven twins every pair of given and monotone bits of a claim and its
    negation is the meet of two of. -/
inductive Atom
  | truth | halt | unsettled | stuck | settled | empty | nonempty
  deriving DecidableEq, Fintype

/-- The twin of each atom: `unsettled`, `settled` and `nonempty` are the
    negations of `halt`, `stuck` and `empty`. -/
def Atom.twin : Atom → Twin
  | .truth => Twin.truth
  | .halt => Twin.halt
  | .unsettled => Twin.halt.flip (detClaim_fals (Entry := ℕ) true true)
  | .stuck => Twin.stuck
  | .settled => Twin.stuck.flip (detClaim_fals (Entry := ℕ) false true)
  | .empty => Twin.empty
  | .nonempty => Twin.empty.flip (detClaim_fals (Entry := ℕ) true false)

/-- An atom's bits, in the order given, monotone, negation given, negation
    monotone. -/
def Atom.bits : Atom → Bool × Bool × Bool × Bool
  | .truth => (true, true, true, true)
  | .halt => (true, true, false, false)
  | .unsettled => (false, false, true, true)
  | .stuck => (false, true, true, false)
  | .settled => (true, false, false, true)
  | .empty => (true, false, true, true)
  | .nonempty => (true, true, true, false)

theorem Atom.twin_bits (i : Atom) :
    (i.twin.given, i.twin.mono, i.twin.givenNot, i.twin.monoNot) = i.bits := by
  cases i <;> rfl

theorem Atom.twin_det (i : Atom) : (i.twin).det = true := by
  cases i <;> rfl

/-- **Two atoms cover every allowed quadruple.** Each quadruple of given and
    monotone bits of a claim and its negation, except that both being
    monotone needs both given, is the coordinatewise meet of the bits of two
    atoms. -/
theorem Atom.cover : ∀ g m g' m' : Bool,
    (m = true → m' = true → g = true ∧ g' = true) →
    ∃ i j : Atom, (i.bits.1 && j.bits.1) = g ∧ (i.bits.2.1 && j.bits.2.1) = m ∧
      (i.bits.2.2.1 && j.bits.2.2.1) = g' ∧
      (i.bits.2.2.2 && j.bits.2.2.2) = m' := by
  decide

/-- **Sufficiency.** An allowed pair of profiles is realized: pick two atoms
    covering its bits, conjoin them on independent halves, conjoining the
    first with "the context is `true`" first when the pair is undetermined. -/
theorem not_realized_of (a c : Profile) (hd : c.det = a.det)
    (hm : a.mono = true → c.mono = true → a.given = true ∧ c.given = true) :
    ∃ φ : Claim (ℕ ⊕ ℕ) (Bool × Bool), Exact a φ ∧ Exact c (Claim.not φ) := by
  obtain ⟨d, g, m⟩ := a
  obtain ⟨d', g', m'⟩ := c
  simp only at hd hm
  subst hd
  obtain ⟨i, j, hg, hmo, hg', hm'⟩ := Atom.cover g m g' m' hm
  rw [← Atom.twin_bits i, ← Atom.twin_bits j] at hg hmo hg' hm'
  simp only at hg hmo hg' hm'
  have key : ∀ P Q : Twin, (P.det && Q.det) = d' → (P.given && Q.given) = g →
      (P.mono && Q.mono) = m → (P.givenNot && Q.givenNot) = g' →
      (P.monoNot && Q.monoNot) = m' →
      ∃ φ : Claim (ℕ ⊕ ℕ) (Bool × Bool),
        Exact ⟨d', g, m⟩ φ ∧ Exact ⟨d', g', m'⟩ (Claim.not φ) := by
    rintro P Q rfl rfl rfl rfl rfl
    exact ⟨_, Twin.join_exact P Q⟩
  cases d'
  · exact key (i.twin.onTrue (Atom.twin_det i)) j.twin rfl hg hmo hg' hm'
  · exact key i.twin j.twin (by rw [Atom.twin_det i, Atom.twin_det j]; rfl)
      hg hmo hg' hm'

end NotImage

/-- **The image of `¬`.** Over `ℕ ⊕ ℕ` and the contexts `Bool × Bool`, `c`
    is the profile of `¬φ` for some `φ` of exact profile `a` exactly when
    the two share determination and, if both are monotone, both are
    certifiable given the context.

    `→` is `not_realized_necessary`: negation keeps and reflects
    determination (`Factoring.not_determined_iff`); and if `φ` and `¬φ` are
    both monotone along prefix growth, `φ w ξ ↔ φ [] ξ` since `[]` is a
    prefix of every record (`collapse`), so `φ` reads the context alone
    and, the contexts being finite, it and its negation are decidable
    (`given_of_both_monotone`). `←` is `not_realized_of`, over 26 pairs:
    with determination shared, the given and monotone bits of `φ` and of
    `¬φ` are free but for the three both-monotone quadruples missing a
    given bit, 13 quadruples for each value of determination. Seven
    claims over `ℕ` and `Bool`, with the exact profiles of themselves and
    of their negations (`Twin`: "some entry halts" and its negation, "some
    entry diverges" and its negation, "the record is empty" and its
    negation, and `True`), have every one of the 13 as the coordinatewise
    meet of the bits of two of them (`Atom.cover`). Two such claims on
    independent halves of the alphabet and the context conjoin to a claim
    whose profile is the meet of theirs, and whose negation, the
    disjunction of their negations, has the meet of theirs
    (`Twin.join_exact`). The undetermined quadruples come from the
    determined ones by conjoining the first claim with "the context is
    `true`" (`Twin.onTrue`), which keeps the four bits and makes both
    the claim and its negation undetermined. -/
theorem not_realized_iff (a c : Profile) :
    (∃ φ : Claim (ℕ ⊕ ℕ) (Bool × Bool), Exact a φ ∧ Exact c (Claim.not φ)) ↔
      c.det = a.det ∧ (a.mono = true → c.mono = true →
        a.given = true ∧ c.given = true) :=
  ⟨fun ⟨_, ha, hc⟩ => not_realized_necessary ha hc,
    fun ⟨hd, hm⟩ => not_realized_of a c hd hm⟩

/-- **No rule from the parts' profiles is exact**, for any connective. -/
theorem no_exact_profile_rule :
    (¬ ∃ f : Profile → Profile → Profile, ∀ (a b : Profile) (φ ψ : Claim ℕ Bool),
      Exact a φ → Exact b ψ → Exact (f a b) (Claim.and φ ψ)) ∧
    (¬ ∃ f : Profile → Profile → Profile, ∀ (a b : Profile) (φ ψ : Claim ℕ Bool),
      Exact a φ → Exact b ψ → Exact (f a b) (Claim.or φ ψ)) ∧
    (¬ ∃ f : Profile → Profile, ∀ (a : Profile) (φ : Claim ℕ Bool),
      Exact a φ → Exact (f a) (Claim.not φ)) := by
  let κ : Claim ℕ Bool := fun _ ξ => ξ = true
  let ν : Claim ℕ Bool := fun w ξ => ξ = true ∨ w ≠ []
  have hT := given_of_computablePred (E := ℕ) (C := Bool) (ψ := fun p => p.2 = true)
    (PrimrecPred.computablePred (PrimrecRel.comp Primrec.eq Primrec.snd (Primrec.const true)))
  have hF := given_of_computablePred (E := ℕ) (C := Bool) (ψ := fun p => p.2 = false)
    (PrimrecPred.computablePred (PrimrecRel.comp Primrec.eq Primrec.snd (Primrec.const false)))
  have hNE := given_of_computablePred (E := ℕ) (C := Bool) (ψ := fun p => p.1 ≠ [])
    (ComputablePred.not (PrimrecPred.computablePred
      (PrimrecRel.comp Primrec.eq Primrec.fst (Primrec.const []))))
  have hκ : Exact ⟨false, true, true⟩ κ :=
    ⟨⟨fun h => absurd ((h [] true false).mp rfl) Bool.false_ne_true, fun h => nomatch h⟩,
      iff_of_true hT rfl, iff_of_true (fun _ _ _ h _ => h) rfl⟩
  have hnκ : Exact ⟨false, true, true⟩ (Claim.not κ) :=
    ⟨⟨fun h => absurd ((not_determined_iff.mp h) [] true false |>.mp rfl) Bool.false_ne_true,
      fun h => nomatch h⟩,
      iff_of_true (certifiable_congr (fun p _ => by simp [Claim.not, κ]) hF) rfl,
      iff_of_true (fun _ _ _ h _ => h) rfl⟩
  have hν : Exact ⟨false, true, true⟩ ν :=
    ⟨⟨fun h => absurd ((h [] true false).mp (Or.inl rfl))
        (fun h' => Or.elim h' Bool.false_ne_true (fun e => e rfl)), fun h => nomatch h⟩,
      iff_of_true (certifiable_or hT hNE) rfl,
      iff_of_true (fun w w' ξ h ⟨x, hx⟩ => h.imp id (fun hw => by subst hx; simp [hw])) rfl⟩
  refine ⟨fun ⟨f, hf⟩ => ?_, fun ⟨f, hf⟩ => ?_, fun ⟨f, hf⟩ => ?_⟩
  · -- `κ ∧ κ` is `κ`, undetermined; `¬κ ∧ κ` is false, determined.
    have h1 := hf _ _ κ κ hκ hκ
    have h2 := hf _ _ (Claim.not κ) κ hnκ hκ
    have hd2 : Determined (Claim.and (Claim.not κ) κ) := fun w ξ ξ' => by
      simp [Claim.and, Claim.not, κ]
    have hnd1 : ¬ Determined (Claim.and κ κ) := fun h => by
      have := (h [] true false).mp ⟨rfl, rfl⟩; exact Bool.false_ne_true this.1
    exact hnd1 (h1.1.mpr (h2.1.mp hd2))
  · have h1 := hf _ _ κ κ hκ hκ
    have h2 := hf _ _ (Claim.not κ) κ hnκ hκ
    have hd2 : Determined (Claim.or (Claim.not κ) κ) := fun w ξ ξ' => by
      simp only [Claim.or, Claim.not, κ]
      exact ⟨fun _ => Classical.em _ |>.symm, fun _ => Classical.em _ |>.symm⟩
    have hnd1 : ¬ Determined (Claim.or κ κ) := fun h => by
      have := (h [] true false).mp (Or.inl rfl)
      exact this.elim Bool.false_ne_true Bool.false_ne_true
    exact hnd1 (h1.1.mpr (h2.1.mp hd2))
  · -- `κ` and `ν` share a profile; `¬κ` is monotone and `¬ν` is not.
    have h1 := hf _ κ hκ
    have h2 := hf _ ν hν
    have hm1 : Monotone (prefixGrowth ℕ) (Claim.not κ) := fun _ _ _ h _ => h
    have hnm2 : ¬ Monotone (prefixGrowth ℕ) (Claim.not ν) := fun h => by
      have := h [] [0] false (by simp [Claim.not, ν]) ⟨[0], rfl⟩
      simp [Claim.not, ν] at this
    exact hnm2 (h2.2.2.mpr (h1.2.2.mp hm1))

end Optimality

/-! ## Instances at `Entry := ℕ` -/

section Instances

open Factoring

/-- Two presence claims, of `3` and of `5`, each determined, certifiable
    given the context and monotone, conjoin to a claim with the same profile
    at the computable stratum (`Profile.Holds.and`). -/
example : Holds Profile.full
    (Claim.and (present (Entry := ℕ) Bool 3) (present (Entry := ℕ) Bool 5)) :=
  have h := fun e : ℕ => (show Holds Profile.full (present (Entry := ℕ) Bool e) from
    ⟨fun _ => present_determined e,
      fun _ => (cert_iff_det_given.mp (Effective.present_certifiable Bool e)).2,
      fun _ => present_monotone e⟩)
  Profile.Holds.and Effective.computable_closed (h 3) (h 5)

/-- The conjunction is not trivial either way: the empty record refutes
    it, and a record carrying both entries satisfies it. -/
example :
    ¬ Claim.and (present (Entry := ℕ) Bool 3) (present (Entry := ℕ) Bool 5) ([] : Record ℕ) true ∧
      Claim.and (present (Entry := ℕ) Bool 3) (present (Entry := ℕ) Bool 5)
        ([3, 5] : Record ℕ) true :=
  ⟨by rintro ⟨h3, _⟩; simp [present] at h3, by constructor <;> simp [present]⟩

/-- No claim over `ℕ` is certifiable, monotone and undetermined. -/
example : ¬ ∃ φ : Claim ℕ Bool, (Determined φ ↔ false = true) ∧
    (Certifiable Effective.computable (inferInstance : Primcodable (Record ℕ)) φ ↔ true = true) ∧
    (Monotone (prefixGrowth ℕ) φ ↔ true = true) :=
  fun h => absurd ((conditions_realized_iff false true true).mp h rfl) (by decide)

/-- Some claim over `ℕ` is determined, monotone, and not computably
    certifiable. -/
example : ∃ φ : Claim ℕ Bool, (Determined φ ↔ true = true) ∧
    (Certifiable Effective.computable (inferInstance : Primcodable (Record ℕ)) φ ↔ false = true) ∧
    (Monotone (prefixGrowth ℕ) φ ↔ true = true) :=
  (conditions_realized_iff true false true).mpr fun _ => rfl

end Instances

/-! ## The least design, at the computable stratum

A counter record growing by `≤`, and a context of a number the domain can
record and a bit it cannot. -/

/-- Growth by `≤` on a counter. -/
def counterGrowth : Factoring.Growth ℕ := ⟨(· ≤ ·), Nat.le_refl⟩

/-- The domain can record the number, and not the bit. -/
def recNumber : ℕ → ℕ × Bool → ℕ := fun _ ξ => ξ.1

/-- Recording the number gains a claim that recording nothing does not
    determine. -/
example : ∃ φ : ℕ → ℕ × Bool → Prop,
    Factoring.DeterminedUnder recNumber φ ∧ ¬ Factoring.Determined φ :=
  let ⟨φ, h, hn⟩ := Factoring.record_more_gains (o := fun _ _ => ()) (w := 0)
    (ξ := (0, true)) (ξ' := (1, true)) rfl (by decide)
  ⟨φ, h, fun hd => hn (Factoring.determinedUnder_const_iff.mpr hd)⟩

/-- Under the design that records the number, the claim that it is `0` owes
    nothing. -/
example : ∀ k, ¬ Factoring.Owes Effective.computable (inferInstance : Primcodable ℕ)
    (inferInstance : Primcodable (ℕ × Bool)) counterGrowth recNumber (fun _ ξ => ξ.1 = 0) k
  | .determination => fun h => h fun _ _ _ ho => by simp only [recNumber] at ho; simp only [ho]
  | .certifiability => fun h => h ⟨Unit, inferInstance, fun p _ => p.2.1 = 0,
      PrimrecPred.computablePred (Primrec.eq.comp
        (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) (Primrec.const 0)),
      fun _ _ => ⟨fun h => ⟨(), h⟩, fun ⟨_, h⟩ => h⟩⟩
  | .monotonicity => fun h => h fun _ _ _ h _ => h

/-- Under the design that records nothing, the same claim owes a witness. -/
example : Factoring.Owes Effective.computable (inferInstance : Primcodable ℕ)
    (inferInstance : Primcodable (ℕ × Bool)) counterGrowth
    (fun w ξ => (fun _ => ()) (w, recNumber w ξ)) (fun _ ξ => ξ.1 = 0) .determination :=
  fun h => absurd ((h 0 (0, true) (1, true) rfl).mp rfl) (by decide)

/-- The claim that the bit is set owes a witness under every design that
    records a function of the record and the number: the witness for what the
    domain cannot record is irreducible. -/
example (D : Type) (d : ℕ × ℕ → D) :
    Factoring.Owes Effective.computable (inferInstance : Primcodable ℕ)
      (inferInstance : Primcodable (ℕ × Bool)) counterGrowth (fun w ξ => d (w, recNumber w ξ))
      (fun _ ξ => ξ.2 = true) .determination :=
  Factoring.record_all_least_owed counterGrowth recNumber d _ .determination
    fun h => absurd ((h 0 (0, true) (0, false) rfl).mp rfl) (by decide)

/-- A claim about a fact the domain cannot record, such as who holds a key,
    here that the bit is set: under the design that records nothing it owes a
    witness and nothing else, since a checker given the context decides it and
    growth cannot revoke it. Certifiability under the design fails for it, and
    still no voucher is owed. -/
example : Factoring.Owes Effective.computable (inferInstance : Primcodable ℕ)
      (inferInstance : Primcodable (ℕ × Bool)) counterGrowth
      (fun w ξ => (fun _ => ()) (w, recNumber w ξ)) (fun _ ξ => ξ.2 = true) .determination ∧
    ¬ Factoring.Owes Effective.computable (inferInstance : Primcodable ℕ)
      (inferInstance : Primcodable (ℕ × Bool)) counterGrowth
      (fun w ξ => (fun _ => ()) (w, recNumber w ξ)) (fun _ ξ => ξ.2 = true) .certifiability ∧
    ¬ Factoring.Owes Effective.computable (inferInstance : Primcodable ℕ)
      (inferInstance : Primcodable (ℕ × Bool)) counterGrowth
      (fun w ξ => (fun _ => ()) (w, recNumber w ξ)) (fun _ ξ => ξ.2 = true) .monotonicity ∧
    ¬ Factoring.CertifiableUnder Effective.computable (inferInstance : Primcodable ℕ)
      (inferInstance : Primcodable Unit)
      (fun w ξ => (fun _ => ()) (w, recNumber w ξ)) (fun _ ξ => ξ.2 = true) :=
  have hw : ¬ Factoring.DeterminedUnder (fun w ξ => (fun _ => ()) (w, recNumber w ξ))
      (fun (_ : ℕ) (ξ : ℕ × Bool) => ξ.2 = true) :=
    fun h => absurd ((h 0 (0, true) (0, false) rfl).mp rfl) (by decide)
  ⟨hw,
    fun h => h ⟨Unit, inferInstance, fun p _ => p.2.2 = true,
      PrimrecPred.computablePred (Primrec.eq.comp
        (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) (Primrec.const true)),
      fun _ _ => ⟨fun h => ⟨(), h⟩, fun ⟨_, h⟩ => h⟩⟩,
    fun h => h fun _ _ _ h _ => h,
    fun h => hw h.determinedUnder⟩

/-- A claim no checker decides even given its context owes a voucher under
    every design: that some entry of the record diverges, with a bit the
    domain can record as context. -/
example (D : Type) (d : Record ℕ × Bool → D) :
    Factoring.Owes Effective.computable (inferInstance : Primcodable (Record ℕ))
      (inferInstance : Primcodable Bool) (Factoring.prefixGrowth ℕ)
      (fun w ξ => d (w, (fun (_ : Record ℕ) (ξ : Bool) => ξ) w ξ))
      (fun w _ => ∃ e ∈ w, Effective.NonCertifiable.Diverges e) .certifiability := by
  refine Factoring.record_all_least_owed (Factoring.prefixGrowth ℕ) (fun _ ξ => ξ) d _
    .certifiability ?_
  rintro ⟨W, eW, Chk, hChk, hφ⟩
  letI := eW
  exact Effective.NonCertifiable.stuckClaim_not_certifiable Bool
    ⟨W, eW, fun w t => Chk (w, true) t,
      Effective.ComputablePred.comp hChk
        ((Computable.fst.pair (Computable.const true)).pair Computable.snd),
      fun w _ => hφ (w, true) ()⟩

/-- Over the computable design that records the number, the claim that it is
    `0` is determined, so a checker given the context yields one reading the
    designed record alone: `Owes` charges no voucher, and none is owed. -/
example : Factoring.CertifiableUnder Effective.computable (inferInstance : Primcodable ℕ)
    (inferInstance : Primcodable ℕ) recNumber (fun _ ξ => ξ.1 = 0) :=
  (Factoring.certifiableUnder_iff_given (o := recNumber) Effective.computable_closed
      (Computable.fst.comp Computable.snd)
      (PrimrecPred.computablePred (Primrec.eq : PrimrecRel (@Eq ℕ)))
      fun _ _ _ ho => by simp only [recNumber] at ho; simp only [ho]).mpr
    ⟨Unit, inferInstance, fun p _ => p.2.1 = 0,
      PrimrecPred.computablePred (Primrec.eq.comp
        (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) (Primrec.const 0)),
      fun _ _ => ⟨fun h => ⟨(), h⟩, fun ⟨_, h⟩ => h⟩⟩

end Effective.Profiles
