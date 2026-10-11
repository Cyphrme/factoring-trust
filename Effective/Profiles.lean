import Effective.Connectives
import Effective.NonCertifiable
import Effective.NormalForm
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
open Effective.NormalForm (prefix_star_iff prefix_graph_certifiable)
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

/-- A claim's exact profile holds of it. -/
theorem Exact.holds {p : Profile} {φ : Claim E C} (h : Exact p φ) : Holds p φ :=
  ⟨h.1.mpr, h.2.1.mpr, h.2.2.mpr⟩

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
  obtain ⟨hd, hg, hm⟩ := baseClaim_exact (Entry := Entry) p
  have hproj :
      Computable (fun q : Record Entry × (Bool × Bool) => (q.1, q.2.1)) :=
    Computable.pair Computable.fst (Computable.fst.comp Computable.snd)
  have hinj : Computable (fun q : Record Entry × Bool => (q.1, (q.2, false))) :=
    Computable.pair Computable.fst
      (Computable.pair Computable.snd (Computable.const false))
  refine ⟨fun w ξ => baseClaim p w ξ.1, ?_, ?_, ?_⟩
  · refine Iff.trans ⟨fun h w a a' => ?_, fun h w ξ ξ' => h w ξ.1 ξ'.1⟩ hd
    exact h w (a, false) (a', false)
  · refine Iff.trans ⟨fun h => ?_, fun h => ?_⟩ hg
    · exact certifiable_comp (X := Unit) (X' := Unit) hinj id h
    · exact certifiable_comp (X := Unit) (X' := Unit) hproj id h
  · refine Iff.trans ⟨fun h w w' a hb hg => ?_,
      fun h w w' ξ hb hg => h w w' ξ.1 hb hg⟩ hm
    exact h w w' (a, false) hb hg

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
    idCommitment_C_computable
    ((cohesive_discrete_iff_binding _).mpr fun _ _ h => h)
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
    simp [profileOf, Owes]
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
      ((cohesive_discrete_iff_binding _).mpr fun _ _ h => h)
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
    and of contexts, the commitment function cohesive along equality), every
    claim's verdict vector is local: it is the live pattern of the claim's
    profile (`Factoring.verdictVector_eq_live`), and every live pattern is
    local (`Factoring.localVector_iff`). (ii) At this instance, the computable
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
      S.Closed → S.Fn eR eC κ → Cohesive (discrete R) κ →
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
  refine ⟨fun G κ eR eC eX hS hC hcoh hEq hEqX φ' => ?_,
    fun v => ⟨fun hv => ?_, ?_⟩⟩
  · exact (localVector_iff _).2.1.2
      ⟨_, funext (verdictVector_eq_live G κ eR eC eX hS hC hcoh hEq hEqX φ')⟩
  · obtain ⟨p, rfl⟩ := ((localVector_iff v).2.1).1 hv
    obtain ⟨φ, hφ⟩ := prof_onto (Entry := Entry) p
    exact ⟨φ, (hlive φ).trans (by rw [hφ])⟩
  · rintro ⟨φ, rfl⟩
    exact (localVector_iff _).2.1.2 ⟨prof φ, hlive φ⟩

open Classical in
/-- At this instance a claim's profile read off its trust owed
    (`Factoring.profileOf`) is its exact profile `prof`. -/
private theorem profileOf_eq_prof (φ : Claim Entry Bool) :
    profileOf computable inferInstance (inferInstance : Primcodable Bool)
      (prefixGrowth Entry) φ = prof φ := by
  classical
  simp [profileOf, Owes, prof]

open Classical in
/-- **The lines of the representation theorem are the complete theory of a
    claim's verdicts.** A Boolean statement about a claim's verdicts at the
    eight settings holds of every claim exactly when it holds at the eight
    profiles, that is, exactly when it follows from the lines of the
    representation theorem (`non_crossing`). It is the laws as the image
    (`Factoring.verdict_laws_iff_image`) at this instance, where the image
    is every profile (`cube_realized`, through `prof`). -/
theorem verdicts_complete (f : (Setting → Bool) → Bool) :
    (∀ φ : Claim Entry Bool, f (fun s => decide (verdict s φ)) = true) ↔
      ∀ p : Profile, f (fun s => s.live p) = true :=
  (verdict_laws_iff_image (S := computable) (prefixGrowth Entry)
      (idCommitment (Entry := Entry)).C inferInstance inferInstance
      (inferInstance : Primcodable Bool) computable_closed
      idCommitment_C_computable
      (fun w w' h => by cases (h : w = w'); exact Growth.star.refl w)
      (PrimrecPred.computablePred
        (Primrec.eq : PrimrecRel (@Eq (Record Entry))))
      (PrimrecPred.computablePred (Primrec.eq : PrimrecRel (@Eq Bool))) f).trans
    ⟨fun h p => h p (let ⟨φ, hφ⟩ := prof_onto (Entry := Entry) p
        ⟨φ, (profileOf_eq_prof φ).trans hφ⟩),
      fun h p _ => h p⟩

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
      ((cohesive_discrete_iff_binding _).mpr fun _ _ h => h)
      (PrimrecPred.computablePred
        (Primrec.eq : PrimrecRel (@Eq (Record Entry)))) φ).trans
      cert_iff_det_given,
    non_crossing_hidden_oracle_G idCommitment.C
        (cohesive_of_binding _ fun _ _ h => h) φ,
    non_crossing_hidden_oracle_eq idCommitment.C
      ((cohesive_discrete_iff_binding _).mpr fun _ _ h => h) φ⟩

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

/-! ### Three permanent regions

The images of `∧` and `∨` are built on records cut into three regions by the
first entry. A claim is false at the empty record and, from the first entry
on, reads the rest of the record by the region the first entry names, so the
region never changes under growth. The profile of the glued claim is the
meet of the three regions' profiles (`glue_exact`), whatever they are. -/

/-- Claims over the doubled alphabet and the paired contexts. -/
abbrev PairClaim : Type := Claim (ℕ ⊕ ℕ) (Bool × Bool)

/-- A pair claim is certifiable given the paired contexts. -/
abbrev PairGiven (T : PairClaim) : Prop :=
  CertifiableGiven computable inferInstance
    (inferInstance : Primcodable (Bool × Bool)) T

/-- The region of an entry: left entries are region `0`, right entries are
    region `1` or `2` by parity. -/
def reg : ℕ ⊕ ℕ → ℕ := Sum.elim (fun _ => 0) (fun n => n % 2 + 1)

/-- The region claim a first entry selects. -/
def pick (T₀ T₁ T₂ : PairClaim) : ℕ ⊕ ℕ → PairClaim
  | .inl _ => T₀
  | .inr n => if n % 2 = 0 then T₁ else T₂

/-- **The three regions glued.** False at the empty record; otherwise the
    region claim the first entry selects, read at the rest of the record. -/
def glue (T₀ T₁ T₂ : PairClaim) : PairClaim
  | [], _ => False
  | e :: t, ξ => pick T₀ T₁ T₂ e t ξ

/-- The record is nonempty and its first entry is in region `i`. -/
def inRegion (i : ℕ) (p : Record (ℕ ⊕ ℕ) × (Bool × Bool)) : Prop :=
  p.1 ≠ [] ∧ reg p.1.headI = i

theorem reg_primrec : Primrec reg :=
  (Primrec.sumCasesOn Primrec.id (Primrec.const 0).to₂
    (Primrec.nat_add.comp (Primrec.nat_mod.comp Primrec.snd (Primrec.const 2))
      (Primrec.const 1)).to₂).of_eq fun x => by cases x <;> rfl

theorem inRegion_computable (i : ℕ) : ComputablePred (inRegion i) :=
  PrimrecPred.computablePred
    (PrimrecPred.and
      (PrimrecPred.not
        (PrimrecRel.comp Primrec.eq Primrec.fst (Primrec.const [])))
      (PrimrecRel.comp Primrec.eq
        (reg_primrec.comp (Primrec.list_headI.comp Primrec.fst))
        (Primrec.const i)))

/-- A glued claim at a record, by its region. -/
theorem glue_iff (T₀ T₁ T₂ : PairClaim) (w : Record (ℕ ⊕ ℕ))
    (ξ : Bool × Bool) :
    glue T₀ T₁ T₂ w ξ ↔ (inRegion 0 (w, ξ) ∧ T₀ w.tail ξ) ∨
      ((inRegion 1 (w, ξ) ∧ T₁ w.tail ξ) ∨
        (inRegion 2 (w, ξ) ∧ T₂ w.tail ξ)) := by
  rcases w with _ | ⟨e | n, t⟩
  · simp [glue, inRegion]
  · simp [glue, pick, inRegion, reg]
  · by_cases h : n % 2 = 0
    · simp [glue, pick, inRegion, reg, h]
    · simp [glue, pick, inRegion, reg, h]; omega

/-- A glued claim is determined when its regions are, and conversely. -/
theorem glue_determined_iff (T₀ T₁ T₂ : PairClaim) :
    Determined (glue T₀ T₁ T₂) ↔
      Determined T₀ ∧ Determined T₁ ∧ Determined T₂ := by
  refine ⟨fun h => ⟨fun t ξ ξ' => h (.inl 0 :: t) ξ ξ',
    fun t ξ ξ' => h (.inr 0 :: t) ξ ξ', fun t ξ ξ' => h (.inr 1 :: t) ξ ξ'⟩,
    fun ⟨h₀, h₁, h₂⟩ w ξ ξ' => ?_⟩
  rcases w with _ | ⟨e | n, t⟩
  · exact Iff.rfl
  · exact h₀ t ξ ξ'
  · by_cases h : n % 2 = 0
    · simpa [glue, pick, h] using h₁ t ξ ξ'
    · simpa [glue, pick, h] using h₂ t ξ ξ'

/-- A glued claim is monotone when its regions are, and conversely: growth
    keeps the first entry, so it stays in its region. -/
theorem glue_monotone_iff (T₀ T₁ T₂ : PairClaim) :
    Monotone (prefixGrowth (ℕ ⊕ ℕ)) (glue T₀ T₁ T₂) ↔
      Monotone (prefixGrowth (ℕ ⊕ ℕ)) T₀ ∧ Monotone (prefixGrowth (ℕ ⊕ ℕ)) T₁ ∧
        Monotone (prefixGrowth (ℕ ⊕ ℕ)) T₂ := by
  have lift : ∀ (e : ℕ ⊕ ℕ) (t t' : Record (ℕ ⊕ ℕ)),
      t ⊑ t' → e :: t ⊑ e :: t' :=
    fun e t t' ⟨u, hu⟩ => ⟨u, by simp [hu]⟩
  refine ⟨fun h => ⟨fun t t' ξ hx hg =>
      h (.inl 0 :: t) (.inl 0 :: t') ξ hx (lift _ _ _ hg),
    fun t t' ξ hx hg => h (.inr 0 :: t) (.inr 0 :: t') ξ hx (lift _ _ _ hg),
    fun t t' ξ hx hg => h (.inr 1 :: t) (.inr 1 :: t') ξ hx (lift _ _ _ hg)⟩,
    fun ⟨h₀, h₁, h₂⟩ w w' ξ hx ⟨u, hu⟩ => ?_⟩
  rcases w with _ | ⟨e | n, t⟩
  · exact hx.elim
  · subst hu
    exact h₀ t (t ++ u) ξ hx ⟨u, rfl⟩
  · subst hu
    by_cases h : n % 2 = 0
    · simp only [List.cons_append, glue, pick, h, if_true] at hx ⊢
      exact h₁ t (t ++ u) ξ hx ⟨u, rfl⟩
    · simp only [List.cons_append, glue, pick, h, if_false] at hx ⊢
      exact h₂ t (t ++ u) ξ hx ⟨u, rfl⟩

/-- A glued claim is certifiable given the context when its regions are, and
    conversely: a checker reads the first entry to pick the region's checker,
    and a region's checker is the glued one at a fixed first entry. -/
theorem glue_given_iff (T₀ T₁ T₂ : PairClaim) :
    PairGiven (glue T₀ T₁ T₂) ↔ PairGiven T₀ ∧ PairGiven T₁ ∧ PairGiven T₂ := by
  have back : ∀ (e : ℕ ⊕ ℕ) (T : PairClaim), pick T₀ T₁ T₂ e = T →
      PairGiven (glue T₀ T₁ T₂) → PairGiven T :=
    fun e T hT h => by
      refine certifiable_congr (fun p _ => ?_) (given_comp
        (h := fun p : Record (ℕ ⊕ ℕ) × (Bool × Bool) => (e :: p.1, p.2))
        (Computable.pair
          (Computable.list_cons.comp (Computable.const e) Computable.fst)
          Computable.snd) h)
      simp [glue, hT]
  have fwd : ∀ (i : ℕ) (T : PairClaim), PairGiven T →
      PairGiven (fun w ξ => inRegion i (w, ξ) ∧ T w.tail ξ) :=
    fun i T h => certifiable_and computable_closed
      (given_of_computablePred (inRegion_computable i))
      (given_comp
        (h := fun p : Record (ℕ ⊕ ℕ) × (Bool × Bool) => (p.1.tail, p.2))
        (Computable.pair (Primrec.list_tail.to_comp.comp Computable.fst)
          Computable.snd) h)
  refine ⟨fun h => ⟨back (.inl 0) T₀ rfl h, back (.inr 0) T₁ rfl h,
    back (.inr 1) T₂ rfl h⟩, fun ⟨h₀, h₁, h₂⟩ => ?_⟩
  exact certifiable_congr (fun p _ => glue_iff T₀ T₁ T₂ p.1 p.2)
    (certifiable_or (fwd 0 T₀ h₀) (certifiable_or (fwd 1 T₁ h₁) (fwd 2 T₂ h₂)))

/-- **A glued claim has the meet of its regions' profiles**, whatever they
    are. -/
theorem glue_exact {T₀ T₁ T₂ : PairClaim} {p₀ p₁ p₂ : Profile}
    (h₀ : Exact p₀ T₀) (h₁ : Exact p₁ T₁) (h₂ : Exact p₂ T₂) :
    Exact (p₀.meet (p₁.meet p₂)) (glue T₀ T₁ T₂) := by
  simp only [Exact, Profile.Exact, Profile.meet, Bool.and_eq_true]
  exact ⟨(glue_determined_iff _ _ _).trans
      (and_congr h₀.1 (and_congr h₁.1 h₂.1)),
    (glue_given_iff _ _ _).trans
      (and_congr h₀.2.1 (and_congr h₁.2.1 h₂.2.1)),
    (glue_monotone_iff _ _ _).trans
      (and_congr h₀.2.2 (and_congr h₁.2.2 h₂.2.2))⟩

/-- The constantly false claim has the full profile. -/
theorem falseClaim_exact :
    Exact Profile.full (falseClaim (ℕ ⊕ ℕ) (Bool × Bool)) :=
  ⟨iff_of_true falseClaim_determined rfl,
    iff_of_true (given_of_computablePred (E := ℕ ⊕ ℕ) (C := Bool × Bool)
      (ψ := fun _ => False) (ComputablePred.computable_iff.mpr
        ⟨fun _ => false, Computable.const false, by funext; simp⟩)) rfl,
    iff_of_true falseClaim_monotone rfl⟩

/-- A claim true at every record, and constantly true, has the full profile
    (`trueClaim_exact`, at the doubled alphabet). -/
theorem trueClaim_exact_pair :
    Exact Profile.full (trueClaim (ℕ ⊕ ℕ) (Bool × Bool)) :=
  ⟨iff_of_true trueClaim_determined rfl,
    iff_of_true (given_of_computablePred (E := ℕ ⊕ ℕ) (C := Bool × Bool)
      (ψ := fun _ => True) (ComputablePred.computable_iff.mpr
        ⟨fun _ => true, Computable.const true, by funext; simp⟩)) rfl,
    iff_of_true trueClaim_monotone rfl⟩

/-- The profile `φ` takes on the third region: what `a` has, or what `c`
    needs. The conditions `c` has and `a` lacks are owed in the third region
    by `ψ` instead. -/
def splitL (a c : Profile) : Profile :=
  ⟨a.det || c.det, a.given || c.given, a.mono || c.mono⟩

/-- The profile `ψ` takes on the third region: what `c` has or `a` lacks, so
    that wherever `c` fails and `a` holds, `ψ` carries the failure. -/
def splitR (a c : Profile) : Profile :=
  ⟨c.det || !a.det, c.given || !a.given, c.mono || !a.mono⟩

/-- Owed sets split: `splitL` is above `a`, `splitR` above `b` once `c` is
    above `a ⊓ b`, and their meet is `c`. -/
theorem split_laws (a b c : Profile) (h : (a.meet b).le c) :
    a.meet (Profile.full.meet (splitL a c)) = a ∧
    Profile.full.meet (b.meet (splitR a c)) = b ∧
    (splitL a c).meet (splitR a c) = c := by
  have bit : ∀ x y z : Bool, ((x && y) = true → z = true) →
      ((x && (true && (x || z))) = x) ∧ ((true && (y && (z || !x))) = y) ∧
        (((x || z) && (z || !x)) = z) := by decide
  obtain ⟨da, ga, ma⟩ := a
  obtain ⟨db, gb, mb⟩ := b
  obtain ⟨dc, gc, mc⟩ := c
  obtain ⟨h1, h2, h3⟩ := h
  have e1 := bit da db dc (by simpa [Profile.meet] using h1)
  have e2 := bit ga gb gc (by simpa [Profile.meet] using h2)
  have e3 := bit ma mb mc (by simpa [Profile.meet] using h3)
  simp only [Profile.meet, splitL, splitR, Profile.mk.injEq]
  exact ⟨⟨e1.1, e2.1, e3.1⟩, ⟨e1.2.1, e2.2.1, e3.2.1⟩, ⟨e1.2.2, e2.2.2, e3.2.2⟩⟩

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
  refine ⟨fun ⟨φ, ψ, ha, hb, hc⟩ => ?_, fun h => ?_⟩
  · exact Holds.le_of_exact
      (Profile.Holds.and computable_closed ha.holds hb.holds) hc
  · obtain ⟨hA, hB, hC⟩ := split_laws a b c h
    obtain ⟨Φ, Ψ, hΦ, hΨ, hΞ⟩ := and_optimal (splitL a c) (splitR a c)
    refine ⟨glue (leftPart a) (falseClaim _ _) Φ,
      glue (falseClaim _ _) (rightPart b) Ψ, ?_, ?_, ?_⟩
    · have := glue_exact (leftPart_exact a) falseClaim_exact hΦ
      rwa [hA] at this
    · have := glue_exact falseClaim_exact (rightPart_exact b) hΨ
      rwa [hB] at this
    · have heq : Claim.and (glue (leftPart a) (falseClaim _ _) Φ)
          (glue (falseClaim _ _) (rightPart b) Ψ) =
          glue (falseClaim _ _) (falseClaim _ _) (Claim.and Φ Ψ) := by
        funext w ξ
        rcases w with _ | ⟨e | n, t⟩
        · simp [Claim.and, glue]
        · simp [Claim.and, glue, pick, falseClaim]
        · by_cases hn : n % 2 = 0 <;>
            simp [Claim.and, glue, pick, falseClaim, hn]
      rw [heq]
      have := glue_exact falseClaim_exact falseClaim_exact hΞ
      rwa [top_meet, top_meet, hC] at this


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
  refine ⟨fun ⟨φ, ψ, ha, hb, hc⟩ => ?_, fun h => ?_⟩
  · exact Holds.le_of_exact
      (Profile.Holds.or Effective.Connectives.computable_certifiableOr
        ha.holds hb.holds) hc
  · obtain ⟨hA, hB, hC⟩ := split_laws a b c h
    obtain ⟨Φ, Ψ, hΦ, hΨ, hΞ⟩ := or_optimal (splitL a c) (splitR a c)
    refine ⟨glue (leftPart a) (trueClaim _ _) Φ,
      glue (trueClaim _ _) (rightPart b) Ψ, ?_, ?_, ?_⟩
    · have := glue_exact (leftPart_exact a) trueClaim_exact_pair hΦ
      rwa [hA] at this
    · have := glue_exact trueClaim_exact_pair (rightPart_exact b) hΨ
      rwa [hB] at this
    · have heq : Claim.or (glue (leftPart a) (trueClaim _ _) Φ)
          (glue (trueClaim _ _) (rightPart b) Ψ) =
          glue (trueClaim _ _) (trueClaim _ _) (Claim.or Φ Ψ) := by
        funext w ξ
        rcases w with _ | ⟨e | n, t⟩
        · simp [Claim.or, glue]
        · simp [Claim.or, glue, pick, trueClaim]
        · by_cases hn : n % 2 = 0 <;> simp [Claim.or, glue, pick, trueClaim, hn]
      rw [heq]
      have := glue_exact trueClaim_exact_pair trueClaim_exact_pair hΞ
      rwa [top_meet, top_meet, hC] at this


/-! ## The witnesses for the image of ◆

The sufficiency half of `once_realized_iff` builds, for a non-monotone
profile `a` and a monotone `c ≥ ⟨a.det, a.given, true⟩`, a claim `φ` of
exact profile `a` whose ◆ is the monotone claim `χ` of exact profile `c`
(`onceTarget`). `φ` is `χ` thinned to its first records
(`minimal`) together with `χ` read through a test that makes up the bits `χ`
has and `a` lacks (`onceTail`): ◆ sees only the first records, so the tail
costs nothing; the thinning is what breaks monotonicity. -/

/-- ◆ keeps certifiability given the context at the log, at the computable
    stratum: part 3's `Factoring.once_certifiableGiven`, whose hypothesis,
    the certifiable graph of prefix growth, the log meets
    (`Effective.NormalForm.prefix_graph_certifiable`). -/
theorem once_given {E C : Type} [Primcodable E] [Primcodable C] {φ : Claim E C}
    (h : CertifiableGiven computable inferInstance
      (inferInstance : Primcodable C) φ) :
    CertifiableGiven computable inferInstance (inferInstance : Primcodable C)
      (once (prefixGrowth E) φ) :=
  once_certifiableGiven (S := computable)
    (inferInstance : Primcodable (Record E)) (inferInstance : Primcodable C)
    computable_closed prefix_graph_certifiable h

section OnceImage

variable {Entry : Type} [Denumerable Entry]

/-- The entry test behind `onceTarget`: trivial when `g`, and otherwise the
    entry names a program that diverges. -/
def onceEntry : Bool → Entry → Prop
  | true, _ => True
  | false, e => Diverges e

theorem exists_onceEntry (g : Bool) : ∃ e : Entry, onceEntry g e := by
  cases g
  · exact exists_diverges
  · exact ⟨Denumerable.ofNat Entry 0, trivial⟩

/-- **The monotone claim `χ`** of profile `⟨d, g, true⟩`: some entry passes
    the entry test, and, unless `d`, the first context bit is `true`.
    Certifiable given the context exactly when `g`: the test is trivial, or
    non-r.e. -/
def onceTarget (d g : Bool) : Claim Entry (Bool × Bool) :=
  fun w ξ => (d = true ∨ ξ.1 = true) ∧ ∃ e ∈ w, onceEntry g e

/-- The tail's two tests, switched by `p` and `q`: the second context bit is
    `true` (`p`, to lose determination), and the last entry names a
    diverging program (`q`, to lose certifiability). -/
def onceTail (p q : Bool) : Claim Entry (Bool × Bool) :=
  fun w ξ => (p = true ∧ ξ.2 = true) ∨
    (q = true ∧ ∃ e, w.getLast? = some e ∧ Diverges e)

/-- **The witness `φ`**: `χ` at its first records, or `χ` where the tail
    holds. Each disjunct implies `χ`, and the first disjunct contains
    `χ`'s minimal records. -/
def onceSource (d g p q : Bool) : Claim Entry (Bool × Bool) :=
  fun w ξ => minimal (prefixGrowth Entry) (onceTarget d g) w ξ ∨
    (onceTarget d g w ξ ∧ onceTail p q w ξ)

theorem onceTarget_monotone (d g : Bool) :
    Monotone (prefixGrowth (Entry := Entry)) (onceTarget d g) := by
  rintro w _ ξ ⟨h, e, he, hq⟩ ⟨u, rfl⟩
  exact ⟨h, e, List.mem_append_left u he, hq⟩

/-- **◆ of the witness is `χ`**, whatever the tail: the generating sets of
    `χ` are the claims between its minimal records and `χ`
    (`Factoring.anchors_interval`), and `φ` is one. -/
theorem once_onceSource (d g p q : Bool) :
    once (prefixGrowth Entry) (onceSource d g p q) = onceTarget d g := by
  funext w ξ
  refine propext ((anchors_interval (prefix_strict_wf Entry)
    (onceTarget_monotone d g) (onceSource d g p q)).mpr
    ⟨fun _ _ h => Or.inl h, fun _ _ h => ?_⟩ w ξ)
  rcases h with h | h
  · exact h.1
  · exact h.1

theorem onceTarget_determined_iff (d g : Bool) :
    Determined (onceTarget (Entry := Entry) d g) ↔ d = true := by
  refine ⟨fun h => ?_, fun hd w ξ ξ' => by simp [onceTarget, hd]⟩
  by_contra hd
  obtain ⟨e, he⟩ := exists_onceEntry (Entry := Entry) g
  have := (h [e] (true, true) (false, true)).mp
    ⟨Or.inr rfl, e, List.mem_singleton_self e, he⟩
  simp_all [onceTarget]

/-- Certifiable given the context at the contexts `Bool × Bool`, at the
    computable stratum. -/
abbrev GivenPair {E : Type} [Primcodable E]
    (φ : Claim E (Bool × Bool)) : Prop :=
  CertifiableGiven computable inferInstance
    (inferInstance : Primcodable (Bool × Bool)) φ

/-- A claim whose instances along a computable family of records, at one
    context, are the complement of the halting problem is not certifiable
    given the context. -/
theorem not_given_of_halting {φ : Claim Entry (Bool × Bool)}
    {f : Nat.Partrec.Code → Record Entry} (hf : Computable f) (ξ : Bool × Bool)
    (h : ∀ c, φ (f c) ξ ↔ ¬ (Nat.Partrec.Code.eval c 0).Dom) :
    ¬ GivenPair φ := by
  intro hc
  refine ComputablePred.halting_problem_not_re 0 ?_
  exact REPred.of_eq (rePred_comp (certifiable_rePred hc ())
    (hf.pair (Computable.const ξ))) fun c => h c

/-- A constant proposition is a primitive recursive predicate. -/
theorem primrecPred_const {α : Type} [Primcodable α] (P : Prop) [Decidable P] :
    PrimrecPred (fun _ : α => P) :=
  ⟨fun _ => inferInstance, Primrec.const (decide P)⟩

/-- The record is not empty, primitive recursively. -/
theorem primrecPred_ne_nil {E X : Type} [Primcodable E] [Primcodable X] :
    PrimrecPred (fun p : Record E × X => p.1 ≠ []) :=
  PrimrecPred.not (PrimrecRel.comp Primrec.eq Primrec.fst (Primrec.const []))

/-- The first context bit is `true`, primitive recursively. -/
theorem primrecPred_bit1 {E : Type} [Primcodable E] :
    PrimrecPred (fun p : Record E × (Bool × Bool) => p.2.1 = true) :=
  PrimrecRel.comp Primrec.eq (Primrec.fst.comp Primrec.snd) (Primrec.const true)

theorem onceTarget_given_iff (d g : Bool) :
    GivenPair (onceTarget (Entry := Entry) d g) ↔ g = true := by
  cases g
  · refine iff_of_false (not_given_of_halting singletonRecord_computable
      (true, true) fun c => ?_) Bool.false_ne_true
    simp [onceTarget, onceEntry, Diverges, entryCode_codeEntry]
  · have hp : PrimrecPred (fun p : Record Entry × (Bool × Bool) =>
        (d = true ∨ p.2.1 = true) ∧ p.1 ≠ []) :=
      PrimrecPred.and
        (PrimrecPred.or (primrecPred_const _) primrecPred_bit1)
        primrecPred_ne_nil
    refine iff_of_true ?_ rfl
    have := given_of_computablePred (E := Entry) (C := Bool × Bool)
      hp.computablePred
    refine certifiable_congr (fun p _ => ?_) this
    obtain ⟨w, ξ⟩ := p
    simp only [onceTarget, onceEntry, and_true]
    exact ⟨fun ⟨h, e, he⟩ => ⟨h, fun hw => by simp_all⟩,
      fun ⟨h, hw⟩ => ⟨h, (List.exists_mem_of_ne_nil w hw).imp fun _ h => h⟩⟩


/-- At a one-entry record the first records are all the records `χ` holds
    at: the only strict prefix is the empty record, where `χ` fails. -/
theorem minimal_onceTarget_singleton (d g : Bool) (e : Entry)
    (ξ : Bool × Bool) :
    minimal (prefixGrowth Entry) (onceTarget d g) [e] ξ ↔
      onceTarget d g [e] ξ := by
  refine ⟨fun h => h.1, fun h => ⟨h, fun w' hs hw' => ?_⟩⟩
  obtain ⟨u, hu⟩ := prefix_star_ext hs
  cases w' with
  | nil => obtain ⟨_, e', he', _⟩ := hw'; nomatch he'
  | cons x xs =>
    have := List.cons.inj hu
    simp_all

/-- Once `χ` holds at a record, it is not minimal at any record that adds an
    entry: the shorter record is an earlier record of `χ`. -/
theorem not_minimal_onceTarget_pair {d g : Bool} {x y : Entry} {ξ : Bool × Bool}
    (h : onceTarget d g [x] ξ) :
    ¬ minimal (prefixGrowth Entry) (onceTarget d g) [x, y] ξ := fun hm => by
  have := hm.2 [x] (prefix_star_iff.mpr ⟨[y], rfl⟩) h
  simp at this

/-- The witness at the one-entry records is `χ`, whatever the tail. -/
theorem onceSource_singleton (d g p q : Bool) (e : Entry) (ξ : Bool × Bool) :
    onceSource d g p q [e] ξ ↔ onceTarget d g [e] ξ :=
  ⟨fun h => h.elim (fun h => h.1) (fun h => h.1),
    fun h => Or.inl ((minimal_onceTarget_singleton d g e ξ).mpr h)⟩

/-- A settled entry: the program `Code.zero` halts. -/
abbrev settled : Entry := codeEntry Nat.Partrec.Code.zero

/-- At the context `(true, false)` the tail is silent on a record whose last
    entry is settled, and the witness fails on the two-entry record that
    follows an entry passing the test. -/
theorem not_onceSource_pair {d g : Bool} (p q : Bool) {x : Entry}
    (hx : onceEntry g x) :
    ¬ onceSource d g p q [x, settled] (true, false) := by
  rintro (h | ⟨_, h | ⟨_, e, he, hd⟩⟩)
  · exact not_minimal_onceTarget_pair
      ⟨Or.inr rfl, x, List.mem_singleton_self x, hx⟩ h
  · exact absurd h.2 Bool.false_ne_true
  · simp at he
    exact not_diverges_settledEntry (he ▸ hd)

/-- Cutting `χ` to its first records breaks monotonicity: a one-entry record
    satisfies the witness and the record that extends it does not. -/
theorem onceSource_not_monotone (d g p q : Bool) :
    ¬ Monotone (prefixGrowth (Entry := Entry)) (onceSource d g p q) :=
  fun h => by
  obtain ⟨e, he⟩ := exists_onceEntry (Entry := Entry) g
  exact not_onceSource_pair p q he (h [e] [e, settled] (true, false)
    ((onceSource_singleton d g p q e _).mpr
      ⟨Or.inr rfl, e, List.mem_singleton_self e, he⟩)
    ⟨[settled], rfl⟩)

/-- With the second context bit free, the witness is undetermined exactly
    when the tail's first test is switched on. -/
theorem onceSource_not_determined (d g q : Bool) :
    ¬ Determined (onceSource (Entry := Entry) d g true q) := fun h => by
  obtain ⟨e, he⟩ := exists_onceEntry (Entry := Entry) g
  refine not_onceSource_pair true q he
    ((h [e, settled] (true, true) (true, false)).mp
      (Or.inr ⟨⟨Or.inr rfl, e, by simp, he⟩, Or.inl ⟨rfl, rfl⟩⟩))

theorem onceSource_determined {d g p q : Bool} (hd : d = true)
    (hp : p = false) :
    Determined (onceSource (Entry := Entry) d g p q) := by
  intro w ξ ξ'
  simp [onceSource, onceTail, minimal, onceTarget, hd, hp]


/-- With the trivial entry test, `χ`'s first records are the one-entry
    records at which its context bit holds. -/
theorem minimal_onceTarget_true (d : Bool) (w : Record Entry)
    (ξ : Bool × Bool) :
    minimal (prefixGrowth Entry) (onceTarget d true) w ξ ↔
      (d = true ∨ ξ.1 = true) ∧ w.length = 1 := by
  constructor
  · rintro ⟨⟨h, e, he, -⟩, hmin⟩
    refine ⟨h, ?_⟩
    cases w with
    | nil => nomatch he
    | cons x xs =>
      have := hmin [x] (prefix_star_iff.mpr ⟨xs, rfl⟩)
        ⟨h, x, List.mem_singleton_self x, trivial⟩
      simp_all
  · rintro ⟨h, hl⟩
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hl
    exact (minimal_onceTarget_singleton d true x ξ).mpr
      ⟨h, x, List.mem_singleton_self x, trivial⟩

/-- **The witness is certifiable given the context** when the entry test is
    trivial and the tail's second test is off: it is then a decidable
    condition on the length of the record and the context. -/
theorem onceSource_given (d p : Bool) :
    GivenPair (onceSource (Entry := Entry) d true p false) := by
  have hlen : PrimrecPred (fun q : Record Entry × (Bool × Bool) =>
      q.1.length = 1) :=
    PrimrecRel.comp Primrec.eq (Primrec.list_length.comp Primrec.fst)
      (Primrec.const 1)
  have hbit2 : PrimrecPred (fun q : Record Entry × (Bool × Bool) =>
      q.2.2 = true) :=
    PrimrecRel.comp Primrec.eq (Primrec.snd.comp Primrec.snd)
      (Primrec.const true)
  have hp : PrimrecPred (fun q : Record Entry × (Bool × Bool) =>
      (d = true ∨ q.2.1 = true) ∧
        (q.1.length = 1 ∨ (p = true ∧ q.2.2 = true ∧ q.1 ≠ []))) :=
    PrimrecPred.and (PrimrecPred.or (primrecPred_const _) primrecPred_bit1)
      (PrimrecPred.or hlen (PrimrecPred.and (primrecPred_const _)
        (PrimrecPred.and hbit2 primrecPred_ne_nil)))
  refine certifiable_congr (fun q _ => ?_)
    (given_of_computablePred (E := Entry) (C := Bool × Bool) hp.computablePred)
  obtain ⟨w, ξ⟩ := q
  simp only [onceSource, onceTail, minimal_onceTarget_true, onceTarget,
    onceEntry, and_true, Bool.false_eq_true, false_and, or_false]
  constructor
  · rintro (h | ⟨⟨hc, e, he⟩, hp, hξ⟩)
    · exact ⟨h.1, Or.inl h.2⟩
    · exact ⟨hc, Or.inr ⟨hp, hξ, fun hw => by simp_all⟩⟩
  · rintro ⟨h, h1 | ⟨hp, hξ, hw⟩⟩
    · exact Or.inl ⟨h, h1⟩
    · exact Or.inr ⟨⟨h, (List.exists_mem_of_ne_nil w hw)⟩, hp, hξ⟩

/-- **The witness is not certifiable given the context** when it is not
    already: either `χ` is not (the tail adds nothing at one-entry
    records), or the entry test is trivial and the last-entry test is on:
    after one entry the record `[settled, e]` reads whether `e` diverges. -/
theorem onceSource_not_given {d g p q : Bool} (h : g = false ∨ q = true) :
    ¬ GivenPair (onceSource (Entry := Entry) d g p q) := by
  rcases h with rfl | rfl
  · refine not_given_of_halting singletonRecord_computable (true, false)
      fun c => ?_
    rw [onceSource_singleton]
    simp [onceTarget, onceEntry, Diverges, entryCode_codeEntry]
  · cases g
    · refine not_given_of_halting singletonRecord_computable (true, false)
        fun c => ?_
      rw [onceSource_singleton]
      simp [onceTarget, onceEntry, Diverges, entryCode_codeEntry]
    · have hf : Computable fun c : Nat.Partrec.Code =>
          ([settled, codeEntry c] : Record Entry) :=
        Computable.list_cons.comp (Computable.const settled)
          singletonRecord_computable
      refine not_given_of_halting hf (true, false) fun c => ?_
      have hm := not_minimal_onceTarget_pair (d := d) (g := true)
        (x := (settled : Entry)) (y := codeEntry c) (ξ := (true, false))
        ⟨Or.inr rfl, (settled : Entry), List.mem_singleton_self _, trivial⟩
      constructor
      · rintro (h | ⟨-, h | ⟨-, e, he, hd⟩⟩)
        · exact absurd h hm
        · exact absurd h.2 Bool.false_ne_true
        · simp at he
          subst he
          simpa [Diverges, entryCode_codeEntry] using hd
      · intro h
        exact Or.inr ⟨⟨Or.inr rfl, (settled : Entry), by simp, trivial⟩,
          Or.inr ⟨rfl, codeEntry c, by simp, by
            simpa [Diverges, entryCode_codeEntry] using h⟩⟩


/-- `χ` has exactly the profile `⟨d, g, true⟩`. -/
theorem onceTarget_exact (d g : Bool) :
    Exact ⟨d, g, true⟩ (onceTarget (Entry := Entry) d g) :=
  ⟨onceTarget_determined_iff d g, onceTarget_given_iff d g,
    iff_of_true (onceTarget_monotone d g) rfl⟩

/-- **The witness has exactly the profile `a`**, for a non-monotone `a` at or
    below the monotone `c`, with `χ` of profile `c` and the tail's two
    tests switched on where `a` lacks what `c` has: determination (the
    second context bit) and certifiability (the last entry, needed only
    when `χ` is certifiable, which otherwise `χ` already loses). -/
theorem onceSource_exact {a c : Profile} (hm : a.mono = false)
    (hd : a.det = true → c.det = true) (hg : a.given = true → c.given = true) :
    Exact a (onceSource (Entry := Entry) c.det c.given (!a.det)
      (!a.given && c.given)) := by
  refine ⟨⟨fun h => ?_, fun h => onceSource_determined (hd h) (by simp [h])⟩,
    ⟨fun h => ?_, fun h => ?_⟩,
    ⟨fun h => absurd h (onceSource_not_monotone _ _ _ _),
      fun h => by simp [hm] at h⟩⟩
  · by_contra hn
    have : a.det = false := by simpa using hn
    exact onceSource_not_determined _ _ _ (by simpa [this] using h)
  · by_contra hn
    have ha : a.given = false := by simpa using hn
    refine onceSource_not_given (d := c.det) (g := c.given) (p := !a.det)
      (q := !a.given && c.given) ?_ h
    cases hcg : c.given
    · exact Or.inl rfl
    · exact Or.inr (by simp [ha])
  · have e2 : (!a.given && c.given) = false := by simp [h]
    rw [e2, hg h]
    exact onceSource_given _ _

end OnceImage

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
  constructor
  · rintro ⟨φ, ha, hc⟩
    by_cases hm : a.mono = true
    · rw [if_pos hm]
      rw [once_of_monotone _ (ha.2.2.mpr hm)] at hc
      exact Exact.unique hc ha
    · rw [if_neg hm]
      exact ⟨fun h => hc.1.mp (once_determined _ (ha.1.mpr h)),
        fun h => hc.2.1.mp (once_given (ha.2.1.mpr h)),
        fun _ => hc.2.2.mp (once_monotone _ _)⟩
  · intro h
    by_cases hm : a.mono = true
    · rw [if_pos hm] at h
      subst h
      refine ⟨leftPart c, leftPart_exact c, ?_⟩
      rw [once_of_monotone _ ((leftPart_exact c).2.2.mpr hm)]
      exact leftPart_exact c
    · rw [if_neg hm] at h
      have hm' : a.mono = false := by simpa using hm
      refine ⟨onceSource c.det c.given (!a.det) (!a.given && c.given),
        onceSource_exact hm' h.1 h.2.1, ?_⟩
      rw [once_onceSource]
      have hmc : c.mono = true := h.2.2 rfl
      have hcc : (⟨c.det, c.given, true⟩ : Profile) = c := by cases c; simp_all
      have := onceTarget_exact (Entry := ℕ ⊕ ℕ) c.det c.given
      rwa [hcc] at this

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
example : ∀ k, ¬ Factoring.OwesUnder Effective.computable
    (inferInstance : Primcodable ℕ)
    (inferInstance : Primcodable (ℕ × Bool)) counterGrowth recNumber (fun _ ξ => ξ.1 = 0) k
  | .determination => fun h => h fun _ _ _ ho => by simp only [recNumber] at ho; simp only [ho]
  | .certifiability => fun h => h ⟨Unit, inferInstance, fun p _ => p.2.1 = 0,
      PrimrecPred.computablePred (Primrec.eq.comp
        (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) (Primrec.const 0)),
      fun _ _ => ⟨fun h => ⟨(), h⟩, fun ⟨_, h⟩ => h⟩⟩
  | .monotonicity => fun h => h fun _ _ _ h _ => h

/-- Under the design that records nothing, the same claim owes a witness. -/
example : Factoring.OwesUnder Effective.computable
    (inferInstance : Primcodable ℕ)
    (inferInstance : Primcodable (ℕ × Bool)) counterGrowth
    (fun w ξ => (fun _ => ()) (w, recNumber w ξ)) (fun _ ξ => ξ.1 = 0) .determination :=
  fun h => absurd ((h 0 (0, true) (1, true) rfl).mp rfl) (by decide)

/-- The claim that the bit is set owes a witness under every design that
    records a function of the record and the number: the witness for what the
    domain cannot record is irreducible. -/
example (D : Type) (d : ℕ × ℕ → D) :
    Factoring.OwesUnder Effective.computable (inferInstance : Primcodable ℕ)
      (inferInstance : Primcodable (ℕ × Bool)) counterGrowth (fun w ξ => d (w, recNumber w ξ))
      (fun _ ξ => ξ.2 = true) .determination :=
  Factoring.record_all_least_owed counterGrowth recNumber d _ .determination
    fun h => absurd ((h 0 (0, true) (0, false) rfl).mp rfl) (by decide)

/-- A claim about a fact the domain cannot record, such as who holds a key,
    here that the bit is set: under the design that records nothing it owes a
    witness and nothing else, since a checker given the context decides it and
    growth cannot revoke it. Certifiability under the design fails for it, and
    still no voucher is owed. -/
example : Factoring.OwesUnder Effective.computable
      (inferInstance : Primcodable ℕ)
      (inferInstance : Primcodable (ℕ × Bool)) counterGrowth
      (fun w ξ => (fun _ => ()) (w, recNumber w ξ)) (fun _ ξ => ξ.2 = true) .determination ∧
    ¬ Factoring.OwesUnder Effective.computable (inferInstance : Primcodable ℕ)
      (inferInstance : Primcodable (ℕ × Bool)) counterGrowth
      (fun w ξ => (fun _ => ()) (w, recNumber w ξ)) (fun _ ξ => ξ.2 = true) .certifiability ∧
    ¬ Factoring.OwesUnder Effective.computable (inferInstance : Primcodable ℕ)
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
    Factoring.OwesUnder Effective.computable
      (inferInstance : Primcodable (Record ℕ))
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
    designed record alone: `OwesUnder` charges no voucher, and none is
    owed. -/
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
