import Effective.Connectives

/-!
# Effective.Profiles — the cube of profiles, realized at the computable stratum

A claim's profile is three bits: determined, certifiable given the context,
monotone (`Factoring.Profile`). Part 3 states the connective rule over it,
sound at every stratum (`Factoring.holdsG_and`, `holdsG_or`, `holdsG_not`).
This module takes the cube to the computable stratum and shows that it is
the right index: every one of its eight points occurs, the rule cannot be
improved, and no rule from the parts' profiles is exact.

## What this part forces, and what it takes as given

Nothing here is a new component of the model. The part takes the computable
stratum as the setting's value, an alphabet that can name programs
(`Denumerable Entry`) and two contexts, and reads part 4's statements there.
What it adds is that the three conditions are independent: all eight
profiles occur (`cube_realized`), so none of the three can be dropped, and
with part 4's `Factoring.verdicts_iff_profile` the profile is a minimal
sufficient statistic of verification (`profile_minimal_sufficient`).

## Certifiability is derived

Certifiability over the record alone is not a fourth coordinate. At the
computable stratum it is determination and certifiability given the context
(`cert_iff_det_given`, part 3's `Factoring.certifiable_iff_det_given_at` at
`computable_closed`). So the image of the cube under
`(d, g, m) ↦ (d, d ∧ g, m)` is exactly the six triples of determination,
certifiability and monotonicity a claim can have, those whose certifiability
bit implies its determination bit (`cells_of_cube`).

## Eight base claims

Each profile has a base claim over the alphabet and `Bool` (`baseClaim`). The
four determined ones read the record alone: some entry names a program that
halts (`haltClaim`, everything); the record is empty (not monotone); some
entry names a program that diverges (not certifiable); every entry does
(neither). Certifiability failures come from the halting problem
(`Effective.NonCertifiable`). The four undetermined ones are the determined
ones conjoined with "the context is `true`" (`onTrue`), which keeps the other
two bits.

## The rule is optimal, and no rule is exact

Over the alphabet `ℕ ⊕ ℕ` and the context `Bool × Bool`, two base claims on
independent halves (`Effective.Connectives.join`) compose bit by bit, once
each part is satisfiable for `∧` and falsifiable for `∨`. So for every pair
of profiles there are parts with exactly those profiles whose compound has
exactly the meet (`and_optimalG`, `or_optimalG`), and for every profile a claim
whose negation has exactly `Profile.neg` of it (`not_optimalG`); any rule
sound on every claim reports no bit these do not (`sound_rules_belowG`).
No rule from the parts' profiles is exact (`no_exact_ruleG`): "the context is
`true`" and its negation share a profile, yet conjoined with the first they
differ in determination. Negation is exact once the profile carries its
negation's two bits (`Factoring.exact_not_ruleG`, at every stratum).
-/

namespace Effective.Profiles

open Factoring Effective Effective.NonCertifiable Nat.Partrec
open Effective.Connectives (certifiable_comp certifiable_of_computablePred join left right place
  SameBits join_and_bits join_or_bits)

/-! ## Certifiability is determination and certifiability given the context -/

/-- **C = D ∧ G at the computable stratum**: part 3's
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
  HoldsG (S := computable) inferInstance inferInstance (prefixGrowth E) p φ

/-- `p` is `φ`'s profile, at the computable stratum over the log. -/
abbrev Exact (p : Profile) (φ : Claim E C) : Prop :=
  ExactG (S := computable) inferInstance inferInstance (prefixGrowth E) p φ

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

theorem detClaim_exact (g m : Bool) : Exact ⟨true, g, m⟩ (detClaim (Entry := Entry) g m) := by
  have hcg : ∀ {φ : Claim Entry Bool}, Determined φ →
      (CertifiableGiven computable inferInstance (inferInstance : Primcodable Bool) φ ↔
        Certifiable computable (inferInstance : Primcodable (Record Entry)) φ) :=
    fun hd => ⟨fun h => cert_iff_det_given.mpr ⟨hd, h⟩, fun h => (cert_iff_det_given.mp h).2⟩
  cases g <;> cases m
  · have hd := unsettledClaim_determined (Entry := Entry) Bool
    exact ⟨iff_of_true hd rfl, (hcg hd).trans (iff_of_false (unsettledClaim_not_certifiable Bool)
      Bool.false_ne_true), iff_of_false (unsettledClaim_not_monotone true) Bool.false_ne_true⟩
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

/-- **The six triples of determination, certifiability and monotonicity are
    the cube's image.** A triple is some claim's exactly when its
    certifiability bit implies its determination bit: the image of the cube
    under `(d, g, m) ↦ (d, d ∧ g, m)` (`cert_iff_det_given`). -/
theorem cells_of_cube (d c m : Bool) :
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
  sorry

end Statistic

/-! ## Optimality and inexactness over the cube -/

section Optimality

/-- Independent satisfiable parts conjoin bit by bit in certifiability given
    the context. -/
theorem join_and_given {P Q : Claim ℕ Bool} (hP : ∃ u ξ, P u ξ) (hQ : ∃ v ζ, Q v ζ) :
    CertifiableGiven computable inferInstance (inferInstance : Primcodable (Bool × Bool))
        (join And P Q) ↔
      CertifiableGiven computable inferInstance (inferInstance : Primcodable Bool) P ∧
        CertifiableGiven computable inferInstance (inferInstance : Primcodable Bool) Q :=
  sorry

/-- Independent falsifiable parts disjoin bit by bit in certifiability given
    the context. -/
theorem join_or_given {P Q : Claim ℕ Bool} (hP : ∃ u ξ, ¬ P u ξ) (hQ : ∃ v ζ, ¬ Q v ζ) :
    CertifiableGiven computable inferInstance (inferInstance : Primcodable (Bool × Bool))
        (join Or P Q) ↔
      CertifiableGiven computable inferInstance (inferInstance : Primcodable Bool) P ∧
        CertifiableGiven computable inferInstance (inferInstance : Primcodable Bool) Q :=
  sorry

/-- **The meet is optimal for `∧` over the cube.** For every pair of
    profiles, parts with exactly those profiles whose conjunction has exactly
    their meet. -/
theorem and_optimalG (a b : Profile) : ∃ φ ψ : Claim (ℕ ⊕ ℕ) (Bool × Bool),
    Exact a φ ∧ Exact b ψ ∧ Exact (a.meet b) (Claim.and φ ψ) :=
  sorry

/-- **The meet is optimal for `∨` over the cube.** -/
theorem or_optimalG (a b : Profile) : ∃ φ ψ : Claim (ℕ ⊕ ℕ) (Bool × Bool),
    Exact a φ ∧ Exact b ψ ∧ Exact (a.meet b) (Claim.or φ ψ) :=
  sorry

/-- **`Profile.neg` is optimal for `¬` over the cube.** -/
theorem not_optimalG (a : Profile) : ∃ φ : Claim (ℕ ⊕ ℕ) (Bool × Bool),
    Exact a φ ∧ Exact a.neg (Claim.not φ) :=
  sorry

/-- **No sound rule over the cube reports more.** -/
theorem sound_rules_belowG :
    (∀ R : Profile → Profile → Profile, (∀ (a b : Profile) (φ ψ : Claim (ℕ ⊕ ℕ) (Bool × Bool)),
      Exact a φ → Exact b ψ → Holds (R a b) (Claim.and φ ψ)) →
      ∀ a b, (R a b).le (a.meet b)) ∧
    (∀ R : Profile → Profile → Profile, (∀ (a b : Profile) (φ ψ : Claim (ℕ ⊕ ℕ) (Bool × Bool)),
      Exact a φ → Exact b ψ → Holds (R a b) (Claim.or φ ψ)) →
      ∀ a b, (R a b).le (a.meet b)) ∧
    (∀ R : Profile → Profile, (∀ (a : Profile) (φ : Claim (ℕ ⊕ ℕ) (Bool × Bool)),
      Exact a φ → Holds (R a) (Claim.not φ)) → ∀ a, (R a).le a.neg) :=
  sorry

/-- **No rule from the parts' profiles is exact**, for any connective. -/
theorem no_exact_ruleG :
    (¬ ∃ f : Profile → Profile → Profile, ∀ (a b : Profile) (φ ψ : Claim ℕ Bool),
      Exact a φ → Exact b ψ → Exact (f a b) (Claim.and φ ψ)) ∧
    (¬ ∃ f : Profile → Profile → Profile, ∀ (a b : Profile) (φ ψ : Claim ℕ Bool),
      Exact a φ → Exact b ψ → Exact (f a b) (Claim.or φ ψ)) ∧
    (¬ ∃ f : Profile → Profile, ∀ (a : Profile) (φ : Claim ℕ Bool),
      Exact a φ → Exact (f a) (Claim.not φ)) :=
  sorry

end Optimality

end Effective.Profiles
