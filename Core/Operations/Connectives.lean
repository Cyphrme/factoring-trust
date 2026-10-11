import Core.Operations.Reindex
import Core.Verification.Characterization

/-!
# Part 3: the connectives

The connectives act on claims pointwise: `Claim.and`, `Claim.or` and
`Claim.not` are `Prop`'s own `∧`, `∨` and `¬`, applied at every record and
context. This module asks which of the conditions each keeps, and then how
far the parts' conditions fix the compound's.

## Positive closure first

Verifiable claims are closed under the connectives of finite observation
(`verifiable_positive_closure`):

* under `∧`, at every closed stratum: the compound's checker pairs the parts'
  certificates and conjoins their checkers (`certifiable_and`);
* under `∨`, at every stratum whose checkers combine into one accepting
  either part's certificate (`CertifiableOr`). `Stratum` encodes pairs but
  not sums, so `Stratum.Closed` does not give this; it restricts the stratum
  as the verifier's running clauses do (`Setting.Runs`), and the oracle
  (`oracle_certifiableOr`) and the computable stratum meet it;
* under existential image along a relation on records that the stratum
  decides and that is up-closed in its target, the record the image is read
  at: the image of a certifiable claim is verifiable, monotone or not, since
  growth keeps the relation and the checker takes the related record as part
  of its witness;
* under reindexing along a map of records the stratum admits and that
  carries growth to growth: both conditions pull back along it
  (`Certifiable.pull`, `Monotone.pull`).

Determination and monotonicity need nothing: determination is closed under
all three connectives (`and_determined`, `or_determined`,
`not_determined_iff`), and monotonicity under `∧`, `∨` and arbitrary
intersections (`and_monotone`, `or_monotone`, `monotone_iInter`). Negation
keeps determination only: the negation of a monotone claim is monotone only
when the claim is also antitone, and the complement of a certifiable claim
need not be certifiable.

## Over the cube of profiles

A profile (`Profile`) is three bits: determined, certifiable given the
context, monotone. `Profile.Holds p φ` says every bit `p` sets holds of
`φ`; `Profile.Exact p φ` says `p` is `φ`'s profile. The meet is sound for `∧`
(`Profile.Holds.and`, at a closed stratum) and for `∨` (`Profile.Holds.or`, under
`CertifiableOr` at the record and the context); `Profile.neg` is sound for
`¬` (`Profile.Holds.not`), at every stratum.

Both summaries are kept. The Composition law is stated over the conditions
themselves (next section), with certifiability over the record, `(D, C, M)`;
the typing calculus is stated over profiles, `(D, G, M)`. The two are
related by `C = D ∧ G` at a closed stratum (`certifiable_iff_det_given_at`,
`Core.Operations.Design`).

## Rules from the parts' conditions

A claim's three conditions, as bits, are `conditions S eR G φ`: determined,
certifiable at `S`, monotone along `G`. The connective rule on these bits is
sound (`rule_sound`): for `∧` and `∨` each bit both parts set is set in the
compound, the certifiability bit at a stratum closed under the connective,
and `¬` keeps the determination bit exactly. A rule from the parts' bits is
inexact for every connective (`no_exact_rule`, at the log), but for `¬` the
reason is the summary's, not negation's: `¬` is unary, so the
certifiability and monotonicity of `¬φ` are properties of `φ` alone. A
summary that records them as two more bits has an exact rule for `¬`, at
every stratum and growth, with no side condition: keep determination and
swap the other two pairs (`exact_not_rule`). No such closure exists for `∧`
or `∨`; that is the next section.

## Atoms separate

For `∧`, no summary of the parts determines the compound's determination or
its monotonicity, short of remembering the claims themselves; for `∨`, the
same holds of its determination (`and_det_summary_injective`,
`and_mono_summary_injective`, `or_det_summary_injective`). The mechanism is
the point claim (`pointClaim w₀ ξ₀`, true at exactly one record and
context). Where `φ` holds there, `φ ∧ pointClaim w₀ ξ₀` is the point claim
itself, neither determined, given a second context, nor monotone, given a
record grown strictly from every record; where `φ` fails there, the
conjunction is false everywhere, and so both. The compound's one bit
therefore reads off `φ`'s value at every record and context, and two claims
with the same summary are equal.
-/

namespace Factoring

universe u

variable {R X : Type}

/-! ## The connectives, pointwise -/

/-- Conjunction of claims, pointwise. -/
def Claim.and (φ ψ : R → X → Prop) : R → X → Prop := fun w ξ => φ w ξ ∧ ψ w ξ

/-- Disjunction of claims, pointwise. -/
def Claim.or (φ ψ : R → X → Prop) : R → X → Prop := fun w ξ => φ w ξ ∨ ψ w ξ

/-- Negation of a claim, pointwise. -/
def Claim.not (φ : R → X → Prop) : R → X → Prop := fun w ξ => ¬ φ w ξ

/-! ## Determination and monotonicity -/

theorem and_determined {φ ψ : R → X → Prop} (hφ : Determined φ) (hψ : Determined ψ) :
    Determined (Claim.and φ ψ) := fun w ξ ξ' =>
  and_congr (hφ w ξ ξ') (hψ w ξ ξ')

theorem or_determined {φ ψ : R → X → Prop} (hφ : Determined φ) (hψ : Determined ψ) :
    Determined (Claim.or φ ψ) := fun w ξ ξ' =>
  or_congr (hφ w ξ ξ') (hψ w ξ ξ')

/-- Negation preserves determination, in both directions: `φ w ξ ↔ φ w ξ'` and
    `¬ φ w ξ ↔ ¬ φ w ξ'` say the same thing. -/
theorem not_determined_iff {φ : R → X → Prop} : Determined (Claim.not φ) ↔ Determined φ :=
  ⟨fun h w ξ ξ' => ⟨fun hp => Classical.byContradiction fun hn => (h w ξ ξ').mpr hn hp,
      fun hp => Classical.byContradiction fun hn => (h w ξ ξ').mp hn hp⟩,
    fun h w ξ ξ' => not_congr (h w ξ ξ')⟩

theorem and_monotone {G : Growth R} {φ ψ : R → X → Prop} (hφ : Monotone G φ)
    (hψ : Monotone G ψ) : Monotone G (Claim.and φ ψ) :=
  fun w w' ξ h hg => ⟨hφ w w' ξ h.1 hg, hψ w w' ξ h.2 hg⟩

theorem or_monotone {G : Growth R} {φ ψ : R → X → Prop} (hφ : Monotone G φ)
    (hψ : Monotone G ψ) : Monotone G (Claim.or φ ψ) :=
  fun w w' ξ h hg => h.elim (fun h1 => Or.inl (hφ w w' ξ h1 hg)) (fun h2 => Or.inr (hψ w w' ξ h2 hg))

/-- **Monotone claims are closed under arbitrary intersection.** -/
theorem monotone_iInter {ι : Type} {G : Growth R} (Φ : ι → R → X → Prop)
    (h : ∀ i, Monotone G (Φ i)) : Monotone G (fun w ξ => ∀ i, Φ i w ξ) :=
  fun w w' ξ hφ hg i => h i w w' ξ (hφ i) hg

/-! ## Certifiability -/

section Certifiability

variable {S : Stratum.{u}} {eR : S.Enc R}

/-- Certifiability transports along pointwise agreement of claims. -/
theorem certifiable_congr {φ ψ : R → X → Prop} (h : ∀ w ξ, φ w ξ ↔ ψ w ξ)
    (hc : Certifiable S eR ψ) : Certifiable S eR φ := by
  obtain ⟨W, eW, Chk, hChk, hiff⟩ := hc
  exact ⟨W, eW, Chk, hChk, fun w ξ => (h w ξ).trans (hiff w ξ)⟩

/-- **Certifiability closes under `∧` at every closed stratum.** The checker
    takes a pair of certificates and conjoins the parts' checkers, each
    reindexed along a projection. -/
theorem certifiable_and (hS : S.Closed) {φ ψ : R → X → Prop}
    (h₁ : Certifiable S eR φ) (h₂ : Certifiable S eR ψ) :
    Certifiable S eR (fun w ξ => φ w ξ ∧ ψ w ξ) := by
  obtain ⟨W₁, e₁, C₁, hC₁, hi₁⟩ := h₁
  obtain ⟨W₂, e₂, C₂, hC₂, hi₂⟩ := h₂
  refine ⟨W₁ × W₂, S.prod e₁ e₂, fun w t => C₁ w t.1 ∧ C₂ w t.2, ?_, fun w ξ => ?_⟩
  · exact hS.dec_and
      (hS.dec_comp (f := fun p : R × (W₁ × W₂) => (p.1, p.2.1)) hC₁
        (hS.fn_pair hS.fn_fst (hS.fn_comp hS.fn_fst hS.fn_snd)))
      (hS.dec_comp (f := fun p : R × (W₁ × W₂) => (p.1, p.2.2)) hC₂
        (hS.fn_pair hS.fn_fst (hS.fn_comp hS.fn_snd hS.fn_snd)))
  · show φ w ξ ∧ ψ w ξ ↔ ∃ t : W₁ × W₂, C₁ w t.1 ∧ C₂ w t.2
    rw [hi₁, hi₂]
    exact ⟨fun ⟨⟨t₁, h₁⟩, ⟨t₂, h₂⟩⟩ => ⟨(t₁, t₂), h₁, h₂⟩,
      fun ⟨t, h₁, h₂⟩ => ⟨⟨t.1, h₁⟩, ⟨t.2, h₂⟩⟩⟩

variable (S eR) in
/-- Certifiability closes under `∨` in `S`, over the record type `eR` encodes.
    `Stratum` encodes pairs but not sums, so the checker accepting either
    part's certificate cannot be built from `Stratum.Closed`. -/
def CertifiableOr : Prop :=
  ∀ (X : Type) (φ ψ : R → X → Prop), Certifiable S eR φ → Certifiable S eR ψ →
    Certifiable S eR (fun w ξ => φ w ξ ∨ ψ w ξ)

/-- The oracle stratum meets `CertifiableOr`: there certifiability is
    determination (`oracle_certifiable_iff`), which `∨` keeps. -/
theorem oracle_certifiableOr : CertifiableOr (R := R) oracle () :=
  fun _ _ _ h₁ h₂ => (oracle_certifiable_iff _).mpr fun w ξ ξ' =>
    or_congr (h₁.determined w ξ ξ') (h₂.determined w ξ ξ')

variable (S eR) in
/-- **`CertifiableOr` from verifier predicates closed under `∨`.** No sum
    type is needed: a witness type is inhabited or not, and in each case one
    side's certificate, or the other's absence, builds the compound's
    checker. The route `Stratum.Closed` cannot give (`Stratum` encodes pairs,
    not sums) is supplied here by `S.DecOr` instead. -/
theorem certifiableOr_of_decOr (hS : S.Closed) (hOr : S.DecOr) : CertifiableOr S eR := by
  intro X φ ψ ⟨W₁, e₁, C₁, hC₁, h₁⟩ ⟨W₂, e₂, C₂, hC₂, h₂⟩
  by_cases n₁ : Nonempty W₁
  · by_cases n₂ : Nonempty W₂
    · -- both witness types inhabited: a pair, either half checked
      refine ⟨W₁ × W₂, S.prod e₁ e₂, fun w t => C₁ w t.1 ∨ C₂ w t.2, ?_, fun w ξ => ?_⟩
      · have f1 : S.Fn (S.prod eR (S.prod e₁ e₂)) (S.prod eR e₁)
            (fun p : R × W₁ × W₂ => (p.1, p.2.1)) :=
          hS.fn_pair hS.fn_fst (hS.fn_comp hS.fn_fst hS.fn_snd)
        have f2 : S.Fn (S.prod eR (S.prod e₁ e₂)) (S.prod eR e₂)
            (fun p : R × W₁ × W₂ => (p.1, p.2.2)) :=
          hS.fn_pair hS.fn_fst (hS.fn_comp hS.fn_snd hS.fn_snd)
        exact hOr (hS.dec_comp hC₁ f1) (hS.dec_comp hC₂ f2)
      · obtain ⟨d₁⟩ := n₁; obtain ⟨d₂⟩ := n₂
        constructor
        · rintro (h | h)
          · obtain ⟨t, ht⟩ := (h₁ w ξ).mp h; exact ⟨(t, d₂), Or.inl ht⟩
          · obtain ⟨t, ht⟩ := (h₂ w ξ).mp h; exact ⟨(d₁, t), Or.inr ht⟩
        · rintro ⟨t, ht | ht⟩
          · exact Or.inl ((h₁ w ξ).mpr ⟨_, ht⟩)
          · exact Or.inr ((h₂ w ξ).mpr ⟨_, ht⟩)
    · -- ψ is false everywhere: φ ∨ ψ is φ
      refine ⟨W₁, e₁, C₁, hC₁, fun w ξ => ?_⟩
      have hψ : ¬ ψ w ξ := fun h => by obtain ⟨t, _⟩ := (h₂ w ξ).mp h; exact n₂ ⟨t⟩
      exact ⟨fun h => (h₁ w ξ).mp (h.resolve_right hψ), fun h => Or.inl ((h₁ w ξ).mpr h)⟩
  · -- φ is false everywhere: φ ∨ ψ is ψ
    refine ⟨W₂, e₂, C₂, hC₂, fun w ξ => ?_⟩
    have hφ : ¬ φ w ξ := fun h => by obtain ⟨t, _⟩ := (h₁ w ξ).mp h; exact n₁ ⟨t⟩
    exact ⟨fun h => (h₂ w ξ).mp (h.resolve_left hφ), fun h => Or.inr ((h₂ w ξ).mpr h)⟩

end Certifiability

/-! ## Positive closure -/

/-- **Verifiable claims are closed under the connectives of finite
    observation**, at a closed stratum and an admissible commitment, under
    the deployed verifier's premises (`Core.Parameters.Signature`:
    admissibility with the extension check decided in place of equality of
    committed values):

    1. under `∧`;
    2. under `∨`, where the stratum's checkers combine (`CertifiableOr`);
    3. under existential image along a relation `ρ` the stratum decides and
       that growth keeps in its target (`ρ w w'` and `w'` grows to `w''` give
       `ρ w w''`): the image of a certifiable claim is verifiable, monotone
       or not, since the image is monotone whatever the claim;
    4. under reindexing along a map of records the stratum admits and that
       carries growth to growth, into any commitment that meets those
       premises (`Certifiable.pull`, `Monotone.pull`).

    Each clause goes through the characterization: `∧` and `∨` keep
    certifiability (`certifiable_and`, `CertifiableOr`) and monotonicity
    (`and_monotone`, `or_monotone`); the image's checker takes the related
    record and the claim's certificate as its witness, and growth keeps the
    relation; a reindexed claim keeps both conditions along the map. -/
theorem verifiable_positive_closure {S : Stratum.{u}} (hS : S.Closed) {G : Growth R}
    {Comm : Type} {eR : S.Enc R} {eC : S.Enc Comm} (Γ : Commitment G Comm)
    (eπ : S.Enc Γ.VCProof) (hC : S.Fn eR eC Γ.C)
    (hVC : S.Dec (S.prod eC (S.prod eC eπ)) (fun p => Γ.VC p.1 p.2.1 p.2.2)) :
    (∀ φ ψ : R → X → Prop, Verifiable S eC Γ.C G.grow φ → Verifiable S eC Γ.C G.grow ψ →
      Verifiable S eC Γ.C G.grow (Claim.and φ ψ)) ∧
    (CertifiableOr S eR → ∀ φ ψ : R → X → Prop, Verifiable S eC Γ.C G.grow φ →
      Verifiable S eC Γ.C G.grow ψ → Verifiable S eC Γ.C G.grow (Claim.or φ ψ)) ∧
    (∀ ρ : R → R → Prop, S.Dec (S.prod eR eR) (fun p => ρ p.1 p.2) →
      (∀ w w' w'', ρ w w' → G.grow w' w'' → ρ w w'') →
      ∀ φ : R → X → Prop, Certifiable S eR φ →
        Verifiable S eC Γ.C G.grow (image ρ φ)) ∧
    (∀ {R' : Type} {G' : Growth R'} {Comm' : Type} {eR' : S.Enc R'} {eC' : S.Enc Comm'}
      (Γ' : Commitment G' Comm') (eπ' : S.Enc Γ'.VCProof), S.Fn eR' eC' Γ'.C →
      S.Dec (S.prod eC' (S.prod eC' eπ')) (fun p => Γ'.VC p.1 p.2.1 p.2.2) →
      ∀ f : R' → R, S.Fn eR' eR f → (∀ w w', G'.grow w w' → G.grow (f w) (f w')) →
      ∀ φ : R → X → Prop, Verifiable S eC Γ.C G.grow φ →
        Verifiable S eC' Γ'.C G'.grow (reindex f φ)) := by
  have hch := fun φ : R → X → Prop => characterization hS Γ eπ hC hVC φ
  refine ⟨fun φ ψ hφ hψ => ?_, fun hOr φ ψ hφ hψ => ?_, fun ρ hρ hup φ hφ => ?_,
    fun Γ' eπ' hC' hVC' f hf hfG φ hφ => ?_⟩
  · obtain ⟨hφc, hφm⟩ := (hch φ).mp hφ
    obtain ⟨hψc, hψm⟩ := (hch ψ).mp hψ
    exact (hch _).mpr ⟨certifiable_and hS hφc hψc, and_monotone hφm hψm⟩
  · obtain ⟨hφc, hφm⟩ := (hch φ).mp hφ
    obtain ⟨hψc, hψm⟩ := (hch ψ).mp hψ
    exact (hch _).mpr ⟨hOr _ _ _ hφc hψc, or_monotone hφm hψm⟩
  · obtain ⟨W, eW, Chk, hChk, hiff⟩ := hφ
    refine (hch _).mpr ⟨⟨R × W, S.prod eR eW, fun w' c => ρ c.1 w' ∧ Chk c.1 c.2, ?_,
      fun w' ξ => ⟨fun ⟨w, hr, h⟩ => ?_, fun ⟨⟨w, t⟩, hr, ht⟩ => ⟨w, hr, (hiff w ξ).mpr ⟨t, ht⟩⟩⟩⟩,
      fun w' w'' ξ ⟨w, hr, h⟩ hg => ⟨w, hup w w' w'' hr hg, h⟩⟩
    · exact hS.dec_and
        (hS.dec_comp (f := fun q : R × (R × W) => (q.2.1, q.1)) hρ
          (hS.fn_pair (hS.fn_comp hS.fn_fst hS.fn_snd) hS.fn_fst))
        (hS.dec_comp (f := fun q : R × (R × W) => (q.2.1, q.2.2)) hChk
          (hS.fn_pair (hS.fn_comp hS.fn_fst hS.fn_snd) (hS.fn_comp hS.fn_snd hS.fn_snd)))
    · obtain ⟨t, ht⟩ := (hiff w ξ).mp h
      exact ⟨(w, t), hr, ht⟩
  · obtain ⟨hc, hm⟩ := (hch φ).mp hφ
    exact (characterization hS Γ' eπ' hC' hVC' _).mpr
      ⟨Certifiable.pull hS hf hc, Monotone.pull f hfG hm⟩

/-! ## Over the cube of profiles -/

section Cube

variable {S : Stratum.{u}} (eR : S.Enc R) (eX : S.Enc X) (G : Growth R)

/-- Every bit `p` sets holds of `φ`: the profile may under-claim, never
    over-claim. -/
def Profile.Holds (p : Profile) (φ : R → X → Prop) : Prop :=
  (p.det = true → Determined φ) ∧ (p.given = true → CertifiableGiven S eR eX φ) ∧
    (p.mono = true → Monotone G φ)

/-- `p` is `φ`'s profile: each bit is set exactly when its condition holds. -/
def Profile.Exact (p : Profile) (φ : R → X → Prop) : Prop :=
  (Determined φ ↔ p.det = true) ∧ (CertifiableGiven S eR eX φ ↔ p.given = true) ∧
    (Monotone G φ ↔ p.mono = true)

variable {eR eX G}

/-- **`∧` is sound at the meet**, at every closed stratum. -/
theorem Profile.Holds.and (hS : S.Closed) {a b : Profile} {φ ψ : R → X → Prop}
    (ha : Profile.Holds eR eX G a φ) (hb : Profile.Holds eR eX G b ψ) :
    Profile.Holds eR eX G (a.meet b) (Claim.and φ ψ) := by
  obtain ⟨ad, ag, am⟩ := ha
  obtain ⟨bd, bg, bm⟩ := hb
  simp only [Profile.Holds, Profile.meet, Bool.and_eq_true]
  exact ⟨fun h => and_determined (ad h.1) (bd h.2),
    fun h => certifiable_and hS (ag h.1) (bg h.2), fun h => and_monotone (am h.1) (bm h.2)⟩

/-- **`∨` is sound at the meet**, at every stratum whose checkers over the
    record and the context combine. -/
theorem Profile.Holds.or (hOr : CertifiableOr S (S.prod eR eX)) {a b : Profile}
    {φ ψ : R → X → Prop} (ha : Profile.Holds eR eX G a φ) (hb : Profile.Holds eR eX G b ψ) :
    Profile.Holds eR eX G (a.meet b) (Claim.or φ ψ) := by
  obtain ⟨ad, ag, am⟩ := ha
  obtain ⟨bd, bg, bm⟩ := hb
  simp only [Profile.Holds, Profile.meet, Bool.and_eq_true]
  exact ⟨fun h => or_determined (ad h.1) (bd h.2), fun h => hOr _ _ _ (ag h.1) (bg h.2),
    fun h => or_monotone (am h.1) (bm h.2)⟩

/-- **`¬` is sound at `Profile.neg`**, at every stratum: it asserts only
    determination, which negation keeps. -/
theorem Profile.Holds.not {a : Profile} {φ : R → X → Prop} (ha : Profile.Holds eR eX G a φ) :
    Profile.Holds eR eX G a.neg (Claim.not φ) := by
  refine ⟨fun h => not_determined_iff.mpr (ha.1 h), fun h => ?_, fun h => ?_⟩ <;>
    simp [Profile.neg] at h

end Cube

/-! ## The conditions as bits -/

section Conditions

variable (S : Stratum.{u}) (eR : S.Enc R) (G : Growth R)

open Classical in
/-- A claim's three conditions, as bits: determined, certifiable at `S`,
    monotone along `G`. -/
noncomputable def conditions (φ : R → X → Prop) : Bool × Bool × Bool :=
  (decide (Determined φ), decide (Certifiable S eR φ), decide (Monotone G φ))

/-- **Negation has an exact rule once the summary records the negated
    claim's conditions**, at every stratum and growth, with no side
    condition. Over five bits, the claim's three and its negation's
    certifiability and monotonicity, the rule keeps determination
    (`not_determined_iff`) and swaps the last two pairs: double negation
    returns the claim. -/
theorem exact_not_rule :
    ∃ f : (Bool × Bool × Bool) × (Bool × Bool) → (Bool × Bool × Bool) × (Bool × Bool),
      ∀ φ : R → X → Prop,
        (conditions S eR G (Claim.not φ), (conditions S eR G (Claim.not (Claim.not φ))).2) =
          f (conditions S eR G φ, (conditions S eR G (Claim.not φ)).2) := by
  refine ⟨fun ⟨⟨d, c, m⟩, cn, mn⟩ => ⟨⟨d, cn, mn⟩, c, m⟩, fun φ => ?_⟩
  have hnn : Claim.not (Claim.not φ) = φ := by funext w ξ; exact propext Classical.not_not
  rw [hnn]
  simp only [conditions, Prod.mk.injEq, and_true]
  exact decide_eq_decide.mpr not_determined_iff

end Conditions

open Classical in
/-- **The connective rule is sound**, at every stratum and growth: for `∧` and
    `∨`, every bit both parts' conditions set is set in the compound's (the
    certifiability bit at a stratum closed under the connective: `S.Closed`
    for `∧`, `CertifiableOr` for `∨`); for `¬`, determination is kept
    exactly. Clearing certifiability and monotonicity under `¬` asserts
    nothing, so needs no clause. -/
theorem rule_sound (S : Stratum.{u}) (eR : S.Enc R) (G : Growth R) (φ ψ : R → X → Prop) :
    (((conditions S eR G φ).1 && (conditions S eR G ψ).1) = true →
        (conditions S eR G (Claim.and φ ψ)).1 = true) ∧
    (S.Closed → ((conditions S eR G φ).2.1 && (conditions S eR G ψ).2.1) = true →
        (conditions S eR G (Claim.and φ ψ)).2.1 = true) ∧
    (((conditions S eR G φ).2.2 && (conditions S eR G ψ).2.2) = true →
        (conditions S eR G (Claim.and φ ψ)).2.2 = true) ∧
    (((conditions S eR G φ).1 && (conditions S eR G ψ).1) = true →
        (conditions S eR G (Claim.or φ ψ)).1 = true) ∧
    (CertifiableOr S eR → ((conditions S eR G φ).2.1 && (conditions S eR G ψ).2.1) = true →
        (conditions S eR G (Claim.or φ ψ)).2.1 = true) ∧
    (((conditions S eR G φ).2.2 && (conditions S eR G ψ).2.2) = true →
        (conditions S eR G (Claim.or φ ψ)).2.2 = true) ∧
    (conditions S eR G (Claim.not φ)).1 = (conditions S eR G φ).1 := by
  simp only [conditions, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨fun h => and_determined h.1 h.2, fun hS h => certifiable_and hS h.1 h.2,
    fun h => and_monotone h.1 h.2, fun h => or_determined h.1 h.2,
    fun hO h => hO X φ ψ h.1 h.2, fun h => or_monotone h.1 h.2, ?_⟩
  exact decide_eq_decide.mpr not_determined_iff


/-! ## Atoms separate -/

section Atoms

/-- The point claim: true at the record `w₀` in the context `ξ₀`, and nowhere
    else. -/
def pointClaim (w₀ : R) (ξ₀ : X) : R → X → Prop := fun w ξ => w = w₀ ∧ ξ = ξ₀

/-- A claim conjoined with a point claim is determined exactly when the claim
    fails at the point: where it holds, the conjunction is the point claim,
    which another context falsifies; where it fails, the conjunction is false
    everywhere. -/
theorem and_pointClaim_determined_iff (hnt : ∃ ξ ξ' : X, ξ ≠ ξ') (φ : R → X → Prop)
    (w₀ : R) (ξ₀ : X) : Determined (Claim.and φ (pointClaim w₀ ξ₀)) ↔ ¬ φ w₀ ξ₀ := by
  obtain ⟨ξ₁, ξ₂, hne⟩ := hnt
  refine ⟨fun hd hφ => ?_, fun hφ w ξ ξ' => ?_⟩
  · obtain ⟨ξ', hξ'⟩ : ∃ ξ', ξ' ≠ ξ₀ := by
      by_cases h : ξ₁ = ξ₀
      · exact ⟨ξ₂, fun h' => hne (h.trans h'.symm)⟩
      · exact ⟨ξ₁, h⟩
    exact hξ' ((hd w₀ ξ₀ ξ').mp ⟨hφ, rfl, rfl⟩).2.2
  · constructor <;> rintro ⟨h, rfl, rfl⟩ <;> exact absurd h hφ

/-- A claim conjoined with a point claim is monotone exactly when the claim
    fails at the point, over a growth in which every record grows into another:
    the point claim is lost at the first such growth. -/
theorem and_pointClaim_monotone_iff (G : Growth R) (hgrow : ∀ w, ∃ w', G.grow w w' ∧ w' ≠ w)
    (φ : R → X → Prop) (w₀ : R) (ξ₀ : X) :
    Monotone G (Claim.and φ (pointClaim w₀ ξ₀)) ↔ ¬ φ w₀ ξ₀ := by
  refine ⟨fun hm hφ => ?_, ?_⟩
  · obtain ⟨w', hg, hne⟩ := hgrow w₀
    exact hne (hm w₀ w' ξ₀ ⟨hφ, rfl, rfl⟩ hg).2.1
  · rintro hφ w w' ξ ⟨h, rfl, rfl⟩ _
    exact absurd h hφ

/-- Two claims agree at every record and context when some bit of their
    conjunctions with every point claim agrees and reads off the claim's value
    there. -/
private theorem eq_of_pointwise {B : Type} {β : (R → X → Prop) → B}
    (bit : (R → X → Prop) → Prop) (g : B → B → Prop)
    (hg : ∀ φ ψ, bit (Claim.and φ ψ) ↔ g (β φ) (β ψ))
    (hpt : ∀ φ w₀ ξ₀, bit (Claim.and φ (pointClaim w₀ ξ₀)) ↔ ¬ φ w₀ ξ₀)
    {φ φ' : R → X → Prop} (h : β φ = β φ') : φ = φ' := by
  funext w₀ ξ₀
  have k : ¬ φ w₀ ξ₀ ↔ ¬ φ' w₀ ξ₀ :=
    (hpt φ w₀ ξ₀).symm.trans ((hg _ _).trans (h ▸ (hg _ _).symm) |>.trans (hpt φ' w₀ ξ₀))
  exact propext ⟨fun hx => Classical.byContradiction fun hn => k.mpr hn hx,
    fun hx => Classical.byContradiction fun hn => k.mp hn hx⟩

/-- **Atoms separate, for the determination bit of `∧`.** Over any context
    type with two distinct contexts, if a conjunction's determination is any
    function `g` of its parts' summaries `β`, into any type, then `β` is
    injective: the summary is the claim itself. -/
theorem and_det_summary_injective {B : Type} (hnt : ∃ ξ ξ' : X, ξ ≠ ξ')
    (β : (R → X → Prop) → B) (g : B → B → Prop)
    (hg : ∀ φ ψ, Determined (Claim.and φ ψ) ↔ g (β φ) (β ψ)) :
    Function.Injective β :=
  fun _ _ => eq_of_pointwise _ g hg (fun φ => and_pointClaim_determined_iff hnt φ)

/-- **Atoms separate, for the monotonicity bit of `∧`**, over any growth in
    which every record grows into another. -/
theorem and_mono_summary_injective {B : Type} (G : Growth R)
    (hgrow : ∀ w, ∃ w', G.grow w w' ∧ w' ≠ w) (β : (R → X → Prop) → B) (g : B → B → Prop)
    (hg : ∀ φ ψ, Monotone G (Claim.and φ ψ) ↔ g (β φ) (β ψ)) :
    Function.Injective β :=
  fun _ _ => eq_of_pointwise _ g hg (fun φ => and_pointClaim_monotone_iff G hgrow φ)

/-- **Atoms separate, for the determination bit of `∨`**, by duality: `φ ∨ ψ`
    is `¬(¬φ ∧ ¬ψ)`, negation keeps determination (`not_determined_iff`), and
    `¬φ` is a function of `φ`, so a summary determining `∨`'s bit yields one
    determining `∧`'s bit through `¬`. -/
theorem or_det_summary_injective {B : Type} (hnt : ∃ ξ ξ' : X, ξ ≠ ξ')
    (β : (R → X → Prop) → B) (g : B → B → Prop)
    (hg : ∀ φ ψ, Determined (Claim.or φ ψ) ↔ g (β φ) (β ψ)) :
    Function.Injective β := by
  have hnn : ∀ φ : R → X → Prop, Claim.not (Claim.not φ) = φ := fun φ => by
    funext w ξ; exact propext Classical.not_not
  have hdual : ∀ φ ψ : R → X → Prop,
      Claim.or φ ψ = Claim.not (Claim.and (Claim.not φ) (Claim.not ψ)) := fun φ ψ => by
    funext w ξ; exact propext (by simp only [Claim.or, Claim.and, Claim.not]; exact
      ⟨fun h ⟨h₁, h₂⟩ => h.elim h₁ h₂, fun h => Classical.byContradiction fun hn =>
        h ⟨fun h₁ => hn (Or.inl h₁), fun h₂ => hn (Or.inr h₂)⟩⟩)
  -- The summary `φ ↦ β ¬φ` determines `∧`'s bit, so it is injective.
  have hinj := and_det_summary_injective hnt (fun φ => β (Claim.not φ)) g fun φ ψ => by
    rw [← not_determined_iff, ← hnn φ, ← hnn ψ, ← hdual, hnn, hnn]
    exact hg _ _
  intro φ φ' h
  rw [← hnn φ, ← hnn φ'] at h
  have := hinj h
  rw [← hnn φ, ← hnn φ', this]

end Atoms

end Factoring
