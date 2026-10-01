import Core.Verification.AtTheLog
import Core.Operations.Reindex
import Core.Growth

/-!
# Transport — the R-conservation transport law

This law is stated directly in `Core`'s own `Record`/`Ext`/`Claim`/`Determined`/
`Monotone`, instantiated at two different entry types (`EntryR`, `EntryR'`) that
share one ambient `Context`:
`Context` is never touched by `R`, which is exactly what licenses sharing one
`Context` type parameter across both schemas rather than splitting it into a
separate parameter for each. The transport
law is a statement about **two** alphabets related by an inclusion (`R ⊑ R'`, pinned
as the coproduct `Entry_R' ≅ Entry_R ⊕ New`).
-/

namespace Transport

open Factoring

variable {Context : Type}

section CoproductExtension

/-! ## The coproduct extension `R ⊑ R'`

Pinned as `Entry_R' ≅ Entry_R ⊕ New` (an inclusion `ι : Entry_R ↪ Entry_R'`) — the
only reading under which the named levers (signer, cosign, revocation entries) are
"new entry kinds." -/

variable (EntryR New : Type)

/-- The enlarged alphabet `Entry_R'`. -/
abbrev EntryR' := EntryR ⊕ New

/-- The inclusion `ι : Entry_R ↪ Entry_R'`. -/
def iota : EntryR → EntryR' EntryR New := Sum.inl

/-- The record embedding `ι̂ : Record_R → Record_R'` — elementwise, preserves `++`
    for free (`List.map` always does). -/
def iotaHat (w : Record EntryR) : Record (EntryR' EntryR New) :=
  w.map (iota EntryR New)

/-- The erasure `π : Record_R' → Record_R` — strip `New`-tagged entries, map
    `Entry_R`-tagged ones back along `ι⁻¹` (trivial: they already are `Entry_R`
    values under `Sum.inl`). -/
def pi (w' : Record (EntryR' EntryR New)) : Record EntryR :=
  w'.filterMap fun e => match e with
    | Sum.inl a => some a
    | Sum.inr _ => none

theorem iotaHat_append (w u : Record EntryR) :
    iotaHat EntryR New (w ++ u) = iotaHat EntryR New w ++ iotaHat EntryR New u := by
  simp [iotaHat]

theorem pi_append (w' u' : Record (EntryR' EntryR New)) :
    pi EntryR New (w' ++ u') = pi EntryR New w' ++ pi EntryR New u' := by
  simp [pi, List.filterMap_append]

/-- `π` is `⊑`-order-preserving: `w' ⊑ w'' ⟹ π(w') ⊑ π(w'')` — the sole fact the
    preservation theorem below needs. -/
theorem pi_monotone_ext {w' w'' : Record (EntryR' EntryR New)}
    (h : w' ⊑ w'') : pi EntryR New w' ⊑ pi EntryR New w'' := by
  obtain ⟨u', hu'⟩ := h
  exact ⟨pi EntryR New u', by rw [hu', pi_append]⟩

/-- `ι̂` is `⊑`-order-preserving — the mirror of `pi_monotone_ext`, needed for the
    reflection direction below: embedding a pure-R extension along `ι̂` stays an
    extension after embedding. -/
theorem iotaHat_monotone_ext {w w' : Record EntryR}
    (h : w ⊑ w') : iotaHat EntryR New w ⊑ iotaHat EntryR New w' := by
  obtain ⟨u, hu⟩ := h
  exact ⟨iotaHat EntryR New u, by rw [hu, iotaHat_append]⟩

/-- **Reflection**: `π ∘ ι̂ = id` — erasing `New`-entries after embedding a
    pure-R record is the identity, since every embedded entry is `Sum.inl`. -/
theorem pi_iotaHat (w : Record EntryR) :
    pi EntryR New (iotaHat EntryR New w) = w := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [pi, iotaHat, iota] at ih ⊢; exact ih

end CoproductExtension

section Transports

/-! ## The two transports and the preservation theorem -/

variable (EntryR New : Type)

/-- **Restriction** `ρ : Claim_R' → Claim_R` — "what does the R'-claim say about
    pure-R records." Always exists; needs nothing beyond `ι̂`. -/
def rho (φ' : Claim (EntryR' EntryR New) Context) : Claim EntryR Context :=
  fun w ξ => φ' (iotaHat EntryR New w) ξ

/-- **Erasure-pullback** `φ ↦ φ∘π : Claim_R → Claim_R'` — needs the coproduct
    (`π`). -/
def erasurePullback (φ : Claim EntryR Context) : Claim (EntryR' EntryR New) Context :=
  fun w' ξ => φ (pi EntryR New w') ξ

/-- **Preservation, monotonicity half**: erasure-pullback can never destroy
    `Monotone`. -/
theorem erasurePullback_monotone {φ : Claim EntryR Context} (hm : Factoring.Monotone (prefixGrowth EntryR) φ) :
    Factoring.Monotone (prefixGrowth (EntryR' EntryR New)) (erasurePullback EntryR New φ) :=
  Monotone.pull (pi EntryR New) (fun _ _ => pi_monotone_ext EntryR New) hm

/-- **Preservation, determination half**: erasure-pullback inherits `Determined` for
    free — `π` never touches `ξ`. -/
theorem erasurePullback_determined {φ : Claim EntryR Context} (hd : Factoring.Determined φ) :
    Factoring.Determined (erasurePullback EntryR New φ) :=
  Determined.pull (pi EntryR New) hd

/-! ## Reflection — Neutral cures are uninhabited off the complexity axis

Erasure-pullback is reindexing along `π`, and `π ∘ ι̂ = id` (`pi_iotaHat`) makes
`ι̂` a section of it, so it reflects determination and monotonicity as well as
preserving them: `Factoring.reflect`, with stability along `ι̂` from
`Factoring.Determined.pull` and from `Factoring.Monotone.pull` at
`iotaHat_monotone_ext`. -/

/-- **Reflection, monotonicity half**: if the erasure-pullback of `φ` is `Monotone`,
    so was `φ` — the converse of `erasurePullback_monotone`, by reflection
    along the section `ι̂` of `π` (`pi_iotaHat`), which preserves `⊑`
    (`iotaHat_monotone_ext`). -/
theorem erasurePullback_reflects_monotone {φ : Claim EntryR Context}
    (hrefl : Factoring.Monotone (prefixGrowth (EntryR' EntryR New)) (erasurePullback EntryR New φ)) : Factoring.Monotone (prefixGrowth EntryR) φ :=
  reflect _ _ (pi EntryR New) (iotaHat EntryR New) (pi_iotaHat EntryR New)
    (fun _ h => Monotone.pull (iotaHat EntryR New) (fun _ _ => iotaHat_monotone_ext EntryR New) h)
    hrefl

/-- **Reflection, determination half**: if the erasure-pullback of `φ` is
    `Determined`, so was `φ` — by reflection along the section `ι̂` of `π`
    (`pi_iotaHat`). -/
theorem erasurePullback_reflects_determined {φ : Claim EntryR Context}
    (hrefl : Factoring.Determined (erasurePullback EntryR New φ)) : Factoring.Determined φ :=
  reflect _ _ (pi EntryR New) (iotaHat EntryR New) (pi_iotaHat EntryR New)
    (fun _ h => Determined.pull (iotaHat EntryR New) h) hrefl

/-- Erasure-pullback preserves AND reflects `Monotone` — a π-coherent claim's
    monotonicity status is exactly its pre-image's, in both directions. -/
theorem erasurePullback_monotone_iff {φ : Claim EntryR Context} :
    Factoring.Monotone (prefixGrowth (EntryR' EntryR New)) (erasurePullback EntryR New φ) ↔ Factoring.Monotone (prefixGrowth EntryR) φ :=
  ⟨erasurePullback_reflects_monotone EntryR New, erasurePullback_monotone EntryR New⟩

/-- Erasure-pullback preserves AND reflects `Determined` — a π-coherent claim's
    determination status is exactly its pre-image's, in both directions. -/
theorem erasurePullback_determined_iff {φ : Claim EntryR Context} :
    Factoring.Determined (erasurePullback EntryR New φ) ↔ Factoring.Determined φ :=
  ⟨erasurePullback_reflects_determined EntryR New, erasurePullback_determined EntryR New⟩

/-- **Neutral cannot cure**: since erasure-pullback both preserves and reflects
    determination and monotonicity, a Neutral (π-coherent) move cannot turn a
    `¬Determined` or `¬Monotone` claim into a fixed one — a π-coherent `φ' = φ∘π`
    inherits every determination and monotonicity failure of `φ` exactly, so a
    Neutral "cure" is uninhabited for those two axes; every genuine cure for them is
    entailment-shaped, never Neutral. -/
theorem neutral_cannot_cure {φ : Claim EntryR Context} :
    (¬ Factoring.Determined φ → ¬ Factoring.Determined (erasurePullback EntryR New φ)) ∧
    (¬ Factoring.Monotone (prefixGrowth EntryR) φ → ¬ Factoring.Monotone (prefixGrowth (EntryR' EntryR New)) (erasurePullback EntryR New φ)) :=
  ⟨fun h hc => h ((erasurePullback_determined_iff EntryR New).mp hc),
   fun h hc => h ((erasurePullback_monotone_iff EntryR New).mp hc)⟩

end Transports

section DestroysCase

/-! ## The destroys-case, correctly typed: a concrete `φ'` that is `ρ`-coherent but
provably NOT `π`-coherent. -/

variable {EntryR : Type} (e : EntryR)

/-- New-kind alphabet for this lever: a revocation entry names which existing entry
    it revokes — one revocation kind per `EntryR` value. -/
abbrev Revoke (EntryR : Type) := EntryR

/-- `φ'` over R': "`e` is present and has never been revoked" — simplified to "no
    revocation of `e` anywhere in `w'`" (sufficient to exhibit the non-monotonicity
    the destroys-case names; the "later than last occurrence" reading only makes the
    failure easier to witness, never harder). -/
def revokedClaim (w' : Record (EntryR' EntryR (Revoke EntryR))) (_ : Context) : Prop :=
  Sum.inl e ∈ w' ∧ Sum.inr e ∉ w'

/-- **ρ-coherent**: at `w' = ι̂(w)` (no revocation entries at all — every embedded
    entry is `Sum.inl`), `φ'` collapses to exactly `φ`. -/
theorem revokedClaim_rho_coherent (w : Record EntryR) (ξ : Context) :
    revokedClaim e (iotaHat EntryR (Revoke EntryR) w) ξ ↔ present Context e w ξ := by
  simp only [revokedClaim, present, iotaHat, iota, List.mem_map]
  constructor
  · rintro ⟨⟨a, ha, haa⟩, -⟩
    cases haa
    exact ha
  · intro hin
    refine ⟨⟨e, hin, rfl⟩, ?_⟩
    rintro ⟨a, -, h⟩
    simp at h

/-- The witness record `[ι e]` — `e` present, nothing revoked yet. -/
def revokedWitness : Record (EntryR' EntryR (Revoke EntryR)) := [Sum.inl e]

/-- Extending the witness by a single revocation of `e`. -/
def revokedExtended : Record (EntryR' EntryR (Revoke EntryR)) :=
  revokedWitness e ++ [Sum.inr e]

theorem revokedWitness_ext_revokedExtended :
    revokedWitness e ⊑ revokedExtended e := ⟨[Sum.inr e], rfl⟩

/-- **NOT π-coherent**: `φ'` is not `Monotone` — the witness record has `e`
    present-and-unrevoked, but appending a single revocation of `e` flips it false.
    By the preservation theorem, `φ ∘ π` (erasure-pullback of the monotone
    `present`) IS `Monotone`; hence `φ' ≠ φ ∘ π`, the destroys-case's exact
    typing (ρ-coherent, not π-coherent). -/
theorem revokedClaim_not_monotone (ξ : Context) :
    ¬ Factoring.Monotone (prefixGrowth (EntryR' EntryR (Revoke EntryR))) (revokedClaim (EntryR := EntryR) (Context := Context) e) := by
  intro hmono
  have hwit : revokedClaim e (revokedWitness e) ξ := by
    constructor
    · simp [revokedWitness]
    · simp [revokedWitness]
  have hext := hmono (revokedWitness e) (revokedExtended e) ξ hwit
    (revokedWitness_ext_revokedExtended e)
  have hnotrevoked := hext.2
  exact hnotrevoked (by simp [revokedExtended])

/-- **The destroys-case, as a theorem**: `revokedClaim e` is ρ-coherent with
    `present Context e` (previous lemma) yet not equal to its erasure-pullback, since
    the erasure-pullback of a `Monotone` claim is always `Monotone` (the
    preservation theorem) while `revokedClaim e` provably is not. -/
theorem revokedClaim_not_pi_coherent (Context : Type) (ξ : Context) :
    revokedClaim (EntryR := EntryR) (Context := Context) e ≠
      erasurePullback EntryR (Revoke EntryR) (present Context e) := by
  intro heq
  have : Factoring.Monotone (prefixGrowth (EntryR' EntryR (Revoke EntryR))) (revokedClaim (EntryR := EntryR) (Context := Context) e) := by
    rw [heq]
    exact erasurePullback_monotone EntryR (Revoke EntryR) (present_monotone e)
  exact revokedClaim_not_monotone e ξ this

end DestroysCase

end Transport
