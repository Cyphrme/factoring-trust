import Core.Model
import Core.Axes

/-!
# Transport — the R-conservation transport law

`RecordOf`/`ExtOf`/`ClaimOf`/`DeterminedOf`/`MonotoneOf` used to be a parameterized
copy of `Core.Model`'s records/extension order and `Core.Axes`'s determination/
monotonicity, generic over an abstract entry-type argument instead of `Core`'s
single fixed `Entry` axiom — needed only because `Core` was not itself generic over
its entry alphabet. `Core` is generic now, so this law is stated directly in
`Core`'s own `Record`/`Ext`/`Claim`/`Determined`/`Monotone`, instantiated at two
different entry types (`EntryR`, `EntryR'`) that share one ambient `Context`:
`Context` is never touched by `R`, which is exactly what licenses sharing the one
`Context` type across both schemas rather than parameterizing it too. The transport
law is a statement about **two** alphabets related by an inclusion (`R ⊑ R'`, pinned
as the coproduct `Entry_R' ≅ Entry_R ⊕ New`).
-/

namespace Trichotomy.Transport

open EonEalm

variable {Context : Type}

/-! ## The extension order, restated over `Core.Model`'s own `Ext`

`extOf_refl`/`extOf_trans` no longer prove anything `Core.Model.ext_refl`/
`ext_trans` doesn't already — kept under their own names since nothing in this
item's scope licenses cutting them, applied directly to `Core`'s `Ext`. -/

theorem extOf_refl {E : Type} (w : Record E) : w ⊑ w := ext_refl w

theorem extOf_trans {E : Type} {w w' w'' : Record E} (h1 : w ⊑ w') (h2 : w' ⊑ w'') :
    w ⊑ w'' :=
  ext_trans h1 h2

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
theorem erasurePullback_monotone {φ : Claim EntryR Context} (hm : Monotone φ) :
    Monotone (erasurePullback EntryR New φ) := by
  intro w' w'' ξ hφ hext
  exact hm (pi EntryR New w') (pi EntryR New w'') ξ hφ (pi_monotone_ext EntryR New hext)

/-- **Preservation, determination half**: erasure-pullback inherits `Determined` for
    free — `π` never touches `ξ`. -/
theorem erasurePullback_determined {φ : Claim EntryR Context} (hd : Determined φ) :
    Determined (erasurePullback EntryR New φ) :=
  fun w' ξ ξ' => hd (pi EntryR New w') ξ ξ'

/-! ## Reflection — Neutral cures are uninhabited off the complexity axis

`π ∘ ι̂ = id` (`pi_iotaHat`) means erasure-pullback does not merely preserve
`Determined`/`Monotone` — it *reflects* their failure too: pull a witness back along
`ι̂`, run the preservation-direction argument on it, then erase along `π ∘ ι̂ = id` to
land exactly where it started. -/

/-- **Reflection, monotonicity half**: if the erasure-pullback of `φ` is `Monotone`,
    so was `φ` — the converse of `erasurePullback_monotone`, via `ι̂`'s
    order-preservation (`iotaHat_monotone_ext`) and the section `π ∘ ι̂ = id`
    (`pi_iotaHat`). -/
theorem erasurePullback_reflects_monotone {φ : Claim EntryR Context}
    (hrefl : Monotone (erasurePullback EntryR New φ)) : Monotone φ := by
  intro w w' ξ hφ hext
  -- The `have`'s type ascription unfolds `erasurePullback` by defeq (delta+beta
  -- only — no induction, valid for a free variable); the further reduction
  -- `pi (iotaHat _) = _` is `pi_iotaHat`, a proved equality (by induction), not
  -- defeq, so it needs an explicit `rw`.
  have h1 : erasurePullback EntryR New φ (iotaHat EntryR New w) ξ := by
    show φ (pi EntryR New (iotaHat EntryR New w)) ξ
    rwa [pi_iotaHat]
  have h2 : φ (pi EntryR New (iotaHat EntryR New w')) ξ :=
    hrefl (iotaHat EntryR New w) (iotaHat EntryR New w') ξ h1
      (iotaHat_monotone_ext EntryR New hext)
  rwa [pi_iotaHat] at h2

/-- **Reflection, determination half**: if the erasure-pullback of `φ` is
    `Determined`, so was `φ` — instantiate at `ι̂ w` and erase back via
    `π ∘ ι̂ = id`. -/
theorem erasurePullback_reflects_determined {φ : Claim EntryR Context}
    (hrefl : Determined (erasurePullback EntryR New φ)) : Determined φ := by
  intro w ξ ξ'
  -- Ascribed type unfolds `erasurePullback` by defeq (delta+beta); `at` doesn't
  -- apply to `show`, so the unfold is done via the `have`'s type annotation
  -- instead, then `pi_iotaHat` closes the rest by `rw`.
  have h : φ (pi EntryR New (iotaHat EntryR New w)) ξ ↔
      φ (pi EntryR New (iotaHat EntryR New w)) ξ' :=
    hrefl (iotaHat EntryR New w) ξ ξ'
  rwa [pi_iotaHat] at h

/-- Erasure-pullback preserves AND reflects `Monotone` — a π-coherent claim's
    monotonicity status is exactly its pre-image's, in both directions. -/
theorem erasurePullback_monotone_iff {φ : Claim EntryR Context} :
    Monotone (erasurePullback EntryR New φ) ↔ Monotone φ :=
  ⟨erasurePullback_reflects_monotone EntryR New, erasurePullback_monotone EntryR New⟩

/-- Erasure-pullback preserves AND reflects `Determined` — a π-coherent claim's
    determination status is exactly its pre-image's, in both directions. -/
theorem erasurePullback_determined_iff {φ : Claim EntryR Context} :
    Determined (erasurePullback EntryR New φ) ↔ Determined φ :=
  ⟨erasurePullback_reflects_determined EntryR New, erasurePullback_determined EntryR New⟩

/-- **Neutral cannot cure**: since erasure-pullback both preserves and reflects
    determination and monotonicity, a Neutral (π-coherent) move cannot turn a
    `¬Determined` or `¬Monotone` claim into a fixed one — a π-coherent `φ' = φ∘π`
    inherits every determination and monotonicity failure of `φ` exactly, so a
    Neutral "cure" is uninhabited for those two axes; every genuine cure for them is
    entailment-shaped, never Neutral. -/
theorem neutral_cannot_cure {φ : Claim EntryR Context} :
    (¬ Determined φ → ¬ Determined (erasurePullback EntryR New φ)) ∧
    (¬ Monotone φ → ¬ Monotone (erasurePullback EntryR New φ)) :=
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

/-- `φ` over R: "`e` is present." Trivially `Determined` (`ξ` unused) and `Monotone`
    (list-append never removes a membership witness) — the monotone-determined
    cell. -/
def presentClaim (Context : Type) : Claim EntryR Context := fun w _ => e ∈ w

theorem presentClaim_determined (Context : Type) : Determined (presentClaim e Context) :=
  fun _ _ _ => Iff.rfl

theorem presentClaim_monotone (Context : Type) : Monotone (presentClaim e Context) := by
  rintro w w' _ hφ ⟨u, rfl⟩
  exact List.mem_append_left u hφ

/-- `φ'` over R': "`e` is present and has never been revoked" — simplified to "no
    revocation of `e` anywhere in `w'`" (sufficient to exhibit the non-monotonicity
    the destroys-case names; the "later than last occurrence" reading only makes the
    failure easier to witness, never harder). -/
def revokedClaim (w' : Record (EntryR' EntryR (Revoke EntryR))) (_ : Context) : Prop :=
  Sum.inl e ∈ w' ∧ Sum.inr e ∉ w'

/-- **ρ-coherent**: at `w' = ι̂(w)` (no revocation entries at all — every embedded
    entry is `Sum.inl`), `φ'` collapses to exactly `φ`. -/
theorem revokedClaim_rho_coherent (w : Record EntryR) (ξ : Context) :
    revokedClaim e (iotaHat EntryR (Revoke EntryR) w) ξ ↔ presentClaim e Context w ξ := by
  simp only [revokedClaim, presentClaim, iotaHat, iota, List.mem_map]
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
    `presentClaim`) IS `Monotone`; hence `φ' ≠ φ ∘ π`, the destroys-case's exact
    typing (ρ-coherent, not π-coherent). -/
theorem revokedClaim_not_monotone (ξ : Context) :
    ¬ Monotone (revokedClaim (EntryR := EntryR) (Context := Context) e) := by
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
    `presentClaim e` (previous lemma) yet not equal to its erasure-pullback, since
    the erasure-pullback of a `Monotone` claim is always `Monotone` (the
    preservation theorem) while `revokedClaim e` provably is not. -/
theorem revokedClaim_not_pi_coherent (Context : Type) (ξ : Context) :
    revokedClaim (EntryR := EntryR) (Context := Context) e ≠
      erasurePullback EntryR (Revoke EntryR) (presentClaim e Context) := by
  intro heq
  have : Monotone (revokedClaim (EntryR := EntryR) (Context := Context) e) := by
    rw [heq]
    exact erasurePullback_monotone EntryR (Revoke EntryR) (presentClaim_monotone e Context)
  exact revokedClaim_not_monotone e ξ this

end DestroysCase

section GenuinePayoff

/-! ## The genuine EON/EALM payoff

Before `Core` was generic, this section's theorem bridged the parameterized copy at
`EntryR := EonEalm.Entry` to the paper's fixed-`Entry` axiom, via the
`*_entry_eq` bridges `Transport/Transport.lean` used to carry — a genuine
specialization, since `Entry` named one fixed axiomatized type among the many
`EntryR` this file's laws hold for generically. `Core.Model.Entry` is a bare
parameter now, not a fixed axiom to specialize to, so there is no longer a
distinguished `Entry` for this theorem to single out: what it states is the
identical fact `erasurePullback_determined_iff`/`_monotone_iff` already state for
*every* `EntryR`, merely read with the bound type variable spelled `Entry`. Kept
under its own name since nothing in this item's scope licenses cutting it — only
its types change, from the fixed axiom to a universally quantified parameter, the
same change every other declaration in this development underwent. -/

/-- **Transport applies to genuine EON/EALM claims**: for any real `φ :
    EonEalm.Claim Entry Context`, erasure-pullback along the coproduct extension
    `Entry ⊕ New` both preserves and reflects `EonEalm.Determined` and
    `EonEalm.Monotone` — the destroys-case (`revokedClaim_not_pi_coherent`) is the
    demonstration that this is the tightest true statement: preserved for
    π-coherent claims, and NOT provable for the wider ρ-coherent class the
    destroys-case inhabits. -/
theorem transport_applies_to_eonEalm {Entry : Type} (New : Type) {φ : Claim Entry Context} :
    (Determined (erasurePullback Entry New φ) ↔ Determined φ) ∧
    (Monotone (erasurePullback Entry New φ) ↔ Monotone φ) :=
  ⟨erasurePullback_determined_iff Entry New, erasurePullback_monotone_iff Entry New⟩

end GenuinePayoff

end Trichotomy.Transport
