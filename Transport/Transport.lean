import Core.Model
import Core.Axes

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

namespace Trichotomy.Transport

open EonEalm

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

/-! ## Erasure-pullback and the preservation theorem -/

variable (EntryR New : Type)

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

end Trichotomy.Transport
