import Core.Carrying.Image
import Core.Carrying.Equivocation
import Core.Owed.NonCrossing
import Core.Parameters.AtTheLog

/-!
# Part 5, at the log

**Conservation at the log.** The record of entries extended with entries of
new kinds is the coproduct alphabet `EntryR ⊕ New`. Erasing the new entries
(`pi`) is a growth map with a section, the embedding `iotaHat`
(`pi_iotaHat`), so the erasure pullback of a claim, `φ ∘ π`, is determined
and monotone exactly when `φ` is (`erasurePullback_determined_iff`,
`erasurePullback_monotone_iff`, Conservation at that retraction): a neutral
extension cannot cure (`neutral_cannot_cure`). A claim that is only restricted
to the old entries, not pulled back along the erasure, can lose monotonicity:
a revocation entry of a new kind does it (`revokedClaim_not_pi_coherent`).

**The lift at the log.** Appending erases nothing
(`prefix_erases_nothing`), so the lift and its schemes are monotone and
enduring there; the negated lift is not monotone (`not_lift_not_monotone`).

**Equivocation at the log.** Two views of one log are consistent when one is
a prefix of the other (`viewsConsistent`), and prefixes of one record are
consistent (`prefix_consistent_below`), so disagreement, once real, is
permanent (`divergence_permanent`). Held in one record split by a tag, the
two halves' disagreement is monotone (`splitDiverge_monotone`) and has an
enduring scheme (`divergence_enduring`); their agreement is not monotone
(`splitClaim_not_monotone`), so it is verifiable only as a snapshot
(`splitClaim_snapshot`, `no_enduring_scheme_for_view_consistency`). From one
view alone, agreement is not determined, and no verifier of any power
decides it (`oneView_agreement_no_scheme`). The joint record that interleaves
two separate views (`JointRecord`) shows the same instability at a
two-element alphabet (`jointConsistent_not_monotone`).
-/

namespace Factoring

section Coproduct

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

/-- Erasure-pullback preserves AND reflects `Monotone`: Conservation at the
    retraction `π ∘ ι̂ = id`, both maps preserving `⊑`. -/
theorem erasurePullback_monotone_iff {φ : Claim EntryR Context} :
    Factoring.Monotone (prefixGrowth (EntryR' EntryR New)) (erasurePullback EntryR New φ) ↔ Factoring.Monotone (prefixGrowth EntryR) φ :=
  conservation_monotone_iff (pi EntryR New) (iotaHat EntryR New) (pi_iotaHat EntryR New)
    (fun _ _ => pi_monotone_ext EntryR New) (fun _ _ => iotaHat_monotone_ext EntryR New)

/-- Erasure-pullback preserves AND reflects `Determined`: Conservation at the
    retraction `π ∘ ι̂ = id`. -/
theorem erasurePullback_determined_iff {φ : Claim EntryR Context} :
    Factoring.Determined (erasurePullback EntryR New φ) ↔ Factoring.Determined φ :=
  conservation_determined_iff (pi EntryR New) (iotaHat EntryR New) (pi_iotaHat EntryR New)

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

end Coproduct

section Lift

variable {Context : Type}

/-- Appending erases nothing: the log's growth keeps every entry. -/
theorem prefix_erases_nothing {Entry : Type} : ErasesNothing (prefixGrowth Entry) :=
  fun _ _ ⟨u, h⟩ _ he => h ▸ List.mem_append_left u he

variable [Nonempty Context]

/-- Negation does not lift: "no recorded A snapshot satisfies ψ" is not monotone in B. -/
theorem not_lift_not_monotone :
    ∃ (embed : Record Unit → Record Unit) (ψ : Record Unit → Prop),
      ¬ Factoring.Monotone (prefixGrowth (Record Unit)) (fun (wB : Record (Record Unit)) (_ : Context) => ¬ lift embed id ψ wB) := by
  refine ⟨id, fun _ => True, fun hm => ?_⟩
  have := hm [] [[]] (Classical.ofNonempty) (fun ⟨_, hm, _⟩ => by simp at hm) ⟨[[]], rfl⟩
  exact this ⟨[], by simp, [], rfl, trivial⟩


end Lift

section SplitView

variable {Entry Context : Type}

variable {E : Type}

/-- Two views are consistent iff one extends the other — `⊑` (`Ext`), the
    meta-record analogue of a Merkle consistency proof. -/
def viewsConsistent (w₁ w₂ : Record E) : Prop := w₁ ⊑ w₂ ∨ w₂ ⊑ w₁

/-- Shared step for `divergence_permanent`'s two symmetric halves: given
    `w' ++ u' = (w ++ u) ++ u''` for some `u''` (i.e. `(w ++ u) ⊑ (w' ++ u')`
    after re-associating), `w` and `w'` are themselves consistent — whichever
    is the (weakly) shorter is a prefix of the other, via take-of-append-left
    (`List.take_left`) once the shorter side's take ignores the longer
    side's tail (`List.take_append_of_le_length`). -/
private theorem consistent_of_ext_append {w w' : Record E} {u u' u'' : List E}
    (hu : w' ++ u' = (w ++ u) ++ u'') : viewsConsistent w w' := by
  rw [List.append_assoc] at hu
  by_cases hle : w.length ≤ w'.length
  · left
    have h1 : w'.take w.length = w := by
      rw [← List.take_append_of_le_length hle, hu, List.take_left]
    refine ⟨w'.drop w.length, ?_⟩
    calc w' = w'.take w.length ++ w'.drop w.length := (List.take_append_drop _ _).symm
      _ = w ++ w'.drop w.length := by rw [h1]
  · right
    have hle' : w'.length ≤ w.length := Nat.le_of_not_le hle
    have h1 : w.take w'.length = w' := by
      rw [← List.take_append_of_le_length hle', ← hu, List.take_left]
    refine ⟨w.drop w'.length, ?_⟩
    calc w = w.take w'.length ++ w.drop w'.length := (List.take_append_drop _ _).symm
      _ = w' ++ w.drop w'.length := by rw [h1]

/-- **`divergence_permanent`**: once two views disagree, no further
    extension of either can reconcile them — equivocation, once real, is
    permanent. -/
theorem divergence_permanent {w₁ w₂ : Record E} (hdiv : ¬ viewsConsistent w₁ w₂) :
    ∀ u₁ u₂ : List E, ¬ viewsConsistent (w₁ ++ u₁) (w₂ ++ u₂) := by
  intro u₁ u₂ hcons
  apply hdiv
  rcases hcons with ⟨u, hu⟩ | ⟨u, hu⟩
  · exact consistent_of_ext_append hu
  · exact (consistent_of_ext_append hu).symm

/-- **`consistency_flips`** — the non-monotonicity witness: the empty views
    are (trivially) consistent, but extending them by one entry each —
    `[true]` vs. `[false]` — is not; they diverge at index 0. Over `E :=
    Bool`, the two-element alphabet `divergence_permanent` needs. -/
theorem consistency_flips :
    viewsConsistent ([] : Record Bool) [] ∧
      ¬ viewsConsistent (([] : Record Bool) ++ [true]) ([] ++ [false]) := by
  refine ⟨Or.inl ⟨[], rfl⟩, ?_⟩
  rintro (⟨u, hu⟩ | ⟨u, hu⟩) <;> simp at hu

/-! ## The joint-record encoding of view consistency

`viewsConsistent` above is a relation between two separate records; `Monotone` is
never instantiated at it, and `consistency_flips` exhibits a flip in that relation,
not a monotonicity failure for any claim in this model's own `Claim` type. The fix:
interleave both views' entries into one record, each tagged by which view produced
it, so extending the joint record corresponds exactly to extending one view. -/

/-- A joint entry: an original entry from view one (`Sum.inl`) or view two
    (`Sum.inr`). The tag is the whole interface — which view "means" is not
    modeled, exactly as `refutes` is left abstract in `Log.QueryProof`. -/
abbrev Joint (E : Type) := E ⊕ E

/-- The joint record: the actual chronological interleaving of both views'
    entries. -/
abbrev JointRecord (E : Type) := Record (Joint E)

/-- View one's projection: the `Sum.inl`-tagged entries, in order. -/
def proj1 {E : Type} (w' : JointRecord E) : Record E :=
  w'.filterMap fun e => match e with
    | Sum.inl a => some a
    | Sum.inr _ => none

/-- View two's projection: the `Sum.inr`-tagged entries, in order. -/
def proj2 {E : Type} (w' : JointRecord E) : Record E :=
  w'.filterMap fun e => match e with
    | Sum.inl _ => none
    | Sum.inr a => some a

theorem proj1_append {E : Type} (w' u' : JointRecord E) :
    proj1 (w' ++ u') = proj1 w' ++ proj1 u' := by
  simp [proj1, List.filterMap_append]

theorem proj2_append {E : Type} (w' u' : JointRecord E) :
    proj2 (w' ++ u') = proj2 w' ++ proj2 u' := by
  simp [proj2, List.filterMap_append]

/-- **Projection law, view one**: appending a single `Sum.inl`-tagged entry to
    the joint record extends `proj1` by exactly that entry and leaves `proj2`
    untouched — extension of the joint record IS extension of one view. -/
theorem proj1_ext_of_append_inl {E : Type} (w' : JointRecord E) (a : E) :
    proj1 (w' ++ [Sum.inl a]) = proj1 w' ++ [a] ∧ proj2 (w' ++ [Sum.inl a]) = proj2 w' := by
  constructor
  · simp [proj1]
  · simp [proj2]

/-- **Projection law, view two**: the mirror of `proj1_ext_of_append_inl`. -/
theorem proj2_ext_of_append_inr {E : Type} (w' : JointRecord E) (a : E) :
    proj2 (w' ++ [Sum.inr a]) = proj2 w' ++ [a] ∧ proj1 (w' ++ [Sum.inr a]) = proj1 w' := by
  constructor
  · simp [proj2]
  · simp [proj1]

/-- The canonical joint record recovering two given views: every view-one entry
    tagged `Sum.inl`, then every view-two entry tagged `Sum.inr`. -/
def toJoint {E : Type} (w₁ w₂ : Record E) : JointRecord E :=
  w₁.map Sum.inl ++ w₂.map Sum.inr

/-- Folding an all-`none` measure over any list is empty — the shared step both
    `toJoint` recovery proofs need for the tag they discard. -/
private theorem filterMap_const_none {α β : Type} (l : List α) :
    List.filterMap (fun (_ : α) => (none : Option β)) l = [] := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- **Recovery, view one**: `proj1` undoes `toJoint`'s view-one half. Via
    `List.filterMap_map`, `proj1 ∘ (·.map Sum.inl)` collapses to `filterMap some`
    (`List.filterMap_some`), and `proj1 ∘ (·.map Sum.inr)` collapses to
    `filterMap (fun _ => none)` (`filterMap_const_none`). -/
theorem toJoint_proj1 {E : Type} (w₁ w₂ : Record E) : proj1 (toJoint w₁ w₂) = w₁ := by
  show proj1 (w₁.map (Sum.inl : E → Joint E) ++ w₂.map (Sum.inr : E → Joint E)) = w₁
  rw [proj1_append]
  have h1 : proj1 (w₁.map (Sum.inl : E → Joint E)) = w₁ := by
    show List.filterMap (fun e : Joint E => match e with
        | Sum.inl a => some a
        | Sum.inr _ => none) (w₁.map (Sum.inl : E → Joint E)) = w₁
    rw [List.filterMap_map]
    exact List.filterMap_some
  have h2 : proj1 (w₂.map (Sum.inr : E → Joint E)) = [] := by
    show List.filterMap (fun e : Joint E => match e with
        | Sum.inl a => some a
        | Sum.inr _ => none) (w₂.map (Sum.inr : E → Joint E)) = []
    rw [List.filterMap_map]
    exact filterMap_const_none w₂
  rw [h1, h2, List.append_nil]

/-- **Recovery, view two**: the mirror. -/
theorem toJoint_proj2 {E : Type} (w₁ w₂ : Record E) : proj2 (toJoint w₁ w₂) = w₂ := by
  show proj2 (w₁.map (Sum.inl : E → Joint E) ++ w₂.map (Sum.inr : E → Joint E)) = w₂
  rw [proj2_append]
  have h1 : proj2 (w₁.map (Sum.inl : E → Joint E)) = [] := by
    show List.filterMap (fun e : Joint E => match e with
        | Sum.inl _ => none
        | Sum.inr a => some a) (w₁.map (Sum.inl : E → Joint E)) = []
    rw [List.filterMap_map]
    exact filterMap_const_none w₁
  have h2 : proj2 (w₂.map (Sum.inr : E → Joint E)) = w₂ := by
    show List.filterMap (fun e : Joint E => match e with
        | Sum.inl _ => none
        | Sum.inr a => some a) (w₂.map (Sum.inr : E → Joint E)) = w₂
    rw [List.filterMap_map]
    exact List.filterMap_some
  rw [h1, h2, List.nil_append]

/-- **`jointConsistentClaim`** — view consistency as a genuine `Claim` over the
    joint record rather than a relation between two views, so `Monotone` has
    a real term of the model's own `Claim` to be instantiated (or refuted) at. -/
def jointConsistentClaim {E : Type} : Claim (Joint E) Context :=
  fun w' _ => viewsConsistent (proj1 w') (proj2 w')

theorem jointConsistent_determined {E : Type} :
    Factoring.Determined (jointConsistentClaim (Context := Context) (E := E)) :=
  fun _ _ _ => Iff.rfl

/-- **The flip, at a convenience two-element alphabet.** `jointConsistentClaim`
    is `Claim (Joint E) Context` — Core's own generic `Claim`, since
    `Record`/`Claim`/`Determined`/`Monotone` all take their alphabet as a
    genuine parameter. What this witness IS specific to is which alphabet it
    is instantiated at: `E := Bool`, i.e. `Claim (Bool ⊕ Bool) Context`, chosen
    purely for convenience — `divergence_permanent`/`consistency_flips` need a
    genuinely two-element alphabet (over a unary one, prefix is a total
    order and two views never diverge), and `Bool` is the
    smallest one, not this development's own `Entry` parameter. The
    tag-split witness below (`splitClaim`) reaches the same instability
    directly over `Entry`, without switching alphabets.

    The proof itself: the joint record for two empty views is consistent
    (trivially); appending one `Sum.inl true` and one `Sum.inr false` (the
    same divergent pair `consistency_flips` uses) breaks it. This is
    `¬ Monotone jointConsistentClaim`, not merely a relation flip — the
    defect `consistency_flips` alone could not close. -/
theorem jointConsistent_not_monotone (ξ : Context) :
    ¬ Factoring.Monotone (prefixGrowth (Joint Bool)) (jointConsistentClaim (Context := Context) (E := Bool)) := by
  intro hmono
  have htoJoint0 : toJoint ([] : Record Bool) [] = [] := rfl
  have h0 : jointConsistentClaim (toJoint ([] : Record Bool) []) ξ := by
    show viewsConsistent (proj1 (toJoint ([] : Record Bool) []))
      (proj2 (toJoint ([] : Record Bool) []))
    rw [htoJoint0]
    exact consistency_flips.1
  have hext : (toJoint ([] : Record Bool) []) ⊑
      (toJoint ([] : Record Bool) [] ++ [Sum.inl true, Sum.inr false]) :=
    ⟨[Sum.inl true, Sum.inr false], rfl⟩
  have hfail := hmono _ _ ξ h0 hext
  have heq1 : proj1 (toJoint ([] : Record Bool) [] ++ [Sum.inl true, Sum.inr false])
      = [true] := by
    rw [htoJoint0]; rfl
  have heq2 : proj2 (toJoint ([] : Record Bool) [] ++ [Sum.inl true, Sum.inr false])
      = [false] := by
    rw [htoJoint0]; rfl
  have hcontra : viewsConsistent ([true] : Record Bool) [false] := by
    rw [← heq1, ← heq2]; exact hfail
  exact consistency_flips.2 hcontra

/-! ## The tag-split witness — the endurance conclusion, at `Entry`

`jointConsistent_not_monotone` above is non-monotone in `jointConsistentClaim`
instantiated at the convenience alphabet `E := Bool` — already a genuine
`Factoring.Claim`, per the doc above, just not at `Entry`, this development's
own alphabet parameter. The two constructions coexist rather than compete:
the joint-record encoding above is the general statement of view consistency
as a single claim over any alphabet `E`; this construction reaches the *same* kind of
instability directly at `Entry`, by splitting one record by a domain-supplied
tag rather than carrying two separate records — this package's own
established idiom (`RecordRealization` in `Evidence.Realization`, `refutes` in
`Log.QueryProof`). The two-element-alphabet need
`jointConsistent_not_monotone` sidesteps by choosing `E := Bool` is stated
here as a HYPOTHESIS on `Entry` instead (`e1 ≠ e2`): `Entry` is a bare type
parameter with no cardinality assumption, so nothing here manufactures such a
pair — the base file already concedes divergence needs a two-element
alphabet (above), and this route states that need rather than escaping it by
changing alphabets. -/

/-- **`splitClaim tag`**: view consistency at the real alphabet, splitting one
    record into its `tag`-true and `tag`-false sub-records rather than
    carrying two separate records the way `jointConsistentClaim` does. -/
def splitClaim (tag : Entry → Bool) : Claim Entry Context :=
  fun w _ => viewsConsistent (w.filter tag) (w.filter (fun e => ! tag e))

/-- `splitClaim` only ever inspects the record, never the context. -/
theorem splitClaim_determined (tag : Entry → Bool) :
    Factoring.Determined (splitClaim (Context := Context) tag) :=
  fun _ _ _ => Iff.rfl

/-- **The flip, at the real alphabet.** Given two entries the tag actually
    separates (`h1`/`h2`) and which are genuinely distinct (`hne`), `splitClaim
    tag` is not `Monotone`: the empty record trivially splits into two
    (both-empty, hence consistent) halves, but extending it by `[e1, e2]`
    splits it into `[e1]`/`[e2]`, which are inconsistent — `e1 ≠ e2` forces
    neither singleton to prefix the other. -/
theorem splitClaim_not_monotone (tag : Entry → Bool) (e1 e2 : Entry)
    (h1 : tag e1 = true) (h2 : tag e2 = false) (hne : e1 ≠ e2) (ξ : Context) :
    ¬ Factoring.Monotone (prefixGrowth Entry) (splitClaim (Context := Context) tag) := by
  intro hmono
  have h0 : splitClaim tag [] ξ := by
    show viewsConsistent (([] : Record Entry).filter tag) (([] : Record Entry).filter (fun e => ! tag e))
    exact Or.inl ⟨[], rfl⟩
  have hext : ([] : Record Entry) ⊑ ([] ++ [e1, e2]) := ⟨[e1, e2], rfl⟩
  have hfail : splitClaim tag ([] ++ [e1, e2]) ξ := hmono _ _ ξ h0 hext
  have hfail' : viewsConsistent ((([] : Record Entry) ++ [e1, e2]).filter tag)
      ((([] : Record Entry) ++ [e1, e2]).filter (fun e => ! tag e)) := hfail
  have heq1 : (([] : Record Entry) ++ [e1, e2]).filter tag = [e1] := by
    simp [h1, h2]
  have heq2 : (([] : Record Entry) ++ [e1, e2]).filter (fun e => ! tag e) = [e2] := by
    simp [h1, h2]
  rw [heq1, heq2] at hfail'
  rcases hfail' with ⟨u, hu⟩ | ⟨u, hu⟩
  · simp only [List.singleton_append, List.cons.injEq] at hu
    exact hne hu.1.symm
  · simp only [List.singleton_append, List.cons.injEq] at hu
    exact hne hu.1

/-- **The endurance conclusion, at the real alphabet.** No enduring-sound
    scheme exists for view consistency stated as `splitClaim tag`, for any tag
    that genuinely separates two distinct entries — straight through
    the oracle line with the context hidden and growth (`splitClaim` is
    `Determined`) and
    `splitClaim_not_monotone` above. This is the sentence
    `jointConsistent_not_monotone` could not make at `E := Bool`: view
    consistency, in this model's own `Claim` type, admits no enduring-sound
    scheme, under the stated two-distinct-tagged-entries hypothesis. -/
theorem no_enduring_scheme_for_view_consistency {Comm : Type} (Γ : Factoring.Commitment (prefixGrowth Entry) Comm)
    (tag : Entry → Bool) (e1 e2 : Entry) (h1 : tag e1 = true) (h2 : tag e2 = false)
    (hne : e1 ≠ e2) (ξ : Context) :
    ¬ Verifiable oracle () Γ.C (prefixGrowth _).grow (splitClaim (Context := Context) tag) := by
  intro hex
  have hm : Factoring.Monotone (prefixGrowth Entry) (splitClaim (Context := Context) tag) :=
    ((non_crossing_hidden_oracle_G Γ _).mp hex).2
  exact splitClaim_not_monotone tag e1 e2 h1 h2 hne ξ hm

/-! ## The lone view, and disagreement over the real alphabet

`splitClaim` above states agreement between a record's tag-split halves;
`splitDiverge` below is its negation, disagreement, over the same tag. The
declarations here complete the equivocation reading `splitClaim` began: from
one view alone, whether another view agrees with it is not fixed by
anything the record carries; recorded side by side, their disagreement —
once real — survives every extension and has an enduring scheme, at the
oracle stratum; their agreement is verifiable only as of the record it
names. -/

/-- Two distinct singletons are not consistent: neither is a prefix of the
    other. -/
theorem singleton_not_consistent {e1 e2 : Entry} (hne : e1 ≠ e2) :
    ¬ viewsConsistent ([e1] : Record Entry) [e2] := by
  rintro (⟨u, hu⟩ | ⟨u, hu⟩)
  · simp only [List.singleton_append, List.cons.injEq] at hu
    exact hne hu.1.symm
  · simp only [List.singleton_append, List.cons.injEq] at hu
    exact hne hu.1

/-- **No verifier of any power decides one view's agreement.** The
    determination gate applied to `oneView_agreement_undetermined`: since
    the record alone does not fix agreement, for any alphabet with two
    distinct entries, no scheme over any commitment is even snapshot-sound
    for it. -/
theorem oneView_agreement_no_scheme {e1 e2 : Entry} (hne : e1 ≠ e2) {Comm : Type}
    (Γ : Factoring.Commitment (prefixGrowth Entry) Comm) :
    ¬ Verifiable oracle () Γ.C Eq (fun w (ξ : Record Entry) => viewsConsistent w ξ) :=
  determination_face (oneView_agreement_undetermined (prefixGrowth Entry)
    (singleton_not_consistent hne)) Γ.C fun _ => rfl

/-- **Disagreement**, the negation of `splitClaim`: the record's `tag`-true
    and `tag`-false halves do not agree. -/
def splitDiverge (tag : Entry → Bool) : Claim Entry Context :=
  fun w _ => ¬ viewsConsistent (w.filter tag) (w.filter (fun e => ! tag e))

/-- `splitDiverge` only ever inspects the record, never the context. -/
theorem splitDiverge_determined (tag : Entry → Bool) :
    Factoring.Determined (splitDiverge (Context := Context) tag) :=
  fun _ _ _ => Iff.rfl

/-- Two prefixes of one record are consistent: the shorter is a prefix of the
    longer. -/
theorem prefix_consistent_below {w₁ w₂ w : Record E} (h₁ : w₁ ⊑ w) (h₂ : w₂ ⊑ w) :
    viewsConsistent w₁ w₂ := by
  obtain ⟨u₁, rfl⟩ := h₁
  obtain ⟨u₂, hu⟩ := h₂
  exact consistent_of_ext_append (u := []) (u' := u₂) (u'' := u₁) (by simpa using hu.symm)

/-- **Disagreement between the tag-split halves is monotone**: the halves grow
    along the record, and the prefix order is transitive with consistent
    prefixes below a common record (`divergence_monotone`). -/
theorem splitDiverge_monotone (tag : Entry → Bool) :
    Factoring.Monotone (prefixGrowth Entry) (splitDiverge (Context := Context) tag) :=
  divergence_monotone (G := prefixGrowth Entry) (fun _ _ _ => ext_trans)
    (fun _ _ _ ha hb => prefix_consistent_below ha hb)
    (fun w : Record Entry => w.filter tag) (fun w : Record Entry => w.filter (fun e => ! tag e))
    (fun _ _ ⟨u, h⟩ => ⟨u.filter tag, by subst h; exact List.filter_append _ _⟩)
    (fun _ _ ⟨u, h⟩ => ⟨u.filter (fun e => ! tag e), by subst h; exact List.filter_append _ _⟩)

/-- **Disagreement has an enduring scheme** over every commitment, at the
    oracle stratum: it is determined and monotone. -/
theorem divergence_enduring {Comm : Type} (Γ : Factoring.Commitment (prefixGrowth Entry) Comm)
    (tag : Entry → Bool) :
    Verifiable oracle () Γ.C (prefixGrowth _).grow (splitDiverge (Context := Context) tag) :=
  (non_crossing_hidden_oracle_G Γ _).mpr ⟨splitDiverge_determined tag, splitDiverge_monotone tag⟩

/-- **Agreement is verifiable as a snapshot.** `splitClaim` is determined, so
    it has a snapshot-sound scheme at the oracle stratum, over any
    commitment — verifiable only as of the record it names, never enduring
    (`no_enduring_scheme_for_view_consistency`). -/
theorem splitClaim_snapshot {Comm : Type} (Γ : Factoring.Commitment (prefixGrowth Entry) Comm)
    (tag : Entry → Bool) :
    Verifiable oracle () Γ.C Eq (splitClaim (Context := Context) tag) :=
  (non_crossing_hidden_oracle_eq Γ.C (prefix_commitment_binds Γ) _).mpr (splitClaim_determined tag)

end SplitView

/-! This is the monotonicity-failure cell at the meta-record level: equivocation, once real,
is *permanent* (`divergence_permanent`), hence affirmable — its evidence
endures — while honesty is only ever refutative, never provable forever.
The minimal cure is a witness quorum or gossip protocol (cosigned
checkpoints), or restriction to "consistent as of time `t`." -/

end Factoring

/-! ## Image soundness, inhabited

`enduringScheme_not_imageSound` shows that image soundness is not automatic.
It is satisfiable with content: the commitment below shares that witness's
`C := some` and narrows its extension check to accept only between `some`
values, never to the target `none`, which no record commits to. -/

namespace Factoring

/-- A lawful commitment to the log with `C := some`, whose extension check
    accepts only between committed values. -/
def someImageSoundCommitment : Commitment (prefixGrowth Bool) (Option (Record Bool)) where
  C := some
  VCProof := Unit
  VC h₀ h _ := ∃ w₀ w, h₀ = some w₀ ∧ h = some w ∧ Ext w₀ w
  sound := by
    rintro w₀ w _ ⟨a, b, h0, hh, hab⟩
    obtain rfl := Option.some.inj h0
    obtain rfl := Option.some.inj hh
    exact hab
  complete w₀ w hext := ⟨(), w₀, w, rfl, rfl, hext⟩

/-- `someImageSoundCommitment` is image-sound. -/
example : VCImageSound someImageSoundCommitment := by
  rintro w₀ h π ⟨w₀', w, hw₀, rfl, _⟩
  exact ⟨w, rfl⟩

end Factoring
