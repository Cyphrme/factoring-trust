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
`erasurePullback_monotone_iff`, Conservation at that retraction): extending
the alphabet cannot repair a claim's determination or monotonicity
(`neutral_cannot_cure`). A claim over the larger alphabet that agrees with
`φ` on the embedded records but is not its erasure pullback can lose
monotonicity: a revocation entry of a new kind does it
(`revokedClaim_not_pi_coherent`).

**The lift at the log.** Appending erases nothing
(`Factoring.prefix_erases_nothing`, part 2), so the lift and its schemes are
monotone and enduring there; the negated lift is not monotone
(`not_lift_not_monotone`).

**Equivocation at the log.** Two views of one log are consistent when one is
a prefix of the other (`Consistent (prefixGrowth _)`), and prefixes of one record are
consistent (`prefix_consistent_below`), so disagreement, once real, is
permanent (`divergence_permanent`). Held in one record split by a tag, the
two halves' disagreement is monotone (`splitDiverge_monotone`) and has an
enduring scheme (`divergence_enduring`); their agreement is not monotone
(`splitClaim_not_monotone`), so it is verifiable only as a snapshot
(`splitClaim_snapshot`, `no_enduring_scheme_for_view_consistency`). From one
view alone, agreement is not determined, and no verifier of any power
decides it (`oneView_agreement_no_scheme`).
-/

namespace Factoring

section Coproduct

variable {Context : Type}

section CoproductExtension

/-! ## The coproduct extension `R ⊑ R'`

The larger alphabet is `Entry_R' = Entry_R ⊕ New`, with the inclusion
`ι : Entry_R ↪ Entry_R'`: the old entries, and entries of new kinds such as a
signature, a cosignature or a revocation. -/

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

/-- **Erasure-pullback** `φ ↦ φ∘π : Claim_R → Claim_R'` — needs the coproduct
    (`π`). -/
def erasurePullback (φ : Claim EntryR Context) : Claim (EntryR' EntryR New) Context :=
  fun w' ξ => φ (pi EntryR New w') ξ

/-- **Preservation, monotonicity half**: erasure-pullback can never destroy
    `Monotone`. -/
theorem erasurePullback_monotone {φ : Claim EntryR Context} (hm : Factoring.Monotone (prefixGrowth EntryR) φ) :
    Factoring.Monotone (prefixGrowth (EntryR' EntryR New)) (erasurePullback EntryR New φ) :=
  Monotone.pull (pi EntryR New) (fun _ _ => pi_monotone_ext EntryR New) hm

/-! ## Conservation at the retraction

Erasure pullback is reindexing along `π`, and `π ∘ ι̂ = id` (`pi_iotaHat`)
makes `ι̂` a section of it, both maps preserving `⊑`. So by Conservation it
preserves and reflects determination and monotonicity
(`Factoring.conservation_determined_iff`,
`Factoring.conservation_monotone_iff`). -/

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

/-- **Extending the alphabet cannot cure**: since erasure pullback preserves
    and reflects determination and monotonicity, a claim that fails either
    fails it still when pulled back to the larger alphabet. Adding entries of
    new kinds repairs neither condition; Conservation at the retraction
    `π ∘ ι̂ = id`. -/
theorem neutral_cannot_cure {φ : Claim EntryR Context} :
    (¬ Factoring.Determined φ → ¬ Factoring.Determined (erasurePullback EntryR New φ)) ∧
    (¬ Factoring.Monotone (prefixGrowth EntryR) φ → ¬ Factoring.Monotone (prefixGrowth (EntryR' EntryR New)) (erasurePullback EntryR New φ)) :=
  ⟨fun h hc => h ((erasurePullback_determined_iff EntryR New).mp hc),
   fun h hc => h ((erasurePullback_monotone_iff EntryR New).mp hc)⟩

end Transports

section NotPullback

/-! ## A transport that is not an erasure pullback

A claim over the larger alphabet can agree with `φ` on every embedded record
and still not be `φ`'s erasure pullback: then Conservation does not apply,
and monotonicity can be lost. -/

variable {EntryR : Type} (e : EntryR)

/-- New-kind alphabet for this lever: a revocation entry names which existing entry
    it revokes — one revocation kind per `EntryR` value. -/
abbrev Revoke (EntryR : Type) := EntryR

/-- The claim over the larger alphabet that `e` is present and no revocation of
    `e` is on record. -/
def revokedClaim (w' : Record (EntryR' EntryR (Revoke EntryR))) (_ : Context) : Prop :=
  Sum.inl e ∈ w' ∧ Sum.inr e ∉ w'

/-- On an embedded record `ι̂ w`, which carries no revocation, the claim is
    presence of `e`. -/
theorem revokedClaim_iotaHat (w : Record EntryR) (ξ : Context) :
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

/-- The claim is not monotone: at `[ι e]`, `e` is present and unrevoked, and
    appending one revocation of `e` makes it false. -/
theorem revokedClaim_not_monotone [Nonempty Context] :
    ¬ Factoring.Monotone (prefixGrowth (EntryR' EntryR (Revoke EntryR))) (revokedClaim (EntryR := EntryR) (Context := Context) e) := by
  intro hmono
  obtain ⟨ξ⟩ := (inferInstance : Nonempty Context)
  have hwit : revokedClaim e (revokedWitness e) ξ := by
    constructor
    · simp [revokedWitness]
    · simp [revokedWitness]
  have hext := hmono (revokedWitness e) (revokedExtended e) ξ hwit
    (revokedWitness_ext_revokedExtended e)
  have hnotrevoked := hext.2
  exact hnotrevoked (by simp [revokedExtended])

/-- **Not an erasure pullback.** `revokedClaim e` agrees with `present Context e`
    on embedded records (`revokedClaim_iotaHat`) but is not its erasure
    pullback: the pullback of a monotone claim is monotone
    (`erasurePullback_monotone`), and `revokedClaim e` is not. -/
theorem revokedClaim_not_pi_coherent (Context : Type) [Nonempty Context] :
    revokedClaim (EntryR := EntryR) (Context := Context) e ≠
      erasurePullback EntryR (Revoke EntryR) (present Context e) := by
  intro heq
  have : Factoring.Monotone (prefixGrowth (EntryR' EntryR (Revoke EntryR))) (revokedClaim (EntryR := EntryR) (Context := Context) e) := by
    rw [heq]
    exact erasurePullback_monotone EntryR (Revoke EntryR) (present_monotone e)
  exact revokedClaim_not_monotone e this

end NotPullback

end Coproduct

section Lift

variable {Context : Type}

variable [Nonempty Context]

/-- Negation does not lift: "no recorded A snapshot satisfies ψ" is not monotone in B. -/
theorem not_lift_not_monotone :
    ∃ (embed : Record Unit → Record Unit) (ψ : Record Unit → Prop),
      ¬ Factoring.Monotone (prefixGrowth (Record Unit)) (fun (wB : Record (Record Unit)) (_ : Context) => ¬ lift embed id ψ wB) := by
  refine ⟨id, fun _ => True, fun hm => ?_⟩
  have := hm [] [[]] (Classical.ofNonempty) (fun ⟨_, ⟨_, hm, _⟩, _⟩ => by simp at hm) ⟨[[]], rfl⟩
  exact this ⟨[], ⟨[], by simp, rfl⟩, trivial⟩


end Lift

universe u

section SplitView

variable {Entry Context : Type}

variable {E : Type}

/-- Given `w' ++ u' = (w ++ u) ++ u''`, `w` and `w'` are consistent: whichever
    is the shorter is a prefix of the other (`List.take_left`,
    `List.take_append_of_le_length`). -/
private theorem consistent_of_ext_append {w w' : Record E} {u u' u'' : List E}
    (hu : w' ++ u' = (w ++ u) ++ u'') : Consistent (prefixGrowth _) w w' := by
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

/-! ## The tag-split claim, over any alphabet

One record split by a tag the domain supplies holds two views. Divergence
needs two distinct entries, and `Entry` is a bare type, so they are a
hypothesis here (`e1 ≠ e2`). -/

/-- **`splitClaim tag`**: view consistency at the real alphabet, splitting one
    record into its `tag`-true and `tag`-false sub-records. -/
def splitClaim (tag : Entry → Bool) : Claim Entry Context :=
  fun w _ => Consistent (prefixGrowth _) (w.filter tag) (w.filter (fun e => ! tag e))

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
    (h1 : tag e1 = true) (h2 : tag e2 = false) (hne : e1 ≠ e2) [Nonempty Context] :
    ¬ Factoring.Monotone (prefixGrowth Entry) (splitClaim (Context := Context) tag) := by
  intro hmono
  obtain ⟨ξ⟩ := (inferInstance : Nonempty Context)
  have h0 : splitClaim tag [] ξ := by
    show Consistent (prefixGrowth _) (([] : Record Entry).filter tag) (([] : Record Entry).filter (fun e => ! tag e))
    exact Or.inl ⟨[], rfl⟩
  have hext : ([] : Record Entry) ⊑ ([] ++ [e1, e2]) := ⟨[e1, e2], rfl⟩
  have hfail : splitClaim tag ([] ++ [e1, e2]) ξ := hmono _ _ ξ h0 hext
  have hfail' : Consistent (prefixGrowth _) ((([] : Record Entry) ++ [e1, e2]).filter tag)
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

/-- **View consistency has no enduring scheme.** For any tag that separates
    two distinct entries, `splitClaim tag` is not monotone
    (`splitClaim_not_monotone`), so by the growth face (`growth_face`) no
    scheme endures for it, at any stratum and over any commitment
    function. -/
theorem no_enduring_scheme_for_view_consistency [Nonempty Context]
    {T : Stratum.{u}} {Comm : Type} (e : T.Enc Comm) (κ : Record Entry → Comm)
    (tag : Entry → Bool) (e1 e2 : Entry) (h1 : tag e1 = true)
    (h2 : tag e2 = false) (hne : e1 ≠ e2) :
    ¬ Verifiable T e κ (prefixGrowth _).grow
      (splitClaim (Context := Context) tag) :=
  (growth_face (splitClaim_not_monotone tag e1 e2 h1 h2 hne)).1 e κ

/-! ## The lone view, and disagreement

`splitDiverge` is the negation of `splitClaim`: the halves disagree. From one
view alone, whether another view agrees with it is not fixed by the record.
Recorded side by side, their disagreement, once real, survives every
extension and has an enduring scheme at the oracle stratum; their agreement
is verifiable only as of the record it names. -/

/-- Two distinct singletons are not consistent: neither is a prefix of the
    other. -/
theorem singleton_not_consistent {e1 e2 : Entry} (hne : e1 ≠ e2) :
    ¬ Consistent (prefixGrowth _) ([e1] : Record Entry) [e2] := by
  rintro (⟨u, hu⟩ | ⟨u, hu⟩)
  · simp only [List.singleton_append, List.cons.injEq] at hu
    exact hne hu.1.symm
  · simp only [List.singleton_append, List.cons.injEq] at hu
    exact hne hu.1

/-- **No verifier of any power decides one view's agreement.** The
    determination face (`determination_face`) applied to
    `oneView_agreement_undetermined`: since the record alone does not fix
    agreement, for any alphabet with two distinct entries, no scheme at any
    stratum and over any commitment function is even snapshot-sound for
    it. -/
theorem oneView_agreement_no_scheme {e1 e2 : Entry} (hne : e1 ≠ e2)
    {T : Stratum.{u}} {Comm : Type} {e : T.Enc Comm} (κ : Record Entry → Comm) :
    ¬ Verifiable T e κ Eq
      (fun w (ξ : Record Entry) => Consistent (prefixGrowth _) w ξ) :=
  determination_face
    (oneView_agreement_undetermined (prefixGrowth Entry)
      (singleton_not_consistent hne)) κ fun _ => rfl

/-- **Disagreement**, the negation of `splitClaim`: the record's `tag`-true
    and `tag`-false halves do not agree. -/
def splitDiverge (tag : Entry → Bool) : Claim Entry Context :=
  fun w _ => ¬ Consistent (prefixGrowth _) (w.filter tag) (w.filter (fun e => ! tag e))

/-- `splitDiverge` only ever inspects the record, never the context. -/
theorem splitDiverge_determined (tag : Entry → Bool) :
    Factoring.Determined (splitDiverge (Context := Context) tag) :=
  fun _ _ _ => Iff.rfl

/-- Two prefixes of one record are consistent: the shorter is a prefix of the
    longer. -/
theorem prefix_consistent_below {w₁ w₂ w : Record E} (h₁ : w₁ ⊑ w) (h₂ : w₂ ⊑ w) :
    Consistent (prefixGrowth _) w₁ w₂ := by
  obtain ⟨u₁, rfl⟩ := h₁
  obtain ⟨u₂, hu⟩ := h₂
  exact consistent_of_ext_append (u := []) (u' := u₂) (u'' := u₁) (by simpa using hu.symm)

/-- **Disagreement, once real, is permanent**: once two views disagree, no
    extension of either reconciles them. `divergence_monotone` read at the
    pair of the two views, each growing by appending. -/
theorem divergence_permanent {w₁ w₂ : Record E} (hdiv : ¬ Consistent (prefixGrowth _) w₁ w₂) :
    ∀ u₁ u₂ : List E, ¬ Consistent (prefixGrowth _) (w₁ ++ u₁) (w₂ ++ u₂) := fun u₁ u₂ =>
  divergence_monotone (X := Unit) (G := prefixGrowth E)
    (G' := ⟨fun p q => (prefixGrowth E).grow p.1 q.1 ∧ (prefixGrowth E).grow p.2 q.2,
      fun p => ⟨(prefixGrowth E).refl p.1, (prefixGrowth E).refl p.2⟩⟩)
    (fun _ _ _ => ext_trans) (fun _ _ _ ha hb => prefix_consistent_below ha hb)
    Prod.fst Prod.snd (fun _ _ h => h.1) (fun _ _ h => h.2)
    (w₁, w₂) (w₁ ++ u₁, w₂ ++ u₂) () hdiv ⟨⟨u₁, rfl⟩, ⟨u₂, rfl⟩⟩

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

/-- **Disagreement has an enduring scheme** at the oracle stratum, over
    every commitment function cohesive along the log's growth: it is
    determined and monotone (`splitDiverge_determined`,
    `splitDiverge_monotone`), and the oracle line along growth
    (`non_crossing_hidden_oracle_G`) gives the verifier. -/
theorem divergence_enduring {Comm : Type} (κ : Record Entry → Comm)
    (hcoh : Cohesive (prefixGrowth Entry) κ) (tag : Entry → Bool) :
    Verifiable oracle () κ (prefixGrowth _).grow
      (splitDiverge (Context := Context) tag) :=
  (non_crossing_hidden_oracle_G κ hcoh _).mpr
    ⟨splitDiverge_determined tag, splitDiverge_monotone tag⟩

/-- **Agreement is verifiable as a snapshot.** `splitClaim` is determined,
    so it has a snapshot-sound scheme at the oracle stratum over any
    commitment function cohesive along the log's growth, which at the log
    binds (`prefix_cohesive_iff_binding`), by the oracle line along
    equality (`non_crossing_hidden_oracle_eq`): verifiable only as of the
    record it names, never enduring
    (`no_enduring_scheme_for_view_consistency`). -/
theorem splitClaim_snapshot {Comm : Type} (κ : Record Entry → Comm)
    (hcoh : Cohesive (prefixGrowth Entry) κ) (tag : Entry → Bool) :
    Verifiable oracle () κ Eq (splitClaim (Context := Context) tag) :=
  (non_crossing_hidden_oracle_eq κ
    ((cohesive_discrete_iff_binding κ).mpr
      ((prefix_cohesive_iff_binding κ).1.mp hcoh)) _).mpr
    (splitClaim_determined tag)

end SplitView

end Factoring
