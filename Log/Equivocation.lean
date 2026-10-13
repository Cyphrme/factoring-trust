import Core.Foundation.Representation
import Core.Given.AtTheLog
import Core.Maps.Image
import Core.Maps.Reindex
import Core.Maps.Formers

/-!
# Log.Equivocation — two views of one history

**Rank: structures (3), the log.** Two views of a history are a structure
on the log, and every result here is a lower rank read at agreement and at
divergence. From the foundation the module reads the faces
(`determination_face`, `growth_face`) and the representation's oracle lines
(`non_crossing_hidden_oracle_G`, `non_crossing_hidden_oracle_eq`); from the
given, that a commitment function cohesive along the prefix growth is
binding (`prefix_cohesive_iff_binding`), the grant at the log; from the maps,
reindexing along a pair of maps (`reindex`) and the negation former
(`Claim.not`). It contributes the two claims, agreement and disagreement; two
domain readings that need no log, one undetermined and one monotone; a
necessity witness, that down-linearity cannot be dropped; and, at the log,
four corollaries of the faces and the oracle lines, which hold over every
commitment function that is cohesive along the prefix growth and, for the
two faces, at every stratum.

## Two views, in general

Two views of a history, each a record growing by `G`, are consistent when
one has grown into the other (`Consistent`). A record that holds both views
carries them along two growth maps `p₁ p₂ : R' → R`, and "the views are
consistent" is that relation reindexed along the pair (`agreeClaim`);
disagreement is its negation (`divergeClaim`). Both are determined: the
record carries both views.

From one view alone, agreement is not determined: the other view is context
the record does not carry, and over any growth with two records neither of
which grows into the other, one record agrees with itself and not with the
other (`oneView_agreement_undetermined`). Held together, disagreement is
monotone wherever the two views grow along the record and growth is
transitive and down-linear, that is, two records below a common one are
consistent (`divergence_monotone`): agreement read over a longer history was
already agreement over the shorter one, so a disagreement, once real, is
never reconciled. Down-linearity cannot be dropped
(`divergence_monotone_needs_downLinear`). Agreement itself is not monotone
wherever growth can split two consistent views apart.

## Equivocation at the log

At the log two views are consistent when one is a prefix of the other
(`Consistent (prefixGrowth _)`), and prefixes of one record are consistent
(`prefix_consistent_below`), so disagreement, once real, is permanent
(`divergence_permanent`). Held in one record split by a tag, the two halves'
disagreement is monotone (`splitDiverge_monotone`) and has an enduring
scheme (`divergence_enduring`, the oracle line along the growth); their
agreement is not monotone (`splitClaim_not_monotone`), so it has no enduring
scheme at any stratum (`no_enduring_scheme_for_view_consistency`, the growth
face) and is verifiable only as a snapshot (`splitClaim_snapshot`, the oracle
line along equality, over a binding function). From one view alone, agreement
is not determined, and no verifier of any power decides it
(`oneView_agreement_no_scheme`, the determination face).
-/

namespace Factoring

variable {R R' X : Type}

/-- Two records are consistent when one has grown into the other. -/
def Consistent (G : Growth R) (a b : R) : Prop := G.grow a b ∨ G.grow b a

/-- `G` is down-linear: two records below a common one are consistent.
    Named so the hypothesis has a head to register; `divergence_monotone`
    needs it and `divergence_monotone_needs_downLinear` shows it cannot be
    dropped. -/
def DownLinear (G : Growth R) : Prop := ∀ a b c, G.grow a c → G.grow b c → Consistent G a b

/-- "The views are consistent", reindexed along the pair of maps that read
    the two views off a record. -/
def agreeClaim (G : Growth R) (p₁ p₂ : R' → R) : R' → X → Prop :=
  reindex (fun w => (p₁ w, p₂ w)) (fun q _ => Consistent G q.1 q.2)

/-- Disagreement: the negation of agreement. -/
def divergeClaim (G : Growth R) (p₁ p₂ : R' → R) : R' → X → Prop :=
  Claim.not (agreeClaim G p₁ p₂)

/-- **From one view alone, agreement is not determined.** Holding one view as
    the record and the other as the context, consistency is not fixed by the
    record, over any growth with two records that are not consistent: the
    first agrees with itself and not with the second. -/
theorem oneView_agreement_undetermined (G : Growth R) {a b : R} (hab : ¬ Consistent G a b) :
    ¬ Determined (fun (w : R) (ξ : R) => Consistent G w ξ) :=
  fun h => hab ((h a a b).mp (Or.inl (G.refl a)))

/-- **Disagreement is monotone.** Over a transitive growth in which two records
    below a common one are consistent, and two views that grow along the
    record, a disagreement between the views survives every growth of the
    record: agreement after the growth would give agreement before it. -/
theorem divergence_monotone {G : Growth R} {G' : Growth R'}
    (htrans : Transitive G.grow)
    (hlin : DownLinear G) (p₁ p₂ : R' → R)
    (hp₁ : ∀ w w', G'.grow w w' → G.grow (p₁ w) (p₁ w'))
    (hp₂ : ∀ w w', G'.grow w w' → G.grow (p₂ w) (p₂ w')) :
    Monotone G' (divergeClaim (X := X) G p₁ p₂) := by
  intro w w' _ hdiv hg hcons
  apply hdiv
  rcases hcons with h | h
  · exact hlin _ _ _ (htrans _ _ _ (hp₁ w w' hg) h) (hp₂ w w' hg)
  · exact hlin _ _ _ (hp₁ w w' hg) (htrans _ _ _ (hp₂ w w' hg) h)

/-- Subsets of `Bool`, read as predicates, so the counterexample below needs
    no library beyond what `Core` already allows. -/
private def BSub (a b : Bool → Prop) : Prop := ∀ x, a x → b x

/-- **Down-linearity cannot be dropped.** Growth by inclusion of subsets of
    `Bool` is transitive but not down-linear: `(· = true)` and `(· = false)`
    are inconsistent (neither includes the other), yet both grow into the
    full set, where they agree. So disagreement between two such views is
    not monotone: dropping down-linearity from `divergence_monotone`'s
    hypotheses breaks its conclusion. -/
theorem divergence_monotone_needs_downLinear :
    ∃ (G : Growth (Bool → Prop)) (G' : Growth ((Bool → Prop) × (Bool → Prop)))
      (p₁ p₂ : (Bool → Prop) × (Bool → Prop) → Bool → Prop),
      Transitive G.grow ∧
      (∀ w w', G'.grow w w' → G.grow (p₁ w) (p₁ w')) ∧
      (∀ w w', G'.grow w w' → G.grow (p₂ w) (p₂ w')) ∧
      ¬ Monotone (X := Unit) G' (divergeClaim G p₁ p₂) := by
  refine ⟨⟨BSub, fun _ _ h => h⟩,
    ⟨fun p q => BSub p.1 q.1 ∧ BSub p.2 q.2, fun p => ⟨fun _ h => h, fun _ h => h⟩⟩,
    Prod.fst, Prod.snd, fun _ _ _ hab hbc x h => hbc x (hab x h), fun _ _ h => h.1,
    fun _ _ h => h.2, fun hmono => ?_⟩
  have hdiv : divergeClaim (X := Unit) (⟨BSub, fun _ _ h => h⟩ : Growth (Bool → Prop))
      Prod.fst Prod.snd ((· = true), (· = false)) () :=
    fun h => h.elim (fun hs => Bool.noConfusion (hs true rfl))
      (fun hs => Bool.noConfusion (hs false rfl))
  have hg : (⟨fun p q => BSub p.1 q.1 ∧ BSub p.2 q.2, fun p => ⟨fun _ h => h, fun _ h => h⟩⟩ :
      Growth ((Bool → Prop) × (Bool → Prop))).grow ((· = true), (· = false)) (fun _ => True, fun _ => True) :=
    ⟨fun _ _ => trivial, fun _ _ => trivial⟩
  exact hmono ((· = true), (· = false)) (fun _ => True, fun _ => True) () hdiv hg
    (Or.inl (fun _ _ => trivial))

/-! ## Equivocation at the log -/

section EquivocationAtTheLog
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

/-- **View consistency has no enduring scheme.** A corollary of the growth
    face (`growth_face`): for any tag that separates two distinct entries,
    `splitClaim tag` is not monotone (`splitClaim_not_monotone`), so no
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

/-- **No verifier of any power decides one view's agreement.** A corollary
    of the determination face (`determination_face`) applied to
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
    pair of the two views, each growing by appending, whose prefixes are
    consistent below a common record (`prefix_consistent_below`). -/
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
    prefixes below a common record, so `divergence_monotone` applies. -/
theorem splitDiverge_monotone (tag : Entry → Bool) :
    Factoring.Monotone (prefixGrowth Entry) (splitDiverge (Context := Context) tag) :=
  divergence_monotone (G := prefixGrowth Entry) (fun _ _ _ => ext_trans)
    (fun _ _ _ ha hb => prefix_consistent_below ha hb)
    (fun w : Record Entry => w.filter tag) (fun w : Record Entry => w.filter (fun e => ! tag e))
    (fun _ _ ⟨u, h⟩ => ⟨u.filter tag, by subst h; exact List.filter_append _ _⟩)
    (fun _ _ ⟨u, h⟩ => ⟨u.filter (fun e => ! tag e), by subst h; exact List.filter_append _ _⟩)

/-- **Disagreement has an enduring scheme** at the oracle stratum, over
    every commitment function cohesive along the log's growth. A corollary
    of the oracle line along growth (`non_crossing_hidden_oracle_G`) at the
    claim, which is determined and monotone (`splitDiverge_determined`,
    `splitDiverge_monotone`). -/
theorem divergence_enduring {Comm : Type} (κ : Record Entry → Comm)
    (hcoh : Cohesive (prefixGrowth Entry) κ) (tag : Entry → Bool) :
    Verifiable oracle () κ (prefixGrowth _).grow
      (splitDiverge (Context := Context) tag) :=
  (non_crossing_hidden_oracle_G κ hcoh _).mpr
    ⟨splitDiverge_determined tag, splitDiverge_monotone tag⟩

/-- **Agreement is verifiable as a snapshot.** A corollary of the oracle
    line along equality (`non_crossing_hidden_oracle_eq`): `splitClaim` is
    determined, so it has a snapshot-sound scheme at the oracle stratum over
    any commitment function cohesive along the log's growth, which at the
    log binds (`prefix_cohesive_iff_binding`). It is verifiable only as of
    the record it names, never enduring
    (`no_enduring_scheme_for_view_consistency`). -/
theorem splitClaim_snapshot {Comm : Type} (κ : Record Entry → Comm)
    (hcoh : Cohesive (prefixGrowth Entry) κ) (tag : Entry → Bool) :
    Verifiable oracle () κ Eq (splitClaim (Context := Context) tag) :=
  (non_crossing_hidden_oracle_eq κ
    ((cohesive_discrete_iff_binding κ).mpr
      ((prefix_cohesive_iff_binding κ).1.mp hcoh)) _).mpr
    (splitClaim_determined tag)

end SplitView

end EquivocationAtTheLog

end Factoring
