import Core.Carrying.Conservation
import Core.Operations.Connectives

/-!
# Part 5: two views of one history

Two views of a history, each a record growing by `G`, are consistent when one
has grown into the other (`Consistent`). A record that holds both views
carries them along two growth maps `p₁ p₂ : R' → R`, and "the views are
consistent" is that relation reindexed along the pair (`agreeClaim`);
disagreement is its negation (`divergeClaim`). Both are determined: the
record carries both views.

**Equivocation.** From one view alone, agreement is not determined: the
other view is context the record does not carry, and over any growth with two
records neither of which grows into the other, one record agrees with itself
and not with the other (`oneView_agreement_undetermined`). Held together,
disagreement is monotone wherever the two views grow along the record and
growth is transitive and down-linear, that is, two records below a common one
are consistent (`divergence_monotone`): agreement read over a longer history
was already agreement over the shorter one, so a disagreement, once real, is
never reconciled. Agreement itself is not monotone wherever growth can split
two consistent views apart; at the log, a record split by a tag is the
example (`splitClaim_not_monotone`, `Core.Carrying.AtTheLog`).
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
    not monotone, the shape `divergence_monotone` forces: down-linearity
    is necessary, not merely sufficient. -/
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

end Factoring
