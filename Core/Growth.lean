import Core.Parameters.Erasure

/-!
# Growth — Refutation over growth that erases nothing

Refutation holds over the whole class of growths that erase nothing
(`ErasesNothing`, `Core.Parameters.Erasure`), not only at the log: a verdict
pinned to an anchor record endures over any transitive growth
(`asOfAlong_verifiable`), and a recorded entry together with a recorded
refutation of it endures over any growth that erases nothing
(`refuted_verifiable`). The log's `asOf_enduring` (`Log.ListModel`) is one
instance; the evidence record, which grows by inclusion, is another
(`Docimastic.vouch_refutation_endures`).
-/

namespace Factoring

universe u

variable {Entry Context : Type}

/-! ## Refutation over any monimograph

Refutation is two facts about growth, and neither is about prefixes. Pinning a
claim to an anchor record makes it monotone by transitivity of growth alone
(`asOfAlong_monotone`); an entry, once recorded, stays recorded because growth
erases nothing (`refuted_monotone`). So over any growth with both properties a
refutation moves a current verdict and never an as-of one, and nothing is
deleted: the refuted entry remains as testimony and the refutation as fact,
and both endure. Element inclusion has both (`incl_trans`, and it erases
nothing by definition); the log's growth has both too. -/

section Refutation

variable {R X : Type}

/-- The as-of restriction of `φ` along a growth `G`: true at `w` once `G` has
    grown the anchor `w_t` into `w` and `φ` held at the anchor. At the log it
    is `asOf` (`Log.ListModel`). -/
def asOfAlong (G : Growth R) (w_t : R) (φ : R → X → Prop) : R → X → Prop :=
  fun w ξ => G.grow w_t w ∧ φ w_t ξ

/-- The as-of restriction is monotone for every claim, by transitivity of the
    growth alone. -/
theorem asOfAlong_monotone {G : Growth R} (htrans : ∀ a b c, G.grow a b → G.grow b c → G.grow a c)
    (w_t : R) (φ : R → X → Prop) : Monotone G (asOfAlong G w_t φ) :=
  fun _ _ _ ⟨hg, hφ⟩ hg' => ⟨htrans _ _ _ hg hg', hφ⟩

/-- The as-of restriction of a determined claim is determined. -/
theorem asOfAlong_determined (G : Growth R) {φ : R → X → Prop} (hd : Determined φ) (w_t : R) :
    Determined (asOfAlong G w_t φ) :=
  fun _ ξ ξ' => and_congr Iff.rfl (hd w_t ξ ξ')

/-- **Refutation's as-of half, over any transitive growth.** Every determined
    claim pinned to an anchor has an enduring scheme at the oracle stratum,
    over any commitment to the growth: a later entry can move the claim's
    current verdict, never its verdict as of the anchor. -/
theorem asOfAlong_verifiable {G : Growth R} (htrans : ∀ a b c, G.grow a b → G.grow b c → G.grow a c)
    {Comm : Type} (Γ : Commitment G Comm) {φ : R → X → Prop} (hd : Determined φ) (w_t : R) :
    Verifiable oracle () Γ.C G.grow (asOfAlong G w_t φ) :=
  (characterization (eR := ()) oracle_closed Γ () trivial trivial _).mpr
    ⟨(oracle_certifiable_iff _).mpr (asOfAlong_determined G hd w_t),
      asOfAlong_monotone htrans w_t φ⟩

/-- "The entry `v` is recorded, and some recorded entry refutes it" is
    monotone over any growth that erases nothing: neither entry is ever
    removed. -/
theorem refuted_monotone {G : Growth (Record Entry)} (hG : ErasesNothing G) (v : Entry)
    (refutes : Entry → Prop) :
    Monotone G (fun w (_ : Context) => v ∈ w ∧ ∃ e ∈ w, refutes e) :=
  fun w w' _ ⟨hv, e, he, hr⟩ hg => ⟨hG w w' hg v hv, e, hG w w' hg e he, hr⟩

/-- **Refutation's fact half, over any growth that erases nothing.** That an
    entry is recorded and refuted has an enduring scheme at the oracle stratum,
    over any commitment to the growth: the testimony and its refutation both
    endure. `refutes` is whatever the domain counts as refuting `v`. -/
theorem refuted_verifiable {G : Growth (Record Entry)} (hG : ErasesNothing G) {Comm : Type}
    (Γ : Commitment G Comm) (v : Entry) (refutes : Entry → Prop) :
    Verifiable oracle () Γ.C G.grow (fun w (_ : Context) => v ∈ w ∧ ∃ e ∈ w, refutes e) :=
  (characterization (eR := ()) oracle_closed Γ () trivial trivial _).mpr
    ⟨(oracle_certifiable_iff _).mpr fun _ _ _ => Iff.rfl, refuted_monotone hG v refutes⟩

end Refutation

end Factoring
