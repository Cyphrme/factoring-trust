import Core.Factoring

/-!
# Growth — the monimograph class: growth that erases nothing

A record is a finite list of entries, and how it grows is a separate choice: any
reflexive relation (`Growth`), over which `Core.Factoring` states the
characterization once. This module names the class of growths a monimograph
has — growth that erases nothing (`ErasesNothing`) — and characterizes it by
Erasure: over any reflexive growth, every claim that an entry is present endures
exactly when growth erases nothing (`presence_endures_iff_erases_nothing`), and
at every stratum a verifier for every presence claim forces it
(`erases_nothing_of_presence_verifiable`). Prefix growth (`prefixGrowth`,
`Core.Model`, the list model) and element inclusion (`inclGrowth`, below, the
order CALM's monotonicity lives over) are instances; growth that may overwrite
is not (`Checks`).

Refutation holds over the whole class, not only at prefix growth: a verdict
pinned to an anchor record endures over any transitive growth
(`asOfAlong_verifiable`), and a recorded entry together with a recorded
refutation of it endures over any growth that erases nothing
(`refuted_verifiable`). The list model's `asOf_enduring` is the prefix
instance; the evidence record, which grows by inclusion, is another
(`Docimastic.vouch_refutation_endures`).
-/

namespace Factoring

universe u

variable {Entry Context : Type}

/-- Record space `R = Σ*` over an entry alphabet `Entry`: records are finite lists
    of entries. How a record grows is a separate choice (`Growth`): by prefix
    (`prefixGrowth`), by inclusion (`inclGrowth`), or any other reflexive
    relation. (`|·|`, the poly-time-computable length measure, is not modeled
    here; it is the effective stratum's proof-size bound, and this package does
    not encode complexity bounds at all.) -/
abbrev Record (Entry : Type) := List Entry

/-- A claim is a predicate over worlds, `R × Ξ`. -/
abbrev Claim (Entry Context : Type) := Record Entry → Context → Prop

/-! ## Element inclusion, which is not a prefix order

The order CALM's monotonicity is stated over is set inclusion on fact bases, not
prefix on a log. `Incl` is its shape here: reflexive, transitive, and **not**
antisymmetric — so it is not a partial order at all, and prefix's
antisymmetry (`ext_antisymm`, `Core.Model`) has no analogue. `characterization` holds over it regardless. -/

/-- Element inclusion: every entry of `w` occurs in `w'`. -/
def Incl (w w' : Record Entry) : Prop := ∀ e, e ∈ w → e ∈ w'

theorem incl_refl (w : Record Entry) : Incl w w := fun _ he => he

theorem incl_trans {w w' w'' : Record Entry} (h₁ : Incl w w') (h₂ : Incl w' w'') :
    Incl w w'' := fun e he => h₂ e (h₁ e he)

/-- The inclusion growth: fact bases grow by inclusion. -/
def inclGrowth (Entry : Type) : Growth (Record Entry) := ⟨Incl, incl_refl⟩

/-- Inclusion is strictly weaker than prefix: `[e]` includes into `[e, e]` and back,
    so inclusion is not antisymmetric, while prefix is (`ext_antisymm`). The two
    orders are therefore genuinely different, not a renaming. -/
theorem incl_not_antisymm (e : Entry) :
    ∃ w w' : Record Entry, Incl w w' ∧ Incl w' w ∧ w ≠ w' := by
  refine ⟨[e], [e, e], ?_, ?_, ?_⟩
  · intro a ha; simp at ha; simp [ha]
  · intro a ha; simp at ha; simp [ha]
  · simp

/-- Non-vacuity witness for the inclusion instance, mirroring
    `Core.Commitment.idCommitment`: `Comm := Record`, `C := id`, the extension check
    inclusion itself. -/
def inclIdCommitment : Commitment (inclGrowth Entry) (Record Entry) where
  C := id
  VCProof := Unit
  VC h₀ h _ := Incl h₀ h
  sound _ _ _ h := h
  complete _ _ h := ⟨(), h⟩

/-! ## Presence endures exactly when growth erases nothing

Erasure: over any reflexive growth, every claim that an entry is present
endures exactly when growth never removes an entry, that is, when it is
contained in inclusion (`ErasesNothing`). Erasing nothing is the weakest
condition on growth under which presence endures. Appending erases nothing,
so a log is a monimograph; overwriting erases, so a map alone is not, and a
map backed by a log is, because its record is the log. Where growth erases,
some presence claim is not monotone: it moves to the watcher's cell, and is
re-checked as the record grows. -/

/-- **Growth that erases nothing:** every entry of a record survives every
    step of growth, so the record grows by inclusion or finer. A record whose
    growth satisfies this is a monimograph. Prefix and inclusion growth are
    instances (`Checks`); growth that may overwrite is not. -/
def ErasesNothing (G : Growth (Record Entry)) : Prop := ∀ w w', G.grow w w' → Incl w w'

/-- The claim that the entry `e` is present in the record. -/
def present (Context : Type) (e : Entry) : Claim Entry Context := fun w _ => e ∈ w

/-- A presence claim reads only the record. -/
theorem present_determined (e : Entry) : Determined (present Context e) :=
  fun _ _ _ => Iff.rfl

/-- Growth erases nothing exactly when every presence claim is monotone over
    it. The backward direction reads monotonicity at any one context. -/
theorem erases_nothing_iff [Nonempty Context] (G : Growth (Record Entry)) :
    ErasesNothing G ↔ ∀ e, Monotone G (present Context e) :=
  ⟨fun h _ w w' _ he hg => h w w' hg _ he,
   fun h w w' hg e he => h e w w' Classical.ofNonempty he hg⟩

/-- **Erasure's necessity, at every stratum.** For records growing by any
    reflexive relation `G`, if every claim that an entry is present is
    verifiable along `G` at a stratum `S`, over any commitment function `C`,
    then `G` is contained in inclusion: growth erases nothing. `S` need not be
    closed and `C` need carry no extension proof. Each presence claim is
    monotone by `Verifiable.monotone`, and `erases_nothing_iff`
    reads monotonicity of every presence claim as containment in inclusion. -/
theorem erases_nothing_of_presence_verifiable [Nonempty Context] {S : Stratum.{u}}
    (G : Growth (Record Entry)) {Comm : Type} {eC : S.Enc Comm}
    {C : Record Entry → Comm}
    (h : ∀ e, Verifiable S eC C G.grow (present Context e)) :
    ErasesNothing G :=
  (erases_nothing_iff G).mpr fun e => (h e).monotone

/-- **Presence endures exactly when growth erases nothing.** For records growing
    by any reflexive relation `G`, over a commitment whose extension proof is
    sound and complete for `G`, every claim that an entry is present has an
    enduring scheme iff `G` is contained in inclusion. Necessity is
    `erases_nothing_of_presence_verifiable`. Sufficiency builds the scheme by
    `characterization`'s sufficiency at the oracle stratum: a presence claim
    is always certifiable there, and growth that erases nothing keeps it
    monotone. -/
theorem presence_endures_iff_erases_nothing [Nonempty Context] (G : Growth (Record Entry))
    {Comm : Type} (Γ : Commitment G Comm) :
    ErasesNothing G ↔ ∀ e, Verifiable oracle () Γ.C G.grow (present Context e) :=
  ⟨fun h e => (characterization (eR := ()) oracle_closed Γ () trivial trivial _).mpr
      ⟨⟨Unit, (), fun w _ => e ∈ w, trivial, fun _ _ => ⟨fun h => ⟨(), h⟩, fun ⟨_, h⟩ => h⟩⟩,
        fun w w' _ he hg => h w w' hg e he⟩,
    erases_nothing_of_presence_verifiable G⟩

/-! ## Refutation over any monimograph

Refutation is two facts about growth, and neither is about prefixes. Pinning a
claim to an anchor record makes it monotone by transitivity of growth alone
(`asOfAlong_monotone`); an entry, once recorded, stays recorded because growth
erases nothing (`refuted_monotone`). So over any growth with both properties a
refutation moves a current verdict and never an as-of one, and nothing is
deleted: the refuted entry remains as testimony and the refutation as fact,
and both endure. Element inclusion has both (`incl_trans`, and it erases
nothing by definition); prefix growth has both too, and the list model's
`asOf_enduring` is that instance. -/

section Refutation

variable {R X : Type}

/-- The as-of restriction of `φ` along a growth `G`: true at `w` once `G` has
    grown the anchor `w_t` into `w` and `φ` held at the anchor. At prefix
    growth it is the list model's `asOf`. -/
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
    ⟨⟨X, (), asOfAlong G w_t φ, trivial, fun w ξ => ⟨fun h => ⟨ξ, h⟩,
      fun ⟨ξ', h⟩ => (asOfAlong_determined G hd w_t w ξ' ξ).mp h⟩⟩,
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
    ⟨⟨Unit, (), fun w _ => v ∈ w ∧ ∃ e ∈ w, refutes e, trivial,
      fun _ _ => ⟨fun h => ⟨(), h⟩, fun ⟨_, h⟩ => h⟩⟩, refuted_monotone hG v refutes⟩

end Refutation

end Factoring
