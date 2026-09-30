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

end Factoring
