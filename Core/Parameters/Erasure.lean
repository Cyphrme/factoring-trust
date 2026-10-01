import Core.Parameters.Commitment

/-!
# Part 2, erasure: append-only is not a component

A record of entries (`Record`) may grow in any way the setting allows. Whether
it erases is not part of the model; it is forced only relative to a goal
(`Core.Parameters.Signature`, the last row). **Erasure**: over any reflexive
growth, every claim that an entry is present endures exactly when growth
erases nothing (`presence_endures_iff_erases_nothing`), that is, when it is
contained in inclusion (`ErasesNothing`). Erasing nothing is the weakest
condition on growth under which presence endures. Appending erases nothing,
so a log is a monimograph; overwriting erases (`overwrite_erases`), so a map
alone is not, and a map backed by a log is, because its record is the log.
Where growth erases, some presence claim is not monotone and owes a watcher
(`overwrite_presence_not_verifiable`).

Any claim positive in presence, one that stays true when entries are added,
is monotone over growth that erases nothing (`positive_presence_monotone`):
the presence claims, an entry's refutation recorded beside it, and a lifted
claim are all instances.

Inclusion is the evidence record's growth: reflexive, transitive, and not
antisymmetric (`incl_not_antisymm`), so binding is not forced there, and a
commitment that keeps only which entries occur does not bind
(`factSet_not_injective`).
-/

namespace Factoring

universe u

variable {Entry Context : Type}

/-! ## Element inclusion, which is not a prefix order

The order CALM's monotonicity is stated over is set inclusion on fact bases, not
prefix on a log. `Incl` is its shape here: reflexive, transitive, and **not**
antisymmetric — so it is not a partial order at all, and prefix's
antisymmetry (`ext_antisymm`, `Core.Verification.AtTheLog`) has no analogue, and
binding is not forced over it (`factSet_not_injective`). `characterization` holds over
it regardless. -/

/-- Element inclusion: every entry of `w` occurs in `w'`. -/
def Incl (w w' : Record Entry) : Prop := ∀ e, e ∈ w → e ∈ w'

theorem incl_refl (w : Record Entry) : Incl w w := fun _ he => he

theorem incl_trans {w w' w'' : Record Entry} (h₁ : Incl w w') (h₂ : Incl w' w'') :
    Incl w w'' := fun e he => h₂ e (h₁ e he)

/-- The inclusion growth: fact bases grow by inclusion. -/
def inclGrowth (Entry : Type) : Growth (Record Entry) := ⟨Incl, incl_refl⟩

/-- Inclusion is not antisymmetric: `[e]` includes into `[e, e]` and back. -/
theorem incl_not_antisymm (e : Entry) :
    ∃ w w' : Record Entry, Incl w w' ∧ Incl w' w ∧ w ≠ w' := by
  refine ⟨[e], [e, e], ?_, ?_, ?_⟩
  · intro a ha; simp at ha; simp [ha]
  · intro a ha; simp at ha; simp [ha]
  · simp

/-- Non-vacuity witness for the inclusion instance, mirroring
    `idCommitment` (`Log.ListModel`): `Comm := Record`, `C := id`, the extension check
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

/-- **A claim positive in presence is monotone wherever growth erases
    nothing.** If adding entries never falsifies `φ`, growth that only ever adds
    entries never does. -/
theorem positive_presence_monotone {G : Growth (Record Entry)} (hG : ErasesNothing G)
    {φ : Claim Entry Context} (hφ : ∀ w w' ξ, Incl w w' → φ w ξ → φ w' ξ) : Monotone G φ :=
  fun w w' ξ h hg => hφ w w' ξ (hG w w' hg) h

/-! ## Growth that overwrites, and a commitment that forgets -/

/-- Growth that may overwrite erases: under total growth, where any record may
    follow any other (`totalGrowth`), `[0]` may be followed by `[]`. -/
theorem overwrite_erases : ¬ ErasesNothing (totalGrowth (Record Nat)) := fun h =>
  absurd (h [0] [] trivial 0 (List.mem_singleton_self 0)) (by simp)

/-- The identity commitment to records that may be overwritten. -/
def overwriteCommitment : Commitment (totalGrowth (Record Nat)) (Record Nat) :=
  ⟨id, Unit, fun _ _ _ => True, fun _ _ _ _ => trivial, fun _ _ _ => ⟨(), trivial⟩⟩

/-- A record that may be overwritten erases: some presence claim does not
    endure, since `[0]` may be followed by `[]`. -/
theorem overwrite_presence_not_verifiable :
    ¬ ∀ e : Nat, Verifiable oracle () overwriteCommitment.C (totalGrowth (Record Nat)).grow
      (present Bool e) := fun h =>
  absurd ((presence_endures_iff_erases_nothing (totalGrowth (Record Nat)) overwriteCommitment).mpr h
    [0] [] trivial 0 (List.mem_singleton_self 0)) (by simp)

/-- A commitment to inclusion growth that keeps only which entries occur,
    forgetting order and multiplicity. -/
def factSet (E : Type) : Commitment (inclGrowth E) (E → Prop) where
  C w := fun e => e ∈ w
  VCProof := Unit
  VC h₀ h _ := ∀ e, h₀ e → h e
  sound _ _ _ h := h
  complete _ _ h := ⟨(), h⟩

/-- **A commitment to inclusion growth need not bind**: `[e]` and `[e, e]` have
    the same entries. -/
theorem factSet_not_injective {E : Type} (e : E) :
    (factSet E).C [e] = (factSet E).C [e, e] ∧ ([e] : List E) ≠ [e, e] := by
  refine ⟨funext fun x => propext ?_, by simp⟩
  simp [factSet]

end Factoring

/-! ## An instance

Inclusion growth erases nothing, by definition: a fact base is a
monimograph. Growth by appending is the log's case
(`Factoring.prefix_erases_nothing`). -/

example : Factoring.ErasesNothing (Factoring.inclGrowth Nat) := fun _ _ h => h
