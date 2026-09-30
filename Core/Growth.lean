import Core.Endurance

/-!
# Growth — the list model over any reflexive growth relation

`Core.Model` fixes `⊑` as list-prefix, and the paper's prose leans on records being
**append-only**. That premise does no work in the central result: `Core.Factoring`
states the trichotomy over any record type with a reflexive growth relation, and
this module reads it back at the list model with the growth left free.

* `Factoring.trichotomy` holds over any reflexive growth: with an extension
  proof sound and complete for it, a certifiable claim has an enduring scheme
  iff it is monotone over that growth. `Factoring.snapshot` takes the
  commitment function and its injectivity and no growth relation at all.
* **Element inclusion** (`Incl`, `inclGrowth`) is a second instance: a reflexive
  order that is not a prefix order, and the order CALM's monotonicity lives over.
* `presence_endures_iff_erases_nothing`: over any reflexive growth, every claim
  that an entry is present endures exactly when growth erases nothing.
  `erases_nothing_of_presence_verifiable` is its necessity half at every
  stratum, with no closure and no extension proof.

The two legs are generic for different reasons. Endurance is generic because
monotonicity absorbs what transitivity would supply: the enduring verifier reaches
the presented record from its anchor by applying monotonicity twice, never composing
two growth steps (`Factoring.enduringVerifier_sound`). Snapshot is generic because
growth never enters.
-/

namespace EonEalm

universe u

variable {Entry Context : Type} [Nonempty Context]

/-! ## Element inclusion, which is not a prefix order

The order CALM's monotonicity is stated over is set inclusion on fact bases, not
prefix on a log. `Incl` is its shape here: reflexive, transitive, and **not**
antisymmetric — so it is not a partial order at all, and `Core.Model`'s
`ext_antisymm` has no analogue. `Factoring.trichotomy` holds over it regardless. -/

/-- Element inclusion: every entry of `w` occurs in `w'`. -/
def Incl (w w' : Record Entry) : Prop := ∀ e, e ∈ w → e ∈ w'

theorem incl_refl (w : Record Entry) : Incl w w := fun _ he => he

/-- The inclusion growth: fact bases grow by inclusion. -/
def inclGrowth (Entry : Type) : Factoring.Growth (Record Entry) := ⟨Incl, incl_refl⟩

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
def inclIdCommitment : Factoring.Commitment (inclGrowth Entry) (Record Entry) where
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
def ErasesNothing (G : Factoring.Growth (Record Entry)) : Prop := ∀ w w', G.grow w w' → Incl w w'

/-- The claim that the entry `e` is present in the record. -/
def present (Context : Type) (e : Entry) : Claim Entry Context := fun w _ => e ∈ w

omit [Nonempty Context] in
/-- A presence claim reads only the record. -/
theorem present_determined (e : Entry) : Factoring.Determined (present Context e) :=
  fun _ _ _ => Iff.rfl

omit [Nonempty Context] in
/-- Appending can only add entries, so a membership witness for `w`
    survives to any `w'` extending it: presence is monotone over prefix
    growth. -/
theorem present_monotone (e : Entry) :
    Factoring.Monotone (prefixGrowth Entry) (present Context e) := by
  rintro w _ _ hmem ⟨u, rfl⟩
  exact List.mem_append_left u hmem

/-- Growth erases nothing exactly when every presence claim is monotone over
    it. The backward direction reads monotonicity at any one context. -/
theorem erases_nothing_iff (G : Factoring.Growth (Record Entry)) :
    ErasesNothing G ↔ ∀ e, Factoring.Monotone G (present Context e) :=
  ⟨fun h _ w w' _ he hg => h w w' hg _ he,
   fun h w w' hg e he => h e w w' Classical.ofNonempty he hg⟩

/-- **Erasure's necessity, at every stratum.** For records growing by any
    reflexive relation `G`, if every claim that an entry is present is
    verifiable along `G` at a stratum `S`, over any commitment function `C`,
    then `G` is contained in inclusion: growth erases nothing. `S` need not be
    closed and `C` need carry no extension proof. Each presence claim is
    monotone by `Factoring.Verifiable.monotone`, and `erases_nothing_iff`
    reads monotonicity of every presence claim as containment in inclusion. -/
theorem erases_nothing_of_presence_verifiable {S : Stratum.{u}}
    (G : Factoring.Growth (Record Entry)) {Comm : Type} {eC : S.Enc Comm}
    {C : Record Entry → Comm}
    (h : ∀ e, Factoring.Verifiable S eC C G.grow (present Context e)) :
    ErasesNothing G :=
  (erases_nothing_iff G).mpr fun e => (h e).monotone

/-- **Presence endures exactly when growth erases nothing.** For records growing
    by any reflexive relation `G`, over a commitment whose extension proof is
    sound and complete for `G`, every claim that an entry is present has an
    enduring scheme iff `G` is contained in inclusion. Necessity is
    `erases_nothing_of_presence_verifiable`. Sufficiency builds the scheme by
    `Factoring.trichotomy`'s sufficiency at the oracle stratum: a presence claim
    is always certifiable there, and growth that erases nothing keeps it
    monotone. -/
theorem presence_endures_iff_erases_nothing (G : Factoring.Growth (Record Entry))
    {Comm : Type} (Γ : Factoring.Commitment G Comm) :
    ErasesNothing G ↔ ∀ e, Factoring.Verifiable oracle () Γ.C G.grow (present Context e) :=
  ⟨fun h e => (Factoring.trichotomy (eR := ()) oracle_closed Γ () trivial trivial _).mpr
      ⟨⟨Unit, (), fun w _ => e ∈ w, trivial, fun _ _ => ⟨fun h => ⟨(), h⟩, fun ⟨_, h⟩ => h⟩⟩,
        fun w w' _ he hg => h w w' hg e he⟩,
    erases_nothing_of_presence_verifiable G⟩

/-! ## An existential entry-claim, monotone over `Ext`

The paper's Refutation law reads "some entry
refutes `c`" as a monotone claim; this is the theorem behind it. `Ext`/`⊑`
only ever appends
(`Core.Model.Ext`), so any entry a record already carries survives every
extension — the general fact below,
stated for an arbitrary entry predicate `p` since this file carries no refutation
vocabulary of its own to specialize against; the calculus instantiates `p` to
its own refutation predicate on entries. -/

omit [Nonempty Context] in
/-- **`existsEntry_monotone`**: for any entry predicate `p`, "some entry of the
    record satisfies `p`" is `Monotone` — the same two-line append argument
    `Effective.NonCertifiable.stuckClaim_monotone` and
    `present_monotone` each use for their own fixed predicate,
    generalized to an arbitrary one. Serves the paper's Refutation law,
    "some entry refutes `c`" is monotone: that claim is the case
    `p := refutes · c`. -/
theorem existsEntry_monotone (p : Entry → Prop) :
    Factoring.Monotone (prefixGrowth Entry) (fun w (_ : Context) => ∃ e ∈ w, p e) := by
  rintro w w' _ ⟨e, hmem, hp⟩ ⟨u, rfl⟩
  exact ⟨e, List.mem_append_left u hmem, hp⟩

/-! ## The restriction cure

`Factoring.trichotomy` shows *reflexivity* alone builds an enduring scheme once
`φ` is already `Monotone`. The complementary fact: fixing a claim to a single
vantage point `w_t` (its "as-of-`t` restriction") is `Monotone` for **every** `φ`,
and the property doing that work is *transitivity* of `⊑` — reflexivity never
appears in the proof below. Stating both side by side is the paper's asymmetry
claim made mechanical, not merely asserted: `Factoring.trichotomy` consumes
`Growth.refl` and nothing else of growth; `asOf_monotone` consumes `ext_trans` and
nothing else. -/

/-- The as-of-`t` restriction of `φ`: true at `w` once the anchor record `w_t` has
    already been reached (`w_t ⊑ w`) and `φ` held there. -/
def asOf (w_t : Record Entry) (φ : Claim Entry Context) : Claim Entry Context := fun w ξ => w_t ⊑ w ∧ φ w_t ξ

omit [Nonempty Context] in
/-- **The restriction cure.** `asOf w_t φ` is `Monotone` for every `φ`, by
    transitivity of `⊑` alone: extending past `w` extends past `w_t` too. -/
theorem asOf_monotone (w_t : Record Entry) (φ : Claim Entry Context) : Factoring.Monotone (prefixGrowth Entry) (asOf w_t φ) :=
  fun _w _w' _ξ ⟨hwt, hφ⟩ hww' => ⟨ext_trans hwt hww', hφ⟩

omit [Nonempty Context] in
/-- **The restriction's missing half.** `asOf_monotone` shows the restricted
    claim is cheap in the sense that monotone claims are cheap in general
    (`fun _ _ => True` is monotone too); this closes the vacuity objection
    by tying the restriction back
    to `φ` itself: at the anchor `w_t` exactly, `asOf w_t φ` is *equivalent*
    to `φ`, not merely implied by it. `ext_refl` supplies the forward
    direction (reflexivity, the complement to `asOf_monotone`'s transitivity),
    and the backward direction is definitional. -/
theorem asOf_at_anchor (w_t : Record Entry) (φ : Claim Entry Context) (ξ : Context) :
    asOf w_t φ w_t ξ ↔ φ w_t ξ :=
  ⟨fun h => h.2, fun h => ⟨ext_refl w_t, h⟩⟩

omit [Nonempty Context] in
/-- `asOf w_t φ` inherits `Determined` from `φ`: the first conjunct never
    mentions `ξ`, and the second is `hd` applied at the single fixed point `w_t`. -/
theorem asOf_determined {φ : Claim Entry Context} (hd : Factoring.Determined φ) (w_t : Record Entry) :
    Factoring.Determined (asOf w_t φ) := by
  intro w ξ ξ'
  constructor
  · rintro ⟨hext, hφ⟩; exact ⟨hext, (hd w_t ξ ξ').mp hφ⟩
  · rintro ⟨hext, hφ⟩; exact ⟨hext, (hd w_t ξ ξ').mpr hφ⟩

omit [Nonempty Context] in
/-- **Every determined claim has a monotone as-of-`t` restriction, hence an
    enduring scheme** — the restriction cure composed with
    `endurance_iff_monotone`: pin `φ` to a fixed vantage point, get
    monotonicity for free by transitivity, and the enduring scheme follows with
    no further hypothesis on `φ` itself (in particular `φ` need not be
    `Monotone`). -/
theorem asOf_enduring {Comm : Type} (Γ : Factoring.Commitment (prefixGrowth Entry) Comm)
    (φ : Claim Entry Context) (hd : Factoring.Determined φ) (w_t : Record Entry) :
    ∃ S : Scheme Γ (asOf w_t φ), EnduringSound S :=
  (endurance_iff_monotone Γ (asOf w_t φ) (asOf_determined hd w_t)).mpr (asOf_monotone w_t φ)

end EonEalm
