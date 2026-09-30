import Core.Endurance

/-!
# Growth — the list model over any reflexive growth relation

`Core.Model` fixes `⊑` as list-prefix, and the paper's prose leans on records being
**append-only**. That premise does no work in the central result: `Core.Factoring`
states the trichotomy over any record type with a reflexive growth relation, and
this module reads it back at the list model with the growth left free.

* `endurance_iff_monotone_over`: over any reflexive relation `grow`, with an
  extension proof sound and complete for it, a determined, certifiable claim has an
  enduring scheme iff it is monotone over `grow`. It is `Factoring.trichotomy` at
  the oracle stratum.
* **Element inclusion** (`Incl`, `inclGrowth`) is a second instance: a reflexive
  order that is not a prefix order, and the order CALM's monotonicity lives over.
* `snapshot_characterization_orderfree`: the snapshot leg takes the commitment
  function and its injectivity and no growth relation at all.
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

/-- **`Core.Endurance`'s biconditional over an arbitrary growth relation.**
    `Factoring.trichotomy` at the oracle stratum, with the commitment taken apart
    into the two obligations that face the order — `VC`'s soundness and
    completeness — so the hypothesis list is exactly what the proof consumes.
    `binding` does not appear: the enduring leg never uses it, and `hrefl` is the
    only property of `grow` required. -/
theorem endurance_iff_monotone_over
    (grow : Record Entry → Record Entry → Prop) (hrefl : ∀ w, grow w w)
    {Comm : Type} (C : Record Entry → Comm) (VCProof : Type)
    (VC : Comm → Comm → VCProof → Prop)
    (vc_sound : ∀ w₀ w h₀ h π, VC h₀ h π → h₀ = C w₀ → h = C w → grow w₀ w)
    (vc_complete : ∀ w₀ w, grow w₀ w → ∃ π, VC (C w₀) (C w) π)
    (φ : Claim Entry Context) (hd : Factoring.Determined φ) (hnp : HasChecker (determinedProj φ hd)) :
    (∃ (Proof : Type) (V : Comm → Proof → Prop),
        (∀ w ξ, φ w ξ → ∃ c, V (C w) c) ∧
        (∀ w c, V (C w) c → ∀ w' ξ, grow w w' → φ w' ξ))
      ↔ (∀ w w' ξ, φ w ξ → grow w w' → φ w' ξ) := by
  let G : Factoring.Growth (Record Entry) := ⟨grow, hrefl⟩
  let Γ : Factoring.Commitment G Comm :=
    ⟨C, VCProof, VC, fun w₀ w π h => vc_sound w₀ w _ _ π h rfl rfl, vc_complete⟩
  have hcert : Factoring.Certifiable oracle () φ :=
    certifiable_iff_proj.mpr ⟨hd, (certifiable_oracle_iff _).mpr hnp⟩
  have h := Factoring.trichotomy (eR := ()) (eC := ()) oracle_closed Γ () trivial trivial φ
  exact ⟨fun ⟨P, V, hc, hs⟩ => (h.mp ⟨P, (), V, trivial, hc, hs⟩).2,
    fun hm => let ⟨P, _, V, _, hc, hs⟩ := h.mpr ⟨hcert, hm⟩; ⟨P, V, hc, hs⟩⟩

/-! ## Element inclusion, which is not a prefix order

The order CALM's monotonicity is stated over is set inclusion on fact bases, not
prefix on a log. `Incl` is its shape here: reflexive, transitive, and **not**
antisymmetric — so it is not a partial order at all, and `Core.Model`'s
`ext_antisymm` has no analogue. The biconditional holds over it regardless. -/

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

/-- The biconditional over inclusion. Nothing in the proof noticed the change of
    order. Inhabited by `inclIdCommitment`. -/
theorem endurance_iff_monotone_incl
    {Comm : Type} (C : Record Entry → Comm) (VCProof : Type)
    (VC : Comm → Comm → VCProof → Prop)
    (vc_sound : ∀ w₀ w h₀ h π, VC h₀ h π → h₀ = C w₀ → h = C w → Incl w₀ w)
    (vc_complete : ∀ w₀ w, Incl w₀ w → ∃ π, VC (C w₀) (C w) π)
    (φ : Claim Entry Context) (hd : Factoring.Determined φ) (hnp : HasChecker (determinedProj φ hd)) :
    (∃ (Proof : Type) (V : Comm → Proof → Prop),
        (∀ w ξ, φ w ξ → ∃ c, V (C w) c) ∧
        (∀ w c, V (C w) c → ∀ w' ξ, Incl w w' → φ w' ξ))
      ↔ (∀ w w' ξ, φ w ξ → Incl w w' → φ w' ξ) :=
  endurance_iff_monotone_over Incl incl_refl C VCProof VC vc_sound vc_complete φ hd hnp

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
    `Witness.Cells.inclusionClaim_monotone` each use for their own fixed predicate,
    generalized to an arbitrary one. Serves the paper's Refutation law,
    "some entry refutes `c`" is monotone: that claim is the case
    `p := refutes · c`. -/
theorem existsEntry_monotone (p : Entry → Prop) :
    Factoring.Monotone (prefixGrowth Entry) (fun w (_ : Context) => ∃ e ∈ w, p e) := by
  rintro w w' _ ⟨e, hmem, hp⟩ ⟨u, rfl⟩
  exact ⟨e, List.mem_append_left u hmem, hp⟩

/-! ## The snapshot leg — order-free by construction -/

/-- **The snapshot characterization with no order in sight.** `φ` admits a
    snapshot-sound scheme over an injective commitment function iff `φ` is
    record-determined and `φ̂` is certifiable: `Factoring.snapshot` at the oracle
    stratum. The surviving hypotheses are `C` and injectivity, nothing else. -/
theorem snapshot_characterization_orderfree {Comm : Type}
    (C : Record Entry → Comm) (hbind : ∀ w w', C w = C w' → w = w') (φ : Claim Entry Context) :
    (∃ (Proof : Type) (V : Comm → Proof → Prop),
        (∀ w ξ, φ w ξ → ∃ c, V (C w) c) ∧
        (∀ w c, V (C w) c → ∀ ξ, φ w ξ))
      ↔ ∃ hd : Factoring.Determined φ, HasChecker (determinedProj φ hd) := by
  have h := Factoring.snapshot (eR := ()) (eC := ()) oracle_closed C hbind trivial trivial φ
  refine ⟨fun ⟨P, V, hc, hs⟩ => ?_, fun hn => ?_⟩
  · obtain ⟨hd, hn⟩ := certifiable_iff_proj.mp
      (h.mp ⟨P, (), V, trivial, hc, fun w c hv _ ξ hw => hw ▸ hs w c hv ξ⟩)
    exact ⟨hd, (certifiable_oracle_iff _).mp hn⟩
  · obtain ⟨hd, hn⟩ := hn
    obtain ⟨P, _, V, _, hc, hs⟩ :=
      h.mpr (certifiable_iff_proj.mpr ⟨hd, (certifiable_oracle_iff _).mpr hn⟩)
    exact ⟨P, V, hc, fun w c hv ξ => hs w c hv w ξ rfl⟩

/-! ## The restriction cure

`endurance_iff_monotone_over` above shows *reflexivity* alone builds an enduring
scheme once `φ` is already `Monotone`. The complementary fact: fixing a claim to a
single vantage point `w_t` (its "as-of-`t` restriction") is `Monotone` for **every**
`φ`, and the property doing that work is *transitivity* of `⊑` — reflexivity never
appears in the proof below. Stating both side by side is the paper's asymmetry
claim made mechanical, not merely asserted: `endurance_iff_monotone_over` consumes
`hrefl` and nothing else; `asOf_monotone` consumes `ext_trans` and nothing else. -/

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
    `hasChecker_trivial` exists to pre-empt, by tying the restriction back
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

/-- `asOf w_t φ` inherits `HasChecker` from `φ`'s: the same witness/checker
    pair for `φ`'s determined projection at the single point `w_t`, guarded by
    `w_t ⊑ w`. -/
theorem asOf_hasChecker {φ : Claim Entry Context} (hd : Factoring.Determined φ)
    (hnp : HasChecker (determinedProj φ hd)) (w_t : Record Entry) :
    HasChecker (determinedProj (asOf w_t φ) (asOf_determined hd w_t)) := by
  obtain ⟨Witness, Chk, hchk⟩ := hnp
  refine ⟨Witness, fun w t => w_t ⊑ w ∧ Chk w_t t, fun w => ⟨?_, ?_⟩⟩
  · intro h
    obtain ⟨hext, hφ⟩ := (determinedProj_iff (asOf_determined hd w_t) w (Classical.ofNonempty)).mp h
    obtain ⟨t, ht⟩ := (hchk w_t).mp ((determinedProj_iff hd w_t (Classical.ofNonempty)).mpr hφ)
    exact ⟨t, hext, ht⟩
  · rintro ⟨t, hext, ht⟩
    refine (determinedProj_iff (asOf_determined hd w_t) w (Classical.ofNonempty)).mpr ⟨hext, ?_⟩
    exact (determinedProj_iff hd w_t (Classical.ofNonempty)).mp ((hchk w_t).mpr ⟨t, ht⟩)

/-- **Every determined, certifiable claim has a monotone as-of-`t` restriction,
    hence an enduring scheme** — the restriction cure composed with
    `endurance_construction`: pin `φ` to a fixed vantage point, get
    monotonicity for free by transitivity, and the enduring scheme follows with
    no further hypothesis on `φ` itself (in particular `φ` need not be
    `Monotone`). -/
theorem asOf_enduring {Comm : Type} (Γ : Factoring.Commitment (prefixGrowth Entry) Comm) (φ : Claim Entry Context)
    (hd : Factoring.Determined φ) (hnp : HasChecker (determinedProj φ hd)) (w_t : Record Entry) :
    ∃ S : Scheme Γ (asOf w_t φ), EnduringSound S :=
  endurance_construction Γ (asOf w_t φ) (asOf_determined hd w_t)
    (asOf_monotone w_t φ) (asOf_hasChecker hd hnp w_t)

end EonEalm
