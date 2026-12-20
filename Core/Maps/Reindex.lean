import Core.Foundation.Model

/-!
# Core.Maps.Reindex — reindexing, image, and Conservation

**Rank: maps (2).** It reads the foundation's three conditions
(`Determined`, `Monotone`, `Certifiable`, in `Core.Foundation.Model`) and
nothing else, and contributes the two operations of records on claims,
reindexing and existential image, with the conditions' stability under
them. Its law is Conservation: carried along a retraction, a claim neither
gains nor loses trust owed (`conservation_determined_iff`,
`conservation_monotone_iff`, `conservation_certifiable_iff`). The module
forces no component. It acts on claims with operations on records and asks
which of the three conditions each operation keeps. One component is treated
beside them: what a domain records beside the record, a design
(`Core.Maps.Design`), which `Core.Maps.DesignReduction` absorbs into the
bare record. The one closure the stratum needs beyond `Stratum.Closed`, for
`∨`, is named where it is used (`Core.Maps.Formers`).

This module gives the two operations of records on claims, each first used
here:

* **reindexing** along a map of records `f : R' → R`, `reindex f φ`, which
  reads `φ` at `f w`;
* **existential image** along a relation `ρ` on records, `image ρ φ`, true
  at `w'` when `φ` holds at some `w` with `ρ w w'`.

Monotonicity is a statement about the image along the growth: a claim is
monotone exactly when its image along the growth implies it
(`monotone_iff_image_le`). The conditions are stable under reindexing:
monotonicity along a map that carries growth to growth (`Monotone.pull`),
determination along any map, since a map of records leaves the context
alone (`Determined.pull`), and certifiability along a map the stratum
admits, at a closed stratum (`Certifiable.pull`). Stability reflects along a
retraction (`reflect`): where `r ∘ s` is the identity, a class stable under
reindexing along `s` holds of `φ` whenever it holds of `reindex r φ`.

Determination is the special case of a claim that factors through the
projection onto the record: a determined claim is its record-only
projection, read at any context (`determinedProj`, `determined_iff_factors`),
and for a determined claim monotonicity is up-closure of that projection
along the growth (`monotone_iff_projUpClosed`).
-/

namespace Factoring

universe u

variable {R R' X : Type}

/-! ## Reindexing and existential image -/

/-- Reindexing along a map of records: `φ`, read at the record's image. -/
def reindex (f : R' → R) (φ : R → X → Prop) : R' → X → Prop :=
  fun w ξ => φ (f w) ξ

/-- Existential image along a relation on records: true at `w'` when `φ` holds
    at some record related to it, in the same context. -/
def image (ρ : R → R' → Prop) (φ : R → X → Prop) : R' → X → Prop :=
  fun w' ξ => ∃ w, ρ w w' ∧ φ w ξ

/-- **Monotonicity is closure under the image along the growth.** A claim is
    monotone exactly when, wherever it held at a record the current one grew
    from, it holds now. -/
theorem monotone_iff_image_le (G : Growth R) (φ : R → X → Prop) :
    Monotone G φ ↔ ∀ w ξ, image G.grow φ w ξ → φ w ξ :=
  ⟨fun h w ξ ⟨w₀, hg, hφ⟩ => h w₀ w ξ hφ hg, fun h w w' ξ hφ hg => h w' ξ ⟨w, hg, hφ⟩⟩

/-- **Monotonicity is stable under reindexing along a growth map**: a map that
    carries growth to growth carries a monotone claim to a monotone one. -/
theorem Monotone.pull {G' : Growth R'} {G : Growth R} (f : R' → R)
    (hf : ∀ w w', G'.grow w w' → G.grow (f w) (f w')) {φ : R → X → Prop}
    (h : Monotone G φ) : Monotone G' (reindex f φ) :=
  fun w w' ξ hφ hg => h _ _ ξ hφ (hf w w' hg)

/-- **Determination is stable under reindexing along any map**: a map of
    records leaves the context alone. -/
theorem Determined.pull (f : R' → R) {φ : R → X → Prop} (h : Determined φ) :
    Determined (reindex f φ) :=
  fun w => h (f w)

/-- **Certifiability is stable under reindexing along an admissible map**, at
    a closed stratum: the checker reads the record's image. -/
theorem Certifiable.pull {S : Stratum.{u}} (hS : S.Closed) {eR : S.Enc R} {eR' : S.Enc R'} {f : R' → R}
    (hf : S.Fn eR' eR f) {φ : R → X → Prop} (h : Certifiable S eR φ) :
    Certifiable S eR' (reindex f φ) := by
  obtain ⟨W, eW, Chk, hChk, hφ⟩ := h
  exact ⟨W, eW, fun w t => Chk (f w) t,
    hS.dec_comp (f := fun q : R' × W => (f q.1, q.2)) hChk
      (hS.fn_pair (hS.fn_comp hf hS.fn_fst) hS.fn_snd),
    fun w ξ => hφ (f w) ξ⟩

/-- **Certifiability given the context is stable under reindexing along an
    admissible map**, at a closed stratum: the checker reads the record's image
    alongside the unchanged context. -/
theorem CertifiableGiven.pull {S : Stratum.{u}} (hS : S.Closed) {eR : S.Enc R} {eR' : S.Enc R'}
    {eX : S.Enc X} (r : R' → R) (hr : S.Fn eR' eR r) {φ : R → X → Prop}
    (h : CertifiableGiven S eR eX φ) :
    CertifiableGiven S eR' eX (reindex r φ) :=
  Certifiable.pull hS (hS.fn_pair (hS.fn_comp hr hS.fn_fst) hS.fn_snd) h

/-- **Reflection along a retraction.** If `r ∘ s` is the identity and the
    class `P` receives the reindexing along `s` of every member of `P'`, then
    `P` holds of `φ` whenever `P'` holds of `reindex r φ`: reindexing that back
    along `s` returns `φ`. -/
theorem reflect (P : (R → X → Prop) → Prop) (P' : (R' → X → Prop) → Prop)
    (r : R' → R) (s : R → R') (hrs : ∀ w, r (s w) = w)
    (stable : ∀ ψ, P' ψ → P (reindex s ψ)) {φ : R → X → Prop}
    (h : P' (reindex r φ)) : P φ := by
  have hφ : reindex s (reindex r φ) = φ := funext fun w => funext fun ξ => by
    show φ (r (s w)) ξ = φ w ξ
    rw [hrs]
  exact hφ ▸ stable _ h

/-! ## The determined projection -/

section DeterminedProj

variable [Nonempty X]

/-- The record-only projection `φ̂` of a determined claim, read at a context
    the claim does not depend on (`[Nonempty X]` licenses picking one). -/
noncomputable def determinedProj (φ : R → X → Prop) (_hd : Determined φ) : R → Prop :=
  fun w => φ w Classical.ofNonempty

theorem determinedProj_iff {φ : R → X → Prop} (hd : Determined φ) (w : R) (ξ : X) :
    determinedProj φ hd w ↔ φ w ξ :=
  hd w Classical.ofNonempty ξ

/-- For a determined monotone `φ`, the projection `φ̂` holds along the growth. -/
theorem determinedProj_monotone (G : Growth R) {φ : R → X → Prop} (hd : Determined φ)
    (hm : Monotone G φ) (w w' : R) (h : determinedProj φ hd w) (hg : G.grow w w') :
    determinedProj φ hd w' :=
  (determinedProj_iff hd w' Classical.ofNonempty).mpr
    (hm w w' Classical.ofNonempty ((determinedProj_iff hd w Classical.ofNonempty).mp h) hg)

/-- A determined claim is its record-only projection, read at every context. -/
theorem determined_eq_proj {φ : R → X → Prop} (hd : Determined φ) :
    φ = fun w _ => determinedProj φ hd w :=
  funext fun w => funext fun ξ => propext (determinedProj_iff hd w ξ).symm

/-- **Determination is factoring through the record**: `φ` is determined iff
    it is some record-only predicate `ψ`, read at every context, that is, iff
    it is in the image of reindexing along the projection `R × X → R`. -/
theorem determined_iff_factors (φ : R → X → Prop) :
    Determined φ ↔ ∃ ψ : R → Prop, φ = fun w _ => ψ w := by
  constructor
  · intro hd
    exact ⟨determinedProj φ hd, determined_eq_proj hd⟩
  · rintro ⟨ψ, rfl⟩
    exact fun _ _ _ => Iff.rfl

/-- Up-closure along the growth: the record-only form of `Monotone`. -/
def UpClosed (G : Growth R) (ψ : R → Prop) : Prop := ∀ w w', G.grow w w' → ψ w → ψ w'

/-- **For a determined claim, monotonicity is up-closure of its projection.**
    Forward, `determinedProj_monotone`; back, up-closure transports across the
    projection at a fixed context. -/
theorem monotone_iff_projUpClosed (G : Growth R) {φ : R → X → Prop} (hd : Determined φ) :
    Monotone G φ ↔ UpClosed G (determinedProj φ hd) := by
  constructor
  · intro hm w w' hg h
    exact determinedProj_monotone G hd hm w w' h hg
  · intro hup w w' ξ hφ hg
    have h1 : determinedProj φ hd w := (determinedProj_iff hd w ξ).mpr hφ
    exact (determinedProj_iff hd w' ξ).mp (hup w w' hg h1)

end DeterminedProj

/-!
## Carrying a claim to another record, and Conservation

A claim settled over one record is read over another: a record that extends
it with entries of new kinds, a record that carries its commitments, or a
record holding two views of one history. This asks which conditions the
carrying keeps, and which trust it moves. It forces no component and takes
none as given beyond the foundation's. Carrying is the two operations
above: reindexing along a map of records (Conservation, here) and
existential image along a relation (Image, `Core.Maps.Image`). Equivocation
is a claim reindexed along a pair of growth maps (`Log.Equivocation`).

**Conservation.** A neutral extension of the record neither cures nor
creates the trust a claim owes. Read a claim `φ` over a larger record type
`R'` through a map `r : R' → R` that has a section `s` (`r ∘ s` the
identity): the reindexed claim `reindex r φ` is determined, monotone or
certifiable exactly when `φ` is. Each clause is `reflect` at the retraction,
with the condition's stability under reindexing along `r` and along `s`:

* determination along any maps (`conservation_determined_iff`);
* monotonicity along growth maps (`conservation_monotone_iff`);
* certifiability along maps the stratum admits, at a closed stratum
  (`conservation_certifiable_iff`, through `Certifiable.pull`).

The log's coproduct alphabet, a record of entries extended with entries of
new kinds and the erasure of those, is the example
(`Core.Maps.AtTheLog`).
-/

section Conservation
variable {R R' X : Type} {S : Stratum.{u}}

/-- **Conservation, determination.** Reindexing along a map with a section
    preserves and reflects determination. -/
theorem conservation_determined_iff (r : R' → R) (s : R → R') (hrs : ∀ w, r (s w) = w)
    {φ : R → X → Prop} : Determined (reindex r φ) ↔ Determined φ :=
  ⟨reflect Determined Determined r s hrs (fun _ h => Determined.pull s h), Determined.pull r⟩

/-- **Conservation, monotonicity.** Reindexing along a growth map with a
    section that is a growth map preserves and reflects monotonicity. -/
theorem conservation_monotone_iff {G : Growth R} {G' : Growth R'} (r : R' → R) (s : R → R')
    (hrs : ∀ w, r (s w) = w) (hr : ∀ w w', G'.grow w w' → G.grow (r w) (r w'))
    (hs : ∀ w w', G.grow w w' → G'.grow (s w) (s w')) {φ : R → X → Prop} :
    Monotone G' (reindex r φ) ↔ Monotone G φ :=
  ⟨reflect (Monotone G) (Monotone G') r s hrs (fun _ h => Monotone.pull s hs h),
    Monotone.pull r hr⟩

/-- **Conservation, certifiability**, at a closed stratum: reindexing along an
    admissible map with an admissible section preserves and reflects
    certifiability. -/
theorem conservation_certifiable_iff (hS : S.Closed) {eR : S.Enc R} {eR' : S.Enc R'}
    (r : R' → R) (s : R → R') (hrs : ∀ w, r (s w) = w) (hr : S.Fn eR' eR r)
    (hs : S.Fn eR eR' s) {φ : R → X → Prop} :
    Certifiable S eR' (reindex r φ) ↔ Certifiable S eR φ :=
  ⟨reflect (Certifiable S eR) (Certifiable S eR') r s hrs (fun _ h => Certifiable.pull hS hs h),
    Certifiable.pull hS hr⟩

/-- **Conservation, certifiability given the context**, at a closed stratum:
    reindexing along an admissible map with an admissible section preserves and
    reflects certifiability given the context. -/
theorem conservation_certifiableGiven_iff (hS : S.Closed) {eR : S.Enc R} {eR' : S.Enc R'}
    {eX : S.Enc X} (r : R' → R) (s : R → R') (hrs : ∀ w, r (s w) = w) (hr : S.Fn eR' eR r)
    (hs : S.Fn eR eR' s) {φ : R → X → Prop} :
    CertifiableGiven S eR' eX (reindex r φ) ↔ CertifiableGiven S eR eX φ :=
  ⟨reflect (CertifiableGiven S eR eX) (CertifiableGiven S eR' eX) r s hrs
      (fun _ h => CertifiableGiven.pull hS s hs h),
    CertifiableGiven.pull hS r hr⟩

end Conservation

end Factoring
