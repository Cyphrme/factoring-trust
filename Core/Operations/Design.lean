import Core.Verification.Characterization

/-!
# Part 3: what the record carries

The characterization takes the record as given. A domain chooses part of it: which
facts the record carries beside what it already holds. A **design**
`o : R → X → D` says what the record carries at record `w` in context `ξ`,
and a verifier reads the designed record `(w, o w ξ)`: the record is
extended by what is recorded, and the growth is the record's own. A design
changes what the record carries, not how it grows, so the monotonicity a
claim needs is the same under every design.

* `DeterminedUnder o φ`: the designed record fixes `φ`. `CertifiableUnder`:
  a checker in the stratum that reads the designed record alone decides `φ`.
* Recording nothing is the bare record: determination under it is
  determination itself (`determinedUnder_const_iff`).
* Recording one component of a context split in two is determination and
  certifiability of the claim read over the record extended by that
  component (`determinedUnder_fst_iff`, `certifiableUnder_fst_iff`), so the
  characterization applies to it.

## The results

* `record_more_keeps`: if what one design records is a function of the
  record and of what a second records, every claim the first determines,
  the second determines. `record_more_keeps_certifiable` is its
  certifiability half, when that function is admissible in a closed stratum.
* `record_more_gains`: a design that tells apart two contexts at a record
  where another does not determines a claim the other does not.
* `certifiableUnder_iff_given`: over a design admissible in the stratum, a
  claim the design determines is certifiable under it exactly when it is
  certifiable given the context. What is left to check once the designed
  record fixes the claim does not depend on the design.
* `certifiable_iff_det_given_at`: **certifiability is determination and
  certifiability given the context**, at every closed stratum. A checker
  reading the record alone gives one reading the record and the context; back,
  a determined claim's checker may take the context as part of its witness.
  So certifiability is not a third coordinate beside the two: the cube of
  owed trust is over determination, certifiability given the context and
  monotonicity (`Profile`).
* `characterization_cohesive`: **the characterization**, part 1's answer in
  those three conditions. Over a commitment function cohesive along the
  growth, at a closed stratum that computes it and compares its values, a
  claim is enduring exactly when it is determined, certifiable given its
  context and monotone; `verifiable_iff_certifiable_monotone` is its form
  in certifiability from the record. It is stated here because the three
  conditions are read off this part's `certifiable_iff_det_given_at`.
* `characterization_given`: the same three conditions over a commitment,
  the deployed verifier's form.
-/

namespace Factoring

universe u

variable {R X D D' : Type} {S : Stratum.{u}}

/-- `φ` is determined under the design `o`: two contexts the designed record
    `(w, o w ξ)` does not tell apart give `φ` the same truth at `w`. -/
def DeterminedUnder (o : R → X → D) (φ : R → X → Prop) : Prop :=
  ∀ w ξ ξ', o w ξ = o w ξ' → (φ w ξ ↔ φ w ξ')

/-- `φ` is certifiable under the design `o` at `S`: a checker in `S`, over an
    encoded witness type, reads the designed record alone and decides `φ` at
    every record and context. -/
def CertifiableUnder (S : Stratum.{u}) (eR : S.Enc R) (eD : S.Enc D) (o : R → X → D)
    (φ : R → X → Prop) : Prop :=
  ∃ (W : Type) (eW : S.Enc W) (Chk : R × D → W → Prop),
    S.Dec (S.prod (S.prod eR eD) eW) (fun p => Chk p.1 p.2) ∧
      ∀ w ξ, φ w ξ ↔ ∃ t, Chk (w, o w ξ) t

/-- Determination is determination under the design that records nothing. -/
theorem determinedUnder_const_iff {φ : R → X → Prop} :
    DeterminedUnder (fun _ _ => ()) φ ↔ Determined φ :=
  ⟨fun h w ξ ξ' => h w ξ ξ' rfl, fun h w ξ ξ' _ => h w ξ ξ'⟩

/-- For a context split as `A × Y`, determination under the design that
    records `A` is determination of the claim read over the record extended
    by `A`, with `Y` the context left. -/
theorem determinedUnder_fst_iff {A Y : Type} {φ : R → A × Y → Prop} :
    DeterminedUnder (fun _ ξ => ξ.1) φ ↔ Determined (fun (p : R × A) y => φ p.1 (p.2, y)) := by
  refine ⟨fun h p y y' => h p.1 (p.2, y) (p.2, y') rfl, ?_⟩
  rintro h w ⟨a, y⟩ ⟨a', y'⟩ (rfl : a = a')
  exact h (w, a) y y'

/-- For a context split as `A × Y`, certifiability under the design that
    records `A` is certifiability of the claim read over the record extended
    by `A`. -/
theorem certifiableUnder_fst_iff {A Y : Type} {eR : S.Enc R} {eA : S.Enc A}
    {φ : R → A × Y → Prop} :
    CertifiableUnder S eR eA (fun _ ξ => ξ.1) φ ↔
      Certifiable S (S.prod eR eA) (fun (p : R × A) y => φ p.1 (p.2, y)) :=
  ⟨fun ⟨W, eW, Chk, hChk, hφ⟩ => ⟨W, eW, Chk, hChk, fun p y => hφ p.1 (p.2, y)⟩,
   fun ⟨W, eW, Chk, hChk, hφ⟩ => ⟨W, eW, Chk, hChk, fun w ξ => hφ (w, ξ.1) ξ.2⟩⟩

/-- **A certifiable claim is determined, under a design.** A checker reads
    only the designed record, so a claim it decides is determined under the
    design. -/
theorem CertifiableUnder.determinedUnder {eR : S.Enc R} {eD : S.Enc D} {o : R → X → D}
    {φ : R → X → Prop} (h : CertifiableUnder S eR eD o φ) : DeterminedUnder o φ := by
  obtain ⟨_, _, _, _, h⟩ := h
  intro w ξ ξ' ho
  rw [h w ξ, h w ξ', ho]

/-- **Recording more keeps determination.** If what `o` records is a function
    `f` of the record and of what `o'` records, every claim determined under
    `o` is determined under `o'`. -/
theorem record_more_keeps {o : R → X → D} {o' : R → X → D'} (f : R × D' → D)
    (hf : ∀ w ξ, o w ξ = f (w, o' w ξ)) {φ : R → X → Prop} (h : DeterminedUnder o φ) :
    DeterminedUnder o' φ :=
  fun w ξ ξ' ho => h w ξ ξ' (by rw [hf, hf, ho])

/-- **Recording more keeps certifiability.** If what `o` records is a function
    `f`, admissible in the closed stratum `S`, of the record and of what `o'`
    records, every claim certifiable under `o` is certifiable under `o'`: the
    checker reads `(w, f (w, o' w ξ))` off the finer designed record. -/
theorem record_more_keeps_certifiable (hS : S.Closed) {eR : S.Enc R} {eD : S.Enc D}
    {eD' : S.Enc D'} {o : R → X → D} {o' : R → X → D'} (f : R × D' → D)
    (hfS : S.Fn (S.prod eR eD') eD f) (hf : ∀ w ξ, o w ξ = f (w, o' w ξ))
    {φ : R → X → Prop} (h : CertifiableUnder S eR eD o φ) :
    CertifiableUnder S eR eD' o' φ := by
  obtain ⟨W, eW, Chk, hChk, hφ⟩ := h
  refine ⟨W, eW, fun p t => Chk (p.1, f p) t, ?_, fun w ξ => (hφ w ξ).trans (by rw [hf])⟩
  exact hS.dec_comp (f := fun q : (R × D') × W => ((q.1.1, f q.1), q.2)) hChk
    (hS.fn_pair (hS.fn_pair (hS.fn_comp hS.fn_fst hS.fn_fst) (hS.fn_comp hfS hS.fn_fst))
      hS.fn_snd)

/-- **Recording more can gain determination.** If `o'` tells apart two contexts
    at a record where `o` does not, the claim that `o'` records what it records
    there is determined under `o'` and not under `o`. -/
theorem record_more_gains {o : R → X → D} {o' : R → X → D'} {w : R} {ξ ξ' : X}
    (hsame : o w ξ = o w ξ') (hdiff : o' w ξ ≠ o' w ξ') :
    ∃ φ : R → X → Prop, DeterminedUnder o' φ ∧ ¬ DeterminedUnder o φ :=
  ⟨fun v ζ => o' v ζ = o' w ξ, fun _ _ _ h => by show _ = _ ↔ _ = _; rw [h],
    fun h => hdiff ((h w ξ ξ' hsame).mp rfl).symm⟩

/-- **Over an admissible design, certifiability given the context is
    certifiability under the design, on the claims the design determines.** Let
    the design `o`, read as a map on record and context, be admissible in the
    closed stratum `S`, and let `S` decide equality of recorded values. For a
    claim determined under `o`, a checker reading the designed record exists
    iff one reading the record and the context does. Forward, the checker reads
    `(w, o w ξ)` off the record and context. Back, its witness carries a
    context consistent with the recorded value, and determination under `o`
    transfers the claim from that context to every other the designed record
    does not tell apart. -/
theorem certifiableUnder_iff_given (hS : S.Closed) {eR : S.Enc R} {eX : S.Enc X}
    {eD : S.Enc D} {o : R → X → D} (ho : S.Fn (S.prod eR eX) eD (fun p => o p.1 p.2))
    (hEq : S.Dec (S.prod eD eD) (fun p => p.1 = p.2)) {φ : R → X → Prop}
    (hd : DeterminedUnder o φ) :
    CertifiableUnder S eR eD o φ ↔ CertifiableGiven S eR eX φ := by
  constructor
  · rintro ⟨W, eW, Chk, hChk, hφ⟩
    refine ⟨W, eW, fun p t => Chk (p.1, o p.1 p.2) t, ?_, fun p _ => hφ p.1 p.2⟩
    exact hS.dec_comp (f := fun q : (R × X) × W => ((q.1.1, o q.1.1 q.1.2), q.2)) hChk
      (hS.fn_pair (hS.fn_pair (hS.fn_comp hS.fn_fst hS.fn_fst) (hS.fn_comp ho hS.fn_fst))
        hS.fn_snd)
  · rintro ⟨W, eW, Chk, hChk, hφ⟩
    refine ⟨X × W, S.prod eX eW, fun p c => o p.1 c.1 = p.2 ∧ Chk (p.1, c.1) c.2, ?_,
      fun w ξ => ⟨fun h => ?_, fun ⟨⟨ξ', t⟩, he, ht⟩ => ?_⟩⟩
    · have hrx : S.Fn (S.prod (S.prod eR eD) (S.prod eX eW)) (S.prod eR eX)
          (fun q : (R × D) × (X × W) => (q.1.1, q.2.1)) :=
        hS.fn_pair (hS.fn_comp hS.fn_fst hS.fn_fst) (hS.fn_comp hS.fn_fst hS.fn_snd)
      exact hS.dec_and
        (hS.dec_comp (f := fun q : (R × D) × (X × W) => (o q.1.1 q.2.1, q.1.2)) hEq
          (hS.fn_pair (hS.fn_comp ho hrx) (hS.fn_comp hS.fn_snd hS.fn_fst)))
        (hS.dec_comp (f := fun q : (R × D) × (X × W) => ((q.1.1, q.2.1), q.2.2)) hChk
          (hS.fn_pair hrx (hS.fn_comp hS.fn_snd hS.fn_snd)))
    · obtain ⟨t, ht⟩ := (hφ (w, ξ) ()).mp h
      exact ⟨(ξ, t), rfl, ht⟩
    · exact (hd w ξ' ξ he).mp ((hφ (w, ξ') ()).mpr ⟨t, ht⟩)

/-- **Certifiability is determination and certifiability given the context**,
    at every closed stratum. Forward, certifiability gives determination,
    and the record's checker reads the record off the record and context.
    Back, the checker for the record alone takes a context in its witness,
    runs the checker given that context, and determination carries the claim
    from the witnessed context to every other. No context is fixed in
    advance, so no witness context and no admissible constant are needed. -/
theorem certifiable_iff_det_given_at (hS : S.Closed) {eR : S.Enc R} (eX : S.Enc X)
    {φ : R → X → Prop} :
    Certifiable S eR φ ↔ Determined φ ∧ CertifiableGiven S eR eX φ := by
  constructor
  · intro h
    refine ⟨h.determined, ?_⟩
    obtain ⟨W, eW, Chk, hChk, hφ⟩ := h
    refine ⟨W, eW, fun p t => Chk p.1 t, ?_, fun p _ => hφ p.1 p.2⟩
    exact hS.dec_comp (f := fun q : (R × X) × W => (q.1.1, q.2)) hChk
      (hS.fn_pair (hS.fn_comp hS.fn_fst hS.fn_fst) hS.fn_snd)
  · rintro ⟨hd, W, eW, Chk, hChk, hφ⟩
    refine ⟨X × W, S.prod eX eW, fun w c => Chk (w, c.1) c.2, ?_, fun w ξ =>
      ⟨fun h => ?_, fun ⟨⟨ξ', t⟩, ht⟩ => (hd w ξ' ξ).mp ((hφ (w, ξ') ()).mpr ⟨t, ht⟩)⟩⟩
    · exact hS.dec_comp (f := fun q : R × (X × W) => ((q.1, q.2.1), q.2.2)) hChk
        (hS.fn_pair (hS.fn_pair hS.fn_fst (hS.fn_comp hS.fn_fst hS.fn_snd))
          (hS.fn_comp hS.fn_snd hS.fn_snd))
    · obtain ⟨t, ht⟩ := (hφ (w, ξ) ()).mp h
      exact ⟨(ξ, t), ht⟩

/-- **The characterization over a commitment, in three conditions.** A claim
    has an enduring scheme exactly when it is determined, certifiable given
    its context, and monotone: `characterization`, the deployed verifier's
    form, with certifiability read as determination and certifiability given
    the context (`certifiable_iff_det_given_at`). -/
theorem characterization_given (hS : S.Closed) {G : Growth R} {Comm : Type} {eR : S.Enc R}
    {eC : S.Enc Comm} (eX : S.Enc X) (Γ : Commitment G Comm) (eπ : S.Enc Γ.VCProof)
    (hC : S.Fn eR eC Γ.C)
    (hVC : S.Dec (S.prod eC (S.prod eC eπ)) (fun p => Γ.VC p.1 p.2.1 p.2.2))
    (φ : R → X → Prop) :
    Verifiable S eC Γ.C G.grow φ ↔
      Determined φ ∧ CertifiableGiven S eR eX φ ∧ Monotone G φ :=
  (characterization hS Γ eπ hC hVC φ).trans
    (by rw [certifiable_iff_det_given_at hS eX, and_assoc])

/-- **The characterization, from the record.** At a closed stratum that
    computes a commitment function `κ` and decides equality of its values,
    if `κ` is cohesive along `G`, a claim verifies along the growth exactly
    when it is certifiable from the record and monotone. This is
    `characterization_cohesive` without the context's encoding, which only
    the reading of certifiability as determination and certifiability given
    the context needs; it is the form the eight lines use, the recorded ones
    with context `Unit`. Forward are the legs. Back, the record's checker
    gives a checker on committed values, accepting a value with a record
    carrying it and a certificate the record's checker accepts; a record
    sharing that value is joined to the accepted one by the closure of
    growth, along which a monotone claim stays true (`mono_closure`), and
    `verifiable_iff_pullback` gives the verifier. -/
theorem verifiable_iff_certifiable_monotone (hS : S.Closed) {G : Growth R}
    {Comm : Type} {eR : S.Enc R} {eC : S.Enc Comm} (κ : R → Comm)
    (hC : S.Fn eR eC κ)
    (hEq : S.Dec (S.prod eC eC) (fun p => p.1 = p.2)) (hcoh : Cohesive G κ)
    (φ : R → X → Prop) :
    Verifiable S eC κ G.grow φ ↔ Certifiable S eR φ ∧ Monotone G φ := by
  constructor
  · exact fun h => ⟨h.certifiable hS hC G.refl, h.monotone⟩
  · rintro ⟨⟨W, eW, Chk, hD, hiff⟩, hm⟩
    refine (verifiable_iff_pullback G κ φ).mpr
      ⟨fun k _ => ∃ x t, Chk x t ∧ κ x = k,
        ⟨R × W, S.prod eR eW, fun k q => Chk q.1 q.2 ∧ κ q.1 = k, ?_,
          fun _ _ => ⟨fun ⟨x, t, a, b⟩ => ⟨(x, t), a, b⟩,
            fun ⟨(x, t), a, b⟩ => ⟨x, t, a, b⟩⟩⟩,
        fun w ξ => ⟨fun h => ?_, fun ⟨x, t, hc, hκ⟩ => ?_⟩, hm⟩
    · exact hS.dec_and (hS.dec_comp (f := Prod.snd) hD hS.fn_snd)
        (hS.dec_comp (f := fun p : Comm × (R × W) => (κ p.2.1, p.1)) hEq
          (hS.fn_pair (hS.fn_comp hC (hS.fn_comp hS.fn_fst hS.fn_snd))
            hS.fn_fst))
    · obtain ⟨t, ht⟩ := (hiff w ξ).mp h
      exact ⟨w, t, ht, rfl⟩
    · exact mono_closure hm x w ξ ((hiff x ξ).mpr ⟨t, hc⟩) (hcoh x w hκ)

/-- **The characterization.** At a closed stratum that computes a
    commitment function `κ` and decides equality of its values, if `κ` is
    cohesive along `G` (`Cohesive`: records it identifies are joined by the
    closure of growth), a claim verifies along the growth exactly when it is
    determined, certifiable given its context, and monotone. It is
    `verifiable_iff_certifiable_monotone` with certifiability from the
    record read as determination and certifiability given the context
    (`certifiable_iff_det_given_at`). No extension check enters.

    So the verdict asks of the commitment function only cohesion, which at
    the oracle it cannot do without (`oracle_cohesive_iff`): cohesion is the
    first grant. An extension check exact for the growth
    (`commitment_iff_ker_nbhd`) is what the anchor construction needs: the
    deployed verifier reads growth through that check
    (`characterization_given`), and a commitment carrying one is cohesive
    (`Commitment.cohesive`). -/
theorem characterization_cohesive (hS : S.Closed) {G : Growth R} {Comm : Type}
    {eR : S.Enc R} {eC : S.Enc Comm} (eX : S.Enc X) (κ : R → Comm)
    (hC : S.Fn eR eC κ)
    (hEq : S.Dec (S.prod eC eC) (fun p => p.1 = p.2)) (hcoh : Cohesive G κ)
    (φ : R → X → Prop) :
    Verifiable S eC κ G.grow φ ↔
      Determined φ ∧ CertifiableGiven S eR eX φ ∧ Monotone G φ :=
  (verifiable_iff_certifiable_monotone hS κ hC hEq hcoh φ).trans
    (by rw [certifiable_iff_det_given_at hS eX, and_assoc])

end Factoring
