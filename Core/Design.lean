import Core.Factoring

/-!
# Design — what the record carries, and the least residue

The trichotomy takes the record as given. A domain chooses part of it: which
facts the record carries beside what it already holds. This module compares
those choices, over the model `Core.Factoring` states.

* A **design** `o : R → X → D` says what the record carries at record `w` in
  context `ξ`: a verifier reads the designed record `(w, o w ξ)`. The growth
  is the record's own. A design changes what the record carries, not how it
  grows, so the monotonicity a claim needs is the same under every design.
* `DeterminedUnder o φ`: the designed record fixes `φ`. `CertifiableUnder`: a
  checker in the stratum that reads the designed record alone decides `φ`.
  Recording nothing is determination itself (`determinedUnder_const_iff`).
  Recording one component of a context split in two is determination and
  certifiability of the claim read over the record extended by that component
  (`determinedUnder_fst_iff`, `certifiableUnder_fst_iff`), so the trichotomy
  applies to it.
* `Owes`: the trust a claim owes under a design. A witness where the designed
  record does not fix it; a voucher where no checker in the stratum decides
  it even given the context, which is what is left to check once a witness
  has supplied the context (`CertifiableGiven`); a watcher where growth can
  revoke it.

## The results

* `record_more_keeps`, `record_more_keeps_certifiable`: take two designs, and
  suppose what the first records is a function of the record and of what the
  second records. Then every claim the first determines, the second
  determines. If that function is admissible in a closed stratum, every claim
  the first certifies, the second certifies.
* `record_more_gains`: a design that tells apart two contexts at a record
  where another does not determines a claim the other does not.
* `record_all_least_owed`: fix what the domain can record, `rec w ξ`, the
  facts produced by record `w` in context `ξ` that the record could carry.
  Among the designs that record a function of the record and those facts, the
  design that records all of them at every record, each fact when it is
  produced, is least in trust owed, claim by claim: whatever it owes, every
  such design owes.
* `certifiableUnder_iff_given`: over a design admissible in the stratum, a
  claim the design determines is certifiable under it exactly when it is
  certifiable given the context, so over such designs `Owes` is the trust
  owed.

The optimum is relative to `rec`. What a domain can record is its input, not
something the model derives. Facts outside it, such as custody or intent,
enter only as testimony. A claim the optimal design does not determine, such
as one reading custody or intent, owes a witness under every design within the
domain; `Checks` exhibits one.
-/

namespace Factoring

open EonEalm (Stratum)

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

/-- **The gate, under a design.** A checker reads only the designed record, so a
    claim it decides is determined under the design. -/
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

/-- The three kinds of trust, one per condition: a witness stands in for
    determination, a voucher for certifiability, a watcher for
    monotonicity. -/
inductive Owed where
  | witness
  | voucher
  | watcher

/-- `φ` is certifiable given the context at `S`: a checker in `S` reading the
    record and the context together decides `φ`. This is what is left to check
    once a witness has supplied the context, and no design enters it. -/
def CertifiableGiven (S : Stratum.{u}) (eR : S.Enc R) (eX : S.Enc X) (φ : R → X → Prop) :
    Prop :=
  Certifiable S (S.prod eR eX) (fun (p : R × X) (_ : Unit) => φ p.1 p.2)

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

/-- The trust `φ` owes under the design `o`, at the stratum `S` and over the
    growth `G`: a witness if the designed record does not fix `φ`; a voucher if
    no checker in `S` decides `φ` even given the context; a watcher if `φ` is
    not monotone. Only the witness depends on the design.

    Where the design leaves `φ` undetermined, a witness supplies the context,
    and what is left to check is `CertifiableGiven`. Where the design determines
    `φ`, no witness enters, and a voucher is owed when no checker reads the
    designed record (`CertifiableUnder`). For a design admissible in a closed
    stratum that decides equality of recorded values, the two agree on such
    claims (`certifiableUnder_iff_given`), so over those designs `Owes` is the
    trust owed. At the computable stratum those are the computable designs. -/
def Owes (S : Stratum.{u}) (eR : S.Enc R) (eX : S.Enc X) (G : Growth R) (o : R → X → D)
    (φ : R → X → Prop) : Owed → Prop
  | .witness => ¬ DeterminedUnder o φ
  | .voucher => ¬ CertifiableGiven S eR eX φ
  | .watcher => ¬ Monotone G φ

/-- **Recording every recordable fact when it is produced is least in trust
    owed.** Fix what the domain can record, `rec w ξ`. For every claim, whatever
    trust the design `rec` owes, every design recording `d (w, rec w ξ)`, for
    any function `d`, owes too. The voucher and the watcher do not depend on the
    design, and the witness only shrinks as the design records more
    (`record_more_keeps`), so neither an admissible `d` nor a closed stratum is
    needed. Where `rec` and `d` are admissible (at the computable stratum,
    computable), `Owes` is the trust owed under each design compared
    (`certifiableUnder_iff_given`), and `rec` is the design least in trust
    owed. -/
theorem record_all_least_owed (G : Growth R) {A : Type} {eR : S.Enc R} {eX : S.Enc X}
    (rec : R → X → A) (d : R × A → D) (φ : R → X → Prop) (k : Owed) :
    Owes S eR eX G rec φ k → Owes S eR eX G (fun w ξ => d (w, rec w ξ)) φ k := by
  cases k
  · exact mt (record_more_keeps d fun _ _ => rfl)
  · exact id
  · exact id

end Factoring
