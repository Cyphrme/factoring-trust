import Core
import Log.Equivocation

/-!
# Log.ListModel — the list model: the characterization at the oracle

**Rank: structures (3), the log; the verdict side.** The log is the running
example's record: a finite list of entries growing by appending
(`Core.Foundation.AtTheLog`). This module reads the lower ranks at the
oracle stratum, where certifiability is determination
(`oracle_certifiable_iff`), and contributes no law of its own. From the
foundation it reads the characterization and the representation's oracle
lines (`characterization_cohesive`, `non_crossing_hidden_oracle_G`,
`non_crossing_hidden_oracle_eq`) and the faces (`determination_face`,
`growth_face`); from the given, that at the prefix growth cohesion is binding
(`prefix_cohesive_iff_binding`) and that a log erases nothing (Erasure,
`presence_endures_iff_erases_nothing`); from the maps, the repairs
(`asOfAlong_verifiable`) and Image (`ReadsLift`, `LiftChain`). Each result
below is one of those read at the log, or a witness that a hypothesis is met
there:

* an enduring scheme exists iff the claim is determined and monotone
  (`characterization_oracle`), a snapshot scheme iff it is determined
  (`non_crossing_hidden_oracle_eq`, over the binding prefix growth forces,
  `prefix_cohesive_iff_binding`), and for a determined claim endurance is
  monotonicity (`endurance_iff_monotone`, the case of EON at the log);
* the pick-two impossibilities at the log: a claim the record does not
  determine has no snapshot scheme (`determination_gate`, the CAP reading of
  the determination face), and a claim that is not monotone has no enduring
  one (`eon_trilemma_impossibility`, the EON reading of the growth face);
* the repairs at the log: an existential entry-claim is monotone, since
  prefix growth erases nothing (`existsEntry_monotone`), and every
  determined claim pinned to an anchor record endures (`asOf_enduring`);
* the identity commitment, the non-vacuity witness of `Commitment` at the log
  (`idCommitment`, a realization), a decision procedure for the prefix order
  (`extDec`), and one for the agreement of a record's tag-split views
  (`splitClaimDec`);
* the general results inhabited at the log, every hypothesis discharged
  (the `Instances` section), and a two-record chain, the non-vacuity witness
  of `Factoring.LiftChain.andScheme_enduringSound` (`TwoRecord`, closing in
  `TwoRecord.scheme_enduringSound`).
-/

namespace Log

open Factoring

section ListModel

variable {Entry Context : Type}

/-- Non-vacuity witness, a realization: `Comm := Record`, `C := id`, and
    `VC` the extension relation itself (no cryptography, no compression).
    Confirms the `Commitment` structure's fields are jointly satisfiable. -/
def idCommitment : Commitment (prefixGrowth Entry) (Record Entry) where
  C := id
  VCProof := Unit
  VC h₀ h _ := h₀ ⊑ h
  sound _ _ _ h := h
  complete _ _ h := ⟨(), h⟩

/-- **The characterization at the oracle.** A claim has an enduring scheme iff
    it is determined and monotone over prefix growth: `characterization` at
    the oracle stratum, where certifiability is determination
    (`oracle_certifiable_iff`). -/
theorem characterization_oracle {Comm : Type} (Γ : Commitment (prefixGrowth Entry) Comm)
    (φ : Claim Entry Context) :
    Verifiable oracle () Γ.C (prefixGrowth Entry).grow φ ↔
      Determined φ ∧ Monotone (prefixGrowth Entry) φ :=
  (characterization (eR := ()) oracle_closed Γ () trivial trivial φ).trans
    (and_congr_left' (oracle_certifiable_iff φ))

/-- The anchor construction, packaged: the converse direction of
    `characterization_oracle`. -/
theorem endurance_construction {Comm : Type} (Γ : Commitment (prefixGrowth Entry) Comm)
    (φ : Claim Entry Context) (hd : Determined φ)
    (hm : Monotone (prefixGrowth Entry) φ) : Verifiable oracle () Γ.C (prefixGrowth Entry).grow φ :=
  (characterization_oracle Γ φ).mpr ⟨hd, hm⟩

/-- Endurance, packaged as a single iff: for a determined claim, an enduring
    scheme exists exactly when the claim is monotone. -/
theorem endurance_iff_monotone {Comm : Type} (Γ : Commitment (prefixGrowth Entry) Comm)
    (φ : Claim Entry Context) (hd : Determined φ) :
    Verifiable oracle () Γ.C (prefixGrowth Entry).grow φ ↔ Monotone (prefixGrowth Entry) φ :=
  (characterization_oracle Γ φ).trans ⟨And.right, fun hm => ⟨hd, hm⟩⟩

/-- A claim that is not record-determined admits no snapshot-sound scheme over any
    commitment — the contrapositive of `Verifiable.determined` at equality, and
    hence a fortiori no enduring-sound scheme either (via
    `enduringSound_snapshotSound`).

    This is the determination face (`determination_face`) at the log, the
    determination trilemma's pick-two impossibility: offline, sound,
    complete, for a claim the record does not determine — pick two.
    Every `Scheme` is offline by the type of `V` and complete by its
    `complete` field, so the statement is the missing soundness. It is the
    reading behind CAP: a verifier that sees only the commitment cannot tell
    apart two contexts that leave the record the same, and completeness at one
    forces acceptance at the other. A direct consequence of
    `Verifiable.determined`. -/
theorem determination_gate {Comm : Type} {Γ : Commitment (prefixGrowth Entry) Comm} {φ : Claim Entry Context}
    (hnd : ¬ Determined φ) : ¬ Verifiable oracle () Γ.C Eq φ :=
  fun h => hnd (h.determined fun _ => rfl)

/-- The EON trilemma, the growth face (`growth_face`) at the log: eternal
    (sound along growth), offline (one verdict, no re-check), now (complete at
    the present record); for a claim growth can revoke, no verifier has all
    three. Every `Scheme` is offline by the type of `V` and now by its
    `complete` field, so the statement is the missing eternity: an enduring
    scheme forces monotonicity (`characterization_oracle`), so a non-monotone
    claim has none. -/
theorem eon_trilemma_impossibility {Comm : Type} (Γ : Commitment (prefixGrowth Entry) Comm)
    (φ : Claim Entry Context) (hnm : ¬ Monotone (prefixGrowth Entry) φ) :
    ¬ Verifiable oracle () Γ.C (prefixGrowth Entry).grow φ :=
  fun h => hnm ((characterization_oracle Γ φ).mp h).2

/-! ## An existential entry-claim, monotone over `Ext`

The paper's Refutation law reads "some entry refutes `c`" as a monotone
claim; this is the theorem behind it, for an arbitrary entry predicate `p`. -/

/-- **`existsEntry_monotone`**: for any entry predicate `p`, "some entry of the
    record satisfies `p`" is monotone at the log. Appending erases nothing,
    and the claim reads only which entries are present
    (`positive_presence_monotone`). -/
theorem existsEntry_monotone (p : Entry → Prop) :
    Monotone (prefixGrowth Entry) (fun w (_ : Context) => ∃ e ∈ w, p e) :=
  positive_presence_monotone (G := prefixGrowth Entry)
    (fun _ _ ⟨u, h⟩ _ he => h ▸ List.mem_append_left u he)
    fun _ _ _ hi ⟨e, he, hp⟩ => ⟨e, hi e he, hp⟩

/-! ## The restriction repair at the log

Pinning a claim to an anchor record makes it monotone over the prefix order,
which is transitive (`asOfAlong_monotone`, `Core.Maps.Exits`), so every
determined claim pinned to an anchor endures. -/

/-- **Every determined claim pinned to an anchor endures at the log**: its
    as-of restriction has an enduring scheme over every commitment to prefix
    growth (`asOfAlong_verifiable`, at the prefix order's transitivity). -/
theorem asOf_enduring {Comm : Type} (Γ : Commitment (prefixGrowth Entry) Comm)
    (φ : Claim Entry Context) (hd : Determined φ) (w_t : Record Entry) :
    Verifiable oracle () Γ.C (prefixGrowth Entry).grow (asOfAlong (prefixGrowth Entry) w_t φ) :=
  asOfAlong_verifiable (fun _ _ _ => ext_trans) Γ hd w_t

end ListModel

section Decide

variable {Entry : Type}

/-! ## Deciding the prefix order

`⊑` (`Ext`) is a bare `∃`, not decidable in general over an abstract `Entry`;
under `[DecidableEq Entry]` a prefix check is a standard structural walk, so
this section adds a computable decision procedure for `⊑`
(`extDec`/`extDec_iff`). -/

/-- Decision procedure for `⊑` given decidable equality on `Entry`: `w` is a prefix of
    `w'` iff they agree element-wise up to `w`'s length. -/
def extDec [DecidableEq Entry] : Record Entry → Record Entry → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a = b then extDec as bs else false

theorem extDec_iff [DecidableEq Entry] :
    ∀ w w' : Record Entry, extDec w w' = true ↔ w ⊑ w'
  | [], w' => by simp [extDec, Ext]
  | _ :: _, [] => by
      simp only [extDec, Bool.false_eq_true, false_iff]
      rintro ⟨u, hu⟩
      simp at hu
  | a :: as, b :: bs => by
      simp only [extDec]
      split
      · rename_i hab
        subst hab
        rw [extDec_iff as bs]
        constructor
        · rintro ⟨u, hu⟩
          exact ⟨u, by simp [hu]⟩
        · rintro ⟨u, hu⟩
          exact ⟨u, by simpa using hu⟩
      · rename_i hab
        simp only [Bool.false_eq_true, false_iff]
        rintro ⟨u, hu⟩
        simp at hu
        exact hab hu.1.symm

/-! ## A decidable checker for `splitClaim`

Consistency at the log, `Consistent (prefixGrowth _)`, is `w₁ ⊑ w₂ ∨ w₂ ⊑ w₁`: a bare existential, undecidable in
general over the abstract `Entry`. `Log.extDec`/`extDec_iff` already
supply a decision procedure for exactly this shape under `[DecidableEq Entry]`;
`splitClaimDec` below reuses that procedure rather than re-deriving prefix
comparison, mirroring `extDec`'s own `Bool`-valued-checker-plus-`iff`-theorem
pattern (the section above). -/

variable {Context : Type}

/-- Decision procedure for `splitClaim tag`, given decidable equality on `Entry`:
    check `extDec` both ways over the tag-split halves of `w` and take the `Bool`
    disjunction, consistency's `∨` computed rather than merely asserted. -/
def splitClaimDec [DecidableEq Entry] (tag : Entry → Bool) (w : Record Entry) : Bool :=
  extDec (w.filter tag) (w.filter (fun e => ! tag e)) ||
    extDec (w.filter (fun e => ! tag e)) (w.filter tag)

/-- **`splitClaimDec` agrees with `splitClaim`**, given `[DecidableEq Entry]` —
    mirrors `Log.extDec_iff`. `splitClaim` is `Determined`
    (`splitClaim_determined`), so the context argument is immaterial; the
    equivalence is stated for an arbitrary `ξ`.

    The hypothesis itself, and why it stays a hypothesis: `Entry`
    (`Core.Foundation.AtTheLog`'s own type parameter) is bare and uninterpreted
    — no constructors, no case-splitting principle, and no equality decision
    procedure derivable from its own declaration alone. So `[DecidableEq Entry]`
    is never manufactured *for the abstract parameter itself*; the joint-record
    witnesses (`Core.Maps.AtTheLog`) discharge it only by committing to a
    concrete representation (`Bool`), not by deriving it from `Entry` in
    general. Taking decidability as an explicit hypothesis, as here, is what
    keeps the lemma general over whichever `Entry` a caller supplies: the
    hypothesis is *assumed* on every caller who needs this checker to run at
    that generality, and discharged only when a caller commits to a concrete,
    decidable `Entry` — exactly what `Bool` already does above. -/
theorem splitClaimDec_iff [DecidableEq Entry] (tag : Entry → Bool) (w : Record Entry)
    (ξ : Context) : splitClaimDec tag w = true ↔ splitClaim tag w ξ := by
  unfold splitClaimDec splitClaim Consistent
  rw [Bool.or_eq_true, extDec_iff, extDec_iff]
  rfl


end Decide

/-! ## The general results, inhabited at the log

The given and the maps state their results over any record; here their
hypotheses are met at concrete alphabets over the identity commitment, every
one discharged rather than named. -/

section Instances

open Factoring

/-- A verifier read through a lift, at concrete alphabets (`EA := Bool`,
    `EB := Record Bool`), an injective carrier (`id`) and a verifier that
    accepts exactly the record `[true]`. -/
example : ReadsLift (EA := Bool) (EB := Record Bool) (CommA := Record Bool)
    id id (fun w => w = [true]) (fun h (_ : Unit) => h = [true]) :=
  readsLift_of id id (fun h (_ : Unit) => h = [true])
    (fun _ hψ => ⟨(), hψ⟩) (fun h _ hv => ⟨h, rfl, hv⟩)

/-- That verifier is not the always-accepting one: it rejects `[false]`. -/
example : ¬ (fun (h : Record Bool) (_ : Unit) => h = [true]) [false] () := by decide

/-- The lifting scheme over it is enduringly sound, over the identity
    commitment. -/
example :
    EnduringSound (prefixGrowth (Record Bool))
      (liftingScheme (Context := Unit) (EA := Bool) (EB := Record Bool)
        id id (V := fun h (_ : Unit) => h = [true]) (ψ := fun w => w = [true])
        (fun _ hψ => ⟨(), hψ⟩) (fun h _ hv => ⟨h, rfl, hv⟩)
        (idCommitment (Entry := Record Bool))) :=
  liftingScheme_enduringSound (Context := Unit) prefix_erases_nothing id id
    (fun h (_ : Unit) => h = [true])
    (fun _ hψ => ⟨(), hψ⟩) (fun h _ hv => ⟨h, rfl, hv⟩)
    (idCommitment (Entry := Record Bool))

/-- The identity commitment is image-sound, but only because it commits
    every value; `Log.OffImage.someCommitment` gives the condition
    content where the commitment is not onto. -/
example : VCImageSound (idCommitment (Entry := Bool)) :=
  fun _ h _ _ => ⟨h, rfl⟩

/-- A log erases nothing, so over the identity commitment every presence
    claim endures (Erasure). -/
example : ∀ e : Nat, Verifiable oracle () (idCommitment (Entry := Nat)).C
    (prefixGrowth Nat).grow (present Bool e) :=
  (presence_endures_iff_erases_nothing (prefixGrowth Nat) idCommitment.C
    idCommitment.cohesive).mp
    fun _ _ ⟨u, hu⟩ _ he => hu ▸ List.mem_append_left u he

/-- Equivocation, at `Entry := Bool` and `Context := Unit`: the lone view's
    agreement is undetermined; disagreement under the identity tag is
    determined and monotone, and it has an enduring scheme at the oracle
    over the identity commitment. -/
example :
    ¬ Determined (R := Record Bool) (X := Record Bool)
        (fun w ξ => Consistent (prefixGrowth _) w ξ) ∧
    Determined (splitDiverge (Entry := Bool) (Context := Unit) id) ∧
    Monotone (prefixGrowth Bool) (splitDiverge (Entry := Bool) (Context := Unit) id) ∧
    Verifiable oracle () (idCommitment (Entry := Bool)).C (prefixGrowth Bool).grow
      (splitDiverge (Context := Unit) id) :=
  ⟨oneView_agreement_undetermined (prefixGrowth Bool)
      (singleton_not_consistent (by decide : (true : Bool) ≠ false)),
    splitDiverge_determined id, splitDiverge_monotone id,
    (non_crossing_hidden_oracle_G _ idCommitment.cohesive _).mpr
      ⟨splitDiverge_determined id, splitDiverge_monotone id⟩⟩

end Instances

/-! ## Two records, one scheme

Results settled in one record and carried to the next are verified there by
the next record's own scheme (`Factoring.LiftChain.andScheme_enduringSound`).
Record A settles four readings of its entries; record B's entries are
A-commitments, and B adds three claims of its own. The scheme over B checks
all seven, and rejects a record where only B's third claim fails. -/

namespace TwoRecord

open Factoring

/-- A's four readings: whether the record's entries 0 through 3 are `true`
    (`List.getD` defaults a missing entry to `false`). -/
def p0 (w : Record Bool) : Prop := w.getD 0 false = true
def p1 (w : Record Bool) : Prop := w.getD 1 false = true
def p2 (w : Record Bool) : Prop := w.getD 2 false = true
def p3 (w : Record Bool) : Prop := w.getD 3 false = true

/-- A's claim: the four readings, conjoined. -/
def ψ (w : Record Bool) : Prop := p0 w ∧ p1 w ∧ p2 w ∧ p3 w

/-- A's scheme: its verifier checks all four readings. -/
def schemeA : Scheme oracle () (id : Record Bool → Record Bool) (fun w (_ : Unit) => ψ w) where
  Proof := Unit
  eP := ()
  V := fun h _ => ψ h
  dec := trivial
  complete := fun _ _ hψ => ⟨(), hψ⟩

/-- The chain's base link: one record, `schemeA` checking A's claim,
    image-sound since its commitment is the identity. -/
def chainA : LiftChain Bool (Record Bool) id ψ :=
  .base id ψ schemeA (fun h _ hv => ⟨h, rfl, fun _ => hv⟩)

/-- `schemeA` rejects `[false]`: it is not the always-accepting verifier. -/
example : ¬ schemeA.V [false] () := by
  unfold schemeA ψ p0 p1 p2 p3
  decide

/-- The four readings are independent: each fails while the other three
    hold. -/
example :
    (¬ p0 [false, true, true, true] ∧ p1 [false, true, true, true] ∧
      p2 [false, true, true, true] ∧ p3 [false, true, true, true]) ∧
    (p0 [true, false, true, true] ∧ ¬ p1 [true, false, true, true] ∧
      p2 [true, false, true, true] ∧ p3 [true, false, true, true]) ∧
    (p0 [true, true, false, true] ∧ p1 [true, true, false, true] ∧
      ¬ p2 [true, true, false, true] ∧ p3 [true, true, false, true]) ∧
    (p0 [true, true, true, false] ∧ p1 [true, true, true, false] ∧
      p2 [true, true, true, false] ∧ ¬ p3 [true, true, true, false]) := by
  unfold p0 p1 p2 p3; decide

/-- B's alphabet: entries are A-commitments, `Record Bool` itself. -/
abbrev B := Record Bool

/-- The A-commitment at which all four of A's readings hold, and two
    others. -/
def e1 : B := [true, true, true, true]
def e2 : B := [false]
def e3 : B := [true, true]

theorem ψ_e1 : ψ e1 := by
  unfold ψ p0 p1 p2 p3 e1; decide

/-- B's three claims of its own: membership of a fixed A-commitment. -/
def c1 : Claim B Bool := fun w _ => e1 ∈ w
def c2 : Claim B Bool := fun w _ => e2 ∈ w
def c3 : Claim B Bool := fun w _ => e3 ∈ w

theorem c1_mono : Monotone (prefixGrowth B) c1 := by
  intro w w' _ hmem hext; obtain ⟨u, hu⟩ := hext; rw [hu]; exact List.mem_append_left u hmem
theorem c2_mono : Monotone (prefixGrowth B) c2 := by
  intro w w' _ hmem hext; obtain ⟨u, hu⟩ := hext; rw [hu]; exact List.mem_append_left u hmem
theorem c3_mono : Monotone (prefixGrowth B) c3 := by
  intro w w' _ hmem hext; obtain ⟨u, hu⟩ := hext; rw [hu]; exact List.mem_append_left u hmem

/-- B's three claims are independent: each fails while the other two
    hold. -/
example :
    (¬ c1 [e2, e3] true ∧ c2 [e2, e3] true ∧ c3 [e2, e3] true) ∧
    (c1 [e1, e3] true ∧ ¬ c2 [e1, e3] true ∧ c3 [e1, e3] true) ∧
    (c1 [e1, e2] true ∧ c2 [e1, e2] true ∧ ¬ c3 [e1, e2] true) := by
  unfold c1 c2 c3 e1 e2 e3; decide

/-- B's own claim: the conjunction of the three. -/
def φ : Claim B Bool := Claim.and (Claim.and c1 c2) c3

theorem φ_mono : Monotone (prefixGrowth B) φ :=
  and_monotone (and_monotone c1_mono c2_mono) c3_mono

/-- The checker for `φ`'s three conjuncts. -/
def chk (w : Record B) (_ : Unit) : Prop := (e1 ∈ w ∧ e2 ∈ w) ∧ e3 ∈ w

theorem φ_checker : ∀ w ξ, φ w ξ ↔ ∃ t, chk w t :=
  fun _ _ => ⟨fun h => ⟨(), h⟩, fun ⟨_, h⟩ => h⟩

/-- The chain verified at its own last record: `LiftChain.andScheme` at the
    identity commitment over B's alphabet. -/
noncomputable def scheme :
    Scheme oracle () (idCommitment (Entry := B)).C
      (Claim.and (liftedClaim (Context := Bool) (id : Record Bool → B) id ψ) φ) :=
  chainA.andScheme (Context := Bool) id Unit chk φ_checker (idCommitment (Entry := B))

/-- **Four results settled in one record and three more in the next,
    verified by the next record's own scheme.** -/
theorem scheme_enduringSound : EnduringSound (prefixGrowth B) scheme :=
  chainA.andScheme_enduringSound (Context := Bool) prefix_erases_nothing id φ_mono
    Unit chk φ_checker (idCommitment (Entry := B))

/-- At the record `[e1, e2]`, A's lifted claim holds, carried by `e1`, and
    so do B's first two claims. -/
example :
    lift (id : Record Bool → B) id ψ ([e1, e2] : Record B) ∧
      c1 ([e1, e2] : Record B) true ∧ c2 ([e1, e2] : Record B) true :=
  ⟨⟨e1, ⟨e1, (by unfold e1 e2; decide), rfl⟩, ψ_e1⟩,
    by unfold c1 e1 e2; decide, by unfold c2 e1 e2; decide⟩

/-- The scheme rejects every certificate at `[e1, e2]`, where only B's third
    claim fails: `e3` is absent, and so is it from every prefix the
    certificate could carry. -/
example : ¬ ∃ c, scheme.V ([e1, e2] : Record B) c := by
  intro ⟨c, hacc⟩
  obtain ⟨wB, ⟨⟨_cA, _sp⟩, _w⟩, _vc⟩ := c
  have he3 : e3 ∈ wB := hacc.1.2.2
  have hvc : wB ⊑ ([e1, e2] : Record B) := hacc.2
  obtain ⟨u, hu⟩ := hvc
  have hin : e3 ∈ wB ++ u := List.mem_append_left u he3
  rw [← hu] at hin
  exact absurd hin (by decide)

end TwoRecord

end Log
