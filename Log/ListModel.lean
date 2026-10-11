import Core

/-!
# Log, the list model

The log is the running example's record: a finite list of entries growing by
appending (`Core.Verification.AtTheLog`). This module reads part 1's results
there, at the oracle stratum, where certifiability is determination
(`oracle_certifiable_iff`):

* an enduring scheme exists iff the claim is determined and monotone
  (`characterization_oracle`), a snapshot scheme iff it is determined
  (`snapshot_oracle`, over the binding prefix growth forces), and for a
  determined claim endurance is monotonicity (`endurance_iff_monotone`, EALM);
* the pick-two impossibilities at the log: a claim the record does not determine
  has no snapshot scheme (`determination_gate`, the CAP reading), and a claim
  that is not monotone has no enduring one (`eon_trilemma_impossibility`, the
  EON reading);
* the repairs at the log: an existential entry-claim is monotone, since prefix
  growth erases nothing (`existsEntry_monotone`), and every determined claim
  pinned to an anchor record endures (`asOf_enduring`);
* the identity commitment, the non-vacuity witness of `Commitment` at the log
  (`idCommitment`), a decision procedure for the prefix order (`extDec`), and
  one for the agreement of a record's tag-split views (`splitClaimDec`).
-/

namespace Log

open Factoring

section ListModel

variable {Entry Context : Type}

/-- Non-vacuity witness: `Comm := Record`, `C := id`, and `VC` the extension relation
    itself (no cryptography, no compression). Confirms the `Commitment` structure's
    fields are jointly satisfiable. -/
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

/-- **The snapshot leg at the oracle.** A claim has a snapshot scheme iff it is
    determined: `snapshot` at the oracle stratum, over the injectivity
    that prefix growth forces on every commitment (`prefix_commitment_binds`). -/
theorem snapshot_oracle {Comm : Type} (Γ : Commitment (prefixGrowth Entry) Comm) (φ : Claim Entry Context) :
    Verifiable oracle () Γ.C Eq φ ↔ Determined φ :=
  (snapshot (eR := ()) oracle_closed Γ.C
    ((cohesive_discrete_iff_binding _).mpr (prefix_commitment_binds Γ))
    trivial trivial φ).trans (oracle_certifiable_iff φ)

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

    This is the determination trilemma's pick-two impossibility: offline,
    sound, complete, for a claim the record does not determine — pick two.
    Every `Scheme` is offline by the type of `V` and complete by its
    `complete` field, so the statement is the missing soundness. It is the
    reading behind CAP: a verifier that sees only the commitment cannot tell
    apart two contexts that leave the record the same, and completeness at one
    forces acceptance at the other. A direct consequence of
    `Verifiable.determined`. -/
theorem determination_gate {Comm : Type} {Γ : Commitment (prefixGrowth Entry) Comm} {φ : Claim Entry Context}
    (hnd : ¬ Determined φ) : ¬ Verifiable oracle () Γ.C Eq φ :=
  fun h => hnd (h.determined fun _ => rfl)

/-- The EON trilemma's pick-two impossibility: offline, unexpiring,
    non-monotone — pick two. An enduring scheme forces monotonicity
    (`characterization_oracle`), so a non-monotone claim has none. -/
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
which is transitive (`asOfAlong_monotone`, `Core.Owed.Repairs`), so every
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

    The hypothesis itself, and why it stays a hypothesis: `Entry` (`Core.Verification.AtTheLog`'s
    own type parameter) is bare and uninterpreted — no constructors, no
    case-splitting principle, and no equality decision procedure derivable from
    its own declaration alone. So `[DecidableEq Entry]` is never manufactured
    *for the abstract parameter itself*; the joint-record witnesses
    (`Core.Carrying.AtTheLog`) discharge it only by committing to a concrete
    representation (`Bool`), not by deriving it from `Entry` in general.
    Taking decidability as an explicit hypothesis, as here, is what keeps the
    lemma general over whichever `Entry` a caller supplies: the hypothesis is
    *assumed* on every caller who needs this checker to run at that
    generality, and discharged only when a caller commits to a concrete,
    decidable `Entry` — exactly what `Bool` already does above. -/
theorem splitClaimDec_iff [DecidableEq Entry] (tag : Entry → Bool) (w : Record Entry)
    (ξ : Context) : splitClaimDec tag w = true ↔ splitClaim tag w ξ := by
  unfold splitClaimDec splitClaim Consistent
  rw [Bool.or_eq_true, extDec_iff, extDec_iff]
  rfl


end Decide

/-! ## The general results, inhabited at the log

Parts 2 and 5 state their results over any record; here their hypotheses
are met at concrete alphabets over the identity commitment, every one
discharged rather than named. -/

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
    divergence_enduring (idCommitment (Entry := Bool)).C idCommitment.cohesive
      id⟩

end Instances

end Log
