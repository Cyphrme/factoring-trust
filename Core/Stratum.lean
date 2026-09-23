import Core.Endurance

/-!
# Stratum — the trichotomy at any stratum

A stratum fixes what a verifier may compute. Here it is four pieces of data: an
encoding for each type, an encoding of pairs, a class of verifier predicates over
encoded types, and a class of admissible maps between them. `Stratum.Closed` asks
the two classes to be closed under the operations the proof performs: predicates
under reindexing along admissible maps and under `∧`; maps under composition,
the two projections, and pairing. In categorical terms these are the parts of
a cartesian category, with a primary doctrine over it, that the proof uses:
composition, projections, and pairing for the maps, and reindexing and binary
meets for the predicates; identities, a terminal object, and a top predicate
are not asked.

`trichotomy_at` is the one biconditional: over a closed stratum and a commitment
whose commitment function is admissible and whose `VC` is a verifier predicate,
`φ` admits an enduring-sound scheme whose verifier lies in the stratum iff `φ` is
record-determined, certifiable in the stratum at its determined projection, and
monotone. `snapshot_at` is the snapshot leg over the same data, with admissible
equality on commitments in place of `VC`.

## What each direction uses

* **Determination and monotonicity, forward: nothing.**
  `determined_monotone_of_enduringAt` takes a bare `Stratum`, with no `Closed`
  hypothesis and no commitment hypothesis. It reads only completeness and enduring
  soundness, so it holds at every stratum, whatever its verifiers compute.
* **Certifiability, forward: one reindexing.** The forced checker is
  `Chk w t := V (C w) t`, the verifier reindexed along `(w, t) ↦ (C w, t)`. That
  uses `dec_comp`, `fn_comp`, `fn_fst`, `fn_snd`, `fn_pair`, and the admissibility
  of `C`; it does not use `dec_and`.
* **The reverse: the whole closure.** The scheme is `Core.enduringScheme` verbatim.
  Its verifier `Chk c.1 c.2.1 ∧ VC (C c.1) h c.2.2` is two reindexings joined by
  `∧`, and the second one evaluates `C` inside the verifier. Soundness is
  `enduringScheme_enduringSound` unchanged, so no closure enters it.

## The strata as instances

`oracle` below admits every predicate and every map, and `trichotomy_ALL_iff`
(`Core.Corollaries`) is `trichotomy_at oracle`. The computable stratum
(`Effective.Trichotomy`: `Primcodable` encodings, `ComputablePred` verifiers,
`Computable` maps) is a second instance, and `comp_COMP_iff` and
`trichotomy_snap_COMP_iff` are `trichotomy_at` and `snapshot_at` there.

A polynomial instance needs two things beyond the fields here. First,
certificates polynomially bounded in the record: `Certifiable` would bound the
checker's witnesses, `EnduringAt` the certificates completeness supplies, and
`CommitmentAt` the reflexive `VC` proof. Without the bound the ∃-closure of
polynomial-time checkers is exactly the recursively enumerable sets, which is
the computable stratum again: by Kleene's normal form every such set is the
projection of a T-predicate, and that predicate is decidable in polynomial time. Second, the closure lemmas for
Mathlib's `Turing.TM2ComputableInPolyTime`: its composition lemma is stated there
as `proof_wanted`, and machines for projection, pairing, and `∧` over
`finEncodingPair` would be needed alongside it. `Enc` is universe-polymorphic
because Mathlib's `FinEncoding` lives in `Type 1`.
-/

namespace EonEalm

universe u

/-- A stratum: encodings, a class `Dec` of verifier predicates, and a class `Fn` of
    admissible maps. The closure the trichotomy needs is `Stratum.Closed`, kept
    apart so that `determined_monotone_of_enduringAt` can be stated without it. -/
structure Stratum : Type (u + 1) where
  /-- An encoding of `α`, or `Unit`-like data where the stratum needs none. -/
  Enc : Type → Type u
  /-- The encoding of pairs. -/
  prod : ∀ {α β : Type}, Enc α → Enc β → Enc (α × β)
  /-- The verifier predicates over an encoded type. -/
  Dec : ∀ {α : Type}, Enc α → (α → Prop) → Prop
  /-- The admissible maps between encoded types. -/
  Fn : ∀ {α β : Type}, Enc α → Enc β → (α → β) → Prop

/-- The closure the trichotomy's certifiability and reverse legs use: verifier
    predicates are closed under reindexing along admissible maps and under `∧`;
    admissible maps are closed under composition and contain the projections and
    pairing. -/
structure Stratum.Closed (S : Stratum.{u}) : Prop where
  dec_comp : ∀ {α β : Type} {ea : S.Enc α} {eb : S.Enc β} {p : β → Prop} {f : α → β},
    S.Dec eb p → S.Fn ea eb f → S.Dec ea (fun a => p (f a))
  dec_and : ∀ {α : Type} {ea : S.Enc α} {p q : α → Prop},
    S.Dec ea p → S.Dec ea q → S.Dec ea (fun a => p a ∧ q a)
  fn_comp : ∀ {α β γ : Type} {ea : S.Enc α} {eb : S.Enc β} {ec : S.Enc γ}
    {f : α → β} {g : β → γ}, S.Fn eb ec g → S.Fn ea eb f → S.Fn ea ec (fun a => g (f a))
  fn_fst : ∀ {α β : Type} {ea : S.Enc α} {eb : S.Enc β}, S.Fn (S.prod ea eb) ea Prod.fst
  fn_snd : ∀ {α β : Type} {ea : S.Enc α} {eb : S.Enc β}, S.Fn (S.prod ea eb) eb Prod.snd
  fn_pair : ∀ {α β γ : Type} {ea : S.Enc α} {eb : S.Enc β} {ec : S.Enc γ}
    {f : α → β} {g : α → γ},
    S.Fn ea eb f → S.Fn ea ec g → S.Fn ea (S.prod eb ec) (fun a => (f a, g a))

variable {Entry Context : Type}

/-- Certifiable in `S`: a checker whose ∃-closure is `ψ`, over an encoded witness
    type, lying in `S`'s verifier class. `HasChecker` is the oracle case and
    `ComputableMembership` the computable one. -/
def Certifiable (S : Stratum.{u}) (eR : S.Enc (Record Entry)) (ψ : Record Entry → Prop) :
    Prop :=
  ∃ (W : Type) (eW : S.Enc W) (Chk : Record Entry → W → Prop),
    S.Dec (S.prod eR eW) (fun p => Chk p.1 p.2) ∧ ∀ w, ψ w ↔ ∃ t, Chk w t

/-- A commitment admissible in `S`: its commitment function is an admissible map
    and its extension check `VC` a verifier predicate. -/
structure CommitmentAt (S : Stratum.{u}) {Comm : Type} (eR : S.Enc (Record Entry))
    (eC : S.Enc Comm) (Γ : Commitment Entry Comm) where
  /-- The encoding of `VC`'s proofs. -/
  eπ : S.Enc Γ.VCProof
  C_fn : S.Fn eR eC Γ.C
  VC_dec : S.Dec (S.prod eC (S.prod eC eπ)) (fun p => Γ.VC p.1 p.2.1 p.2.2)

/-- `φ` admits a snapshot-sound scheme whose verifier lies in `S`. -/
def SnapshotAt (S : Stratum.{u}) {Comm : Type} (eC : S.Enc Comm) (Γ : Commitment Entry Comm)
    (φ : Claim Entry Context) : Prop :=
  ∃ (Sc : Scheme Γ φ) (eP : S.Enc Sc.Proof), SnapshotSound Sc ∧
    S.Dec (S.prod eC eP) (fun p => Sc.V p.1 p.2)

/-- `φ` admits an enduring-sound scheme whose verifier lies in `S`. -/
def EnduringAt (S : Stratum.{u}) {Comm : Type} (eC : S.Enc Comm) (Γ : Commitment Entry Comm)
    (φ : Claim Entry Context) : Prop :=
  ∃ (Sc : Scheme Γ φ) (eP : S.Enc Sc.Proof), EnduringSound Sc ∧
    S.Dec (S.prod eC eP) (fun p => Sc.V p.1 p.2)

/-- **Determination and monotonicity are necessary at every stratum.** No closure
    and no commitment hypothesis. Determination is
    `snapshot_characterization_determined`; monotonicity is completeness at `w`
    followed by enduring soundness at `w'`. Neither reads the verifier's class. -/
theorem determined_monotone_of_enduringAt {S : Stratum.{u}} {Comm : Type} {eC : S.Enc Comm}
    {Γ : Commitment Entry Comm} {φ : Claim Entry Context} (h : EnduringAt S eC Γ φ) :
    Determined φ ∧ Monotone φ := by
  obtain ⟨Sc, _, hsound, _⟩ := h
  refine ⟨snapshot_characterization_determined Sc (enduringSound_snapshotSound hsound), ?_⟩
  intro w w' ξ hφ hww'
  obtain ⟨c, hc⟩ := Sc.completeness w ξ hφ
  exact hsound w c hc w' ξ hww'

variable [Nonempty Context]

/-- Certifiability is forced by a snapshot-sound scheme whose verifier lies in a
    closed `S`, once `C` is admissible: the checker is the verifier reindexed along
    `(w, t) ↦ (C w, t)`, the one step of the forward direction that uses the
    closure. -/
theorem certifiable_of_snapshotSound {S : Stratum.{u}} (hS : S.Closed) {Comm : Type}
    {eR : S.Enc (Record Entry)} {eC : S.Enc Comm} {Γ : Commitment Entry Comm}
    (hC : S.Fn eR eC Γ.C) {φ : Claim Entry Context} (hd : Determined φ) (Sc : Scheme Γ φ)
    (eP : S.Enc Sc.Proof) (hsound : SnapshotSound Sc)
    (hV : S.Dec (S.prod eC eP) (fun p => Sc.V p.1 p.2)) :
    Certifiable S eR (determinedProj φ hd) :=
  ⟨Sc.Proof, eP, fun w t => Sc.V (Γ.C w) t,
    hS.dec_comp hV (hS.fn_pair (hS.fn_comp hC hS.fn_fst) hS.fn_snd),
    fun w => ⟨fun h => Sc.completeness w _ ((determinedProj_iff hd w Classical.ofNonempty).mp h),
      fun ⟨t, ht⟩ => (determinedProj_iff hd w _).mpr (hsound w t ht Classical.ofNonempty)⟩⟩

/-- **The trichotomy at any closed stratum.** Forward: `determined_monotone_of_enduringAt`
    for determination and monotonicity, `certifiable_of_snapshotSound` for
    certifiability. Reverse: `Core.enduringScheme`, whose verifier the closure and
    `hΓ` place in `S`. -/
theorem trichotomy_at {S : Stratum.{u}} (hS : S.Closed) {Comm : Type}
    {eR : S.Enc (Record Entry)} {eC : S.Enc Comm} {Γ : Commitment Entry Comm}
    (hΓ : CommitmentAt S eR eC Γ) (φ : Claim Entry Context) :
    EnduringAt S eC Γ φ ↔
      ∃ hd : Determined φ, Certifiable S eR (determinedProj φ hd) ∧ Monotone φ := by
  constructor
  · intro h
    obtain ⟨hd, hm⟩ := determined_monotone_of_enduringAt h
    obtain ⟨Sc, eP, hsound, hV⟩ := h
    exact ⟨hd, certifiable_of_snapshotSound hS hΓ.C_fn hd Sc eP
      (enduringSound_snapshotSound hsound) hV, hm⟩
  · rintro ⟨hd, ⟨W, eW, Chk, hChk, hnp⟩, hm⟩
    refine ⟨enduringScheme Γ φ hd W Chk hnp, S.prod eR (S.prod eW hΓ.eπ),
      enduringScheme_enduringSound Γ φ hd hm W Chk hnp, ?_⟩
    -- `V h c := Chk c.1 c.2.1 ∧ VC (C c.1) h c.2.2`: `Chk` along
    -- `p ↦ (p.2.1, p.2.2.1)`, `VC` along `p ↦ (C p.2.1, p.1, p.2.2.2)`, joined by `∧`.
    exact hS.dec_and
      (hS.dec_comp (f := fun p : Comm × (Record Entry × W × Γ.VCProof) => (p.2.1, p.2.2.1))
        hChk (hS.fn_pair (hS.fn_comp hS.fn_fst hS.fn_snd)
          (hS.fn_comp hS.fn_fst (hS.fn_comp hS.fn_snd hS.fn_snd))))
      (hS.dec_comp
        (f := fun p : Comm × (Record Entry × W × Γ.VCProof) => (Γ.C p.2.1, p.1, p.2.2.2))
        hΓ.VC_dec (hS.fn_pair (hS.fn_comp hΓ.C_fn (hS.fn_comp hS.fn_fst hS.fn_snd))
          (hS.fn_pair hS.fn_fst (hS.fn_comp hS.fn_snd (hS.fn_comp hS.fn_snd hS.fn_snd)))))

/-- **The snapshot leg at any closed stratum.** The same forward step; the reverse
    is `Core.snapshotScheme`, whose verifier `C c.1 = h ∧ Chk c.1 c.2` compares
    commitments by raw equality, so equality on `Comm` must be a verifier predicate
    (`hEq`) where the enduring leg asks for `VC`. -/
theorem snapshot_at {S : Stratum.{u}} (hS : S.Closed) {Comm : Type}
    {eR : S.Enc (Record Entry)} {eC : S.Enc Comm} {Γ : Commitment Entry Comm}
    (hC : S.Fn eR eC Γ.C) (hEq : S.Dec (S.prod eC eC) (fun p => p.1 = p.2))
    (φ : Claim Entry Context) :
    SnapshotAt S eC Γ φ ↔ ∃ hd : Determined φ, Certifiable S eR (determinedProj φ hd) := by
  constructor
  · rintro ⟨Sc, eP, hsound, hV⟩
    have hd := snapshot_characterization_determined Sc hsound
    exact ⟨hd, certifiable_of_snapshotSound hS hC hd Sc eP hsound hV⟩
  · rintro ⟨hd, ⟨W, eW, Chk, hChk, hnp⟩⟩
    refine ⟨snapshotScheme Γ φ hd W Chk hnp, S.prod eR eW,
      snapshotScheme_snapshotSound Γ φ hd W Chk hnp, ?_⟩
    exact hS.dec_and
      (hS.dec_comp (f := fun p : Comm × (Record Entry × W) => (Γ.C p.2.1, p.1)) hEq
        (hS.fn_pair (hS.fn_comp hC (hS.fn_comp hS.fn_fst hS.fn_snd)) hS.fn_fst))
      (hS.dec_comp (f := fun p : Comm × (Record Entry × W) => p.2) hChk hS.fn_snd)

/-! ## The oracle stratum -/

/-- The oracle stratum: every predicate is a verifier and every map admissible. -/
def oracle : Stratum.{0} where
  Enc _ := Unit
  prod _ _ := ()
  Dec _ _ := True
  Fn _ _ _ := True

theorem oracle_closed : oracle.Closed :=
  ⟨fun _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial, trivial, trivial,
    fun _ _ => trivial⟩

/-- Every commitment is admissible at the oracle stratum. -/
def oracleCommitment {Comm : Type} (Γ : Commitment Entry Comm) : CommitmentAt oracle () () Γ :=
  ⟨(), trivial, trivial⟩

omit [Nonempty Context] in
theorem enduringAt_oracle_iff {Comm : Type} (Γ : Commitment Entry Comm) (φ : Claim Entry Context) :
    EnduringAt oracle () Γ φ ↔ ∃ S : Scheme Γ φ, EnduringSound S :=
  ⟨fun ⟨Sc, _, h, _⟩ => ⟨Sc, h⟩, fun ⟨Sc, h⟩ => ⟨Sc, (), h, trivial⟩⟩

omit [Nonempty Context] in
theorem certifiable_oracle_iff (ψ : Record Entry → Prop) :
    Certifiable oracle () ψ ↔ HasChecker ψ :=
  ⟨fun ⟨W, _, Chk, _, h⟩ => ⟨W, Chk, h⟩, fun ⟨W, Chk, h⟩ => ⟨W, (), Chk, trivial, h⟩⟩

end EonEalm
