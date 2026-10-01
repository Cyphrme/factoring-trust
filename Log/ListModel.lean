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
* the impossibility corners at the log: a claim the record does not determine
  has no snapshot scheme (`determination_gate`, the CAP reading), and a claim
  that is not monotone has no enduring one (`eon_trilemma_impossibility`, the
  EON reading);
* the cures at the log: an existential entry-claim is monotone
  (`existsEntry_monotone`), and pinning a claim to an anchor record makes it
  monotone (`asOf_monotone`), hence enduring (`asOf_enduring`);
* the identity commitment, the non-vacuity witness of `Commitment` at the log
  (`idCommitment`), and a decision procedure for the prefix order (`extDec`).
-/

namespace Factoring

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
  (snapshot (eR := ()) oracle_closed Γ.C (prefix_commitment_binds Γ)
    trivial trivial φ).trans (oracle_certifiable_iff φ)

/-- Endurance construction, packaged: the reverse direction of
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

    This is the determination trilemma's impossibility corner: offline, sound,
    complete, for a claim the record does not determine — pick two. Every `Scheme`
    is offline by the type of `V` and complete by its `complete` field, so the
    statement is the missing soundness. It is the reading behind CAP: a verifier
    that sees only the commitment cannot tell apart two contexts that leave the
    record the same, and completeness at one forces acceptance at the other. A
    direct consequence of `Verifiable.determined`. -/
theorem determination_gate {Comm : Type} {Γ : Commitment (prefixGrowth Entry) Comm} {φ : Claim Entry Context}
    (hnd : ¬ Determined φ) : ¬ Verifiable oracle () Γ.C Eq φ :=
  fun h => hnd (h.determined fun _ => rfl)

/-- The EON trilemma's impossibility corner: offline, unexpiring, non-monotone — pick
    two. An enduring scheme forces monotonicity (`characterization_oracle`), so a
    non-monotone claim has none. -/
theorem eon_trilemma_impossibility {Comm : Type} (Γ : Commitment (prefixGrowth Entry) Comm)
    (φ : Claim Entry Context) (hnm : ¬ Monotone (prefixGrowth Entry) φ) :
    ¬ Verifiable oracle () Γ.C (prefixGrowth Entry).grow φ :=
  fun h => hnm ((characterization_oracle Γ φ).mp h).2

/-! ## An existential entry-claim, monotone over `Ext`

The paper's Refutation law reads "some entry
refutes `c`" as a monotone claim; this is the theorem behind it. `Ext`/`⊑`
only ever appends
(`Factoring.Ext`), so any entry a record already carries survives every
extension — the general fact below,
stated for an arbitrary entry predicate `p` since this file carries no refutation
vocabulary of its own to specialize against; the calculus instantiates `p` to
its own refutation predicate on entries. -/

/-- **`existsEntry_monotone`**: for any entry predicate `p`, "some entry of the
    record satisfies `p`" is `Monotone` — the same two-line append argument
    `Effective.NonCertifiable.stuckClaim_monotone` and
    `present_monotone` each use for their own fixed predicate,
    generalized to an arbitrary one. Serves the paper's Refutation law,
    "some entry refutes `c`" is monotone: that claim is the case
    `p := refutes · c`. -/
theorem existsEntry_monotone (p : Entry → Prop) :
    Monotone (prefixGrowth Entry) (fun w (_ : Context) => ∃ e ∈ w, p e) := by
  rintro w w' _ ⟨e, hmem, hp⟩ ⟨u, rfl⟩
  exact ⟨e, List.mem_append_left u hmem, hp⟩

/-! ## The restriction cure

`characterization` shows *reflexivity* alone builds an enduring scheme once
`φ` is already `Monotone`. The complementary fact: fixing a claim to a single
vantage point `w_t` (its "as-of-`t` restriction") is `Monotone` for **every** `φ`,
and the property doing that work is *transitivity* of `⊑` — reflexivity never
appears in the proof below. Stating both side by side is the paper's asymmetry
claim made mechanical, not merely asserted: `characterization` consumes
`Growth.refl` and nothing else of growth; `asOf_monotone` consumes `ext_trans` and
nothing else. -/

/-- The as-of-`t` restriction of `φ`: true at `w` once the anchor record `w_t` has
    already been reached (`w_t ⊑ w`) and `φ` held there. -/
def asOf (w_t : Record Entry) (φ : Claim Entry Context) : Claim Entry Context := fun w ξ => w_t ⊑ w ∧ φ w_t ξ

/-- **The restriction cure.** `asOf w_t φ` is `Monotone` for every `φ`, by
    transitivity of `⊑` alone: extending past `w` extends past `w_t` too. -/
theorem asOf_monotone (w_t : Record Entry) (φ : Claim Entry Context) : Monotone (prefixGrowth Entry) (asOf w_t φ) :=
  fun _w _w' _ξ ⟨hwt, hφ⟩ hww' => ⟨ext_trans hwt hww', hφ⟩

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

/-- `asOf w_t φ` inherits `Determined` from `φ`: the first conjunct never
    mentions `ξ`, and the second is `hd` applied at the single fixed point `w_t`. -/
theorem asOf_determined {φ : Claim Entry Context} (hd : Determined φ) (w_t : Record Entry) :
    Determined (asOf w_t φ) := by
  intro w ξ ξ'
  constructor
  · rintro ⟨hext, hφ⟩; exact ⟨hext, (hd w_t ξ ξ').mp hφ⟩
  · rintro ⟨hext, hφ⟩; exact ⟨hext, (hd w_t ξ ξ').mpr hφ⟩

/-- **Every determined claim has a monotone as-of-`t` restriction, hence an
    enduring scheme** — the restriction cure composed with
    `endurance_iff_monotone`: pin `φ` to a fixed vantage point, get
    monotonicity for free by transitivity, and the enduring scheme follows with
    no further hypothesis on `φ` itself (in particular `φ` need not be
    `Monotone`). -/
theorem asOf_enduring {Comm : Type} (Γ : Commitment (prefixGrowth Entry) Comm)
    (φ : Claim Entry Context) (hd : Determined φ) (w_t : Record Entry) :
    Verifiable oracle () Γ.C (prefixGrowth Entry).grow (asOf w_t φ) :=
  (endurance_iff_monotone Γ (asOf w_t φ) (asOf_determined hd w_t)).mpr (asOf_monotone w_t φ)

/-- The restriction is the prefix instance of the growth-generic one
    (`asOfAlong`, `Core.Growth`), over which Refutation holds for any
    transitive growth (`asOfAlong_verifiable`). -/
theorem asOf_eq_asOfAlong (w_t : Record Entry) (φ : Claim Entry Context) :
    asOf w_t φ = asOfAlong (prefixGrowth Entry) w_t φ := rfl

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

end Decide

end Factoring
