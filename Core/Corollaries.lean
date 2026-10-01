import Core.Schemes

/-!
# Corollaries — the oracle forms, EALM, the cures and corners, and the order of failure

The characterization's consequences at the list model:

* **the oracle forms** — at the oracle stratum certifiability is determination,
  so an enduring scheme exists iff the claim is determined and monotone
  (`characterization_oracle`), a snapshot scheme iff it is determined
  (`snapshot_oracle`), and for a determined claim endurance is monotonicity
  (`endurance_iff_monotone`, EALM);
* the **determination gate** — a claim that is not record-determined admits no scheme
  at any stratum, since the underlying fact (`SnapshotSound.determined`)
  does not depend on the verifier's certifiability at all. It is the determination
  trilemma's impossibility corner (offline, sound, complete: pick two), the CAP
  reading, as `eon_trilemma_impossibility` below is the monotonicity one;
* **the EON trilemma's impossibility corner** — no scheme for a **non-monotone**
  claim is both offline and eternal. Offline is not a separate hypothesis:
  `Scheme.V`'s type already excludes record/oracle/clock/`ξ` access, so every
  `Scheme` in this model is offline by construction — what remains to state is
  the impossibility content itself, a direct consequence of
  `characterization_oracle`'s forward direction;
* **the cures** — an existential entry-claim is monotone (`existsEntry_monotone`),
  and pinning a claim to an anchor record makes it monotone
  (`asOf_monotone`), hence enduring (`asOf_enduring`);
* **`failureMode`** — the three conditions checked in order, the first that
  fails being the mode, at any stratum over any growth.
-/

namespace Factoring

section ListModel

variable {Entry Context : Type}

/-- **The characterization at the oracle.** A claim has an enduring scheme iff
    it is determined and monotone over prefix growth: `characterization` at
    the oracle stratum, where certifiability is determination
    (`oracle_certifiable_iff`). -/
theorem characterization_oracle {Comm : Type} (Γ : Commitment (prefixGrowth Entry) Comm)
    (φ : Claim Entry Context) :
    (∃ S : Scheme Γ φ, EnduringSound S) ↔
      Determined φ ∧ Monotone (prefixGrowth Entry) φ :=
  (enduringSound_iff_verifiable Γ φ).trans
    ((characterization (eR := ()) oracle_closed Γ () trivial trivial φ).trans
      (and_congr_left' (oracle_certifiable_iff φ)))

/-- **The snapshot leg at the oracle.** A claim has a snapshot scheme iff it is
    determined: `snapshot` at the oracle stratum, over the injectivity
    that prefix growth forces on every commitment (`prefix_commitment_binds`). -/
theorem snapshot_oracle {Comm : Type} (Γ : Commitment (prefixGrowth Entry) Comm) (φ : Claim Entry Context) :
    (∃ S : Scheme Γ φ, SnapshotSound S) ↔ Determined φ :=
  (snapshotSound_iff_verifiable Γ φ).trans
    ((snapshot (eR := ()) oracle_closed Γ.C (prefix_commitment_binds Γ)
      trivial trivial φ).trans (oracle_certifiable_iff φ))

/-- Endurance construction, packaged: the reverse direction of
    `characterization_oracle`. -/
theorem endurance_construction {Comm : Type} (Γ : Commitment (prefixGrowth Entry) Comm)
    (φ : Claim Entry Context) (hd : Determined φ)
    (hm : Monotone (prefixGrowth Entry) φ) : ∃ S : Scheme Γ φ, EnduringSound S :=
  (characterization_oracle Γ φ).mpr ⟨hd, hm⟩

/-- Endurance, packaged as a single iff: for a determined claim, an enduring
    scheme exists exactly when the claim is monotone. -/
theorem endurance_iff_monotone {Comm : Type} (Γ : Commitment (prefixGrowth Entry) Comm)
    (φ : Claim Entry Context) (hd : Determined φ) :
    (∃ S : Scheme Γ φ, EnduringSound S) ↔ Monotone (prefixGrowth Entry) φ :=
  (characterization_oracle Γ φ).trans ⟨And.right, fun hm => ⟨hd, hm⟩⟩

/-- A claim that is not record-determined admits no snapshot-sound scheme over any
    commitment — the contrapositive of `SnapshotSound.determined`, and
    hence a fortiori no enduring-sound scheme either (via
    `enduringSound_snapshotSound`).

    This is the determination trilemma's impossibility corner: offline, sound,
    complete, for a claim the record does not determine — pick two. Every `Scheme`
    is offline by the type of `V` and complete by its `completeness` field, so the
    statement is the missing soundness. It is the reading behind CAP: a verifier
    that sees only the commitment cannot tell apart two contexts that leave the
    record the same, and completeness at one forces acceptance at the other. A
    direct consequence of `SnapshotSound.determined`. -/
theorem determination_gate {Comm : Type} {Γ : Commitment (prefixGrowth Entry) Comm} {φ : Claim Entry Context}
    (hnd : ¬ Determined φ) : ¬ ∃ S : Scheme Γ φ, SnapshotSound S :=
  fun ⟨_, hsound⟩ => hnd hsound.determined

/-- The EON trilemma's impossibility corner: offline, unexpiring, non-monotone — pick
    two. An enduring scheme forces monotonicity (`characterization_oracle`), so a
    non-monotone claim has none. -/
theorem eon_trilemma_impossibility {Comm : Type} (Γ : Commitment (prefixGrowth Entry) Comm)
    (φ : Claim Entry Context) (hnm : ¬ Monotone (prefixGrowth Entry) φ) :
    ¬ ∃ S : Scheme Γ φ, EnduringSound S :=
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
    ∃ S : Scheme Γ (asOf w_t φ), EnduringSound S :=
  (endurance_iff_monotone Γ (asOf w_t φ) (asOf_determined hd w_t)).mpr (asOf_monotone w_t φ)

/-- The restriction is the prefix instance of the growth-generic one
    (`asOfAlong`, `Core.Growth`), over which Refutation holds for any
    transitive growth (`asOfAlong_verifiable`). -/
theorem asOf_eq_asOfAlong (w_t : Record Entry) (φ : Claim Entry Context) :
    asOf w_t φ = asOfAlong (prefixGrowth Entry) w_t φ := rfl

end ListModel

/-! ## `failureMode` — the ordered gates

`Certifiable.determined`, `snapshot`, and
`characterization` are three separately-stated facts that share a
nesting: determination gates everything, certifiability additionally gates
snapshot verification, monotonicity additionally gates enduring
verification. `failureMode` below is the single evaluator that makes
"verification fails in order, and the first failing gate is the mode" a
theorem rather than a reading of three theorems side by side. It is indexed
by the stratum and by the growth, as the characterization it orders is: over
any records, any reflexive growth and any stratum, it repackages the same
three facts and introduces no new axiom or hypothesis beyond theirs. The list
model at the oracle is one instance; at the computable stratum the
certifiability case is inhabited (`Checks`). -/

/-- The three gates a scheme's existence is checked against, in the order the
    paper's prose checks them: nothing downstream of a failed gate is
    reachable, so `failureMode` never needs to look past the first one that
    fails. -/
inductive Factor where
  | determination
  | certifiability
  | monotonicity
  deriving DecidableEq, Repr

section FailureMode

universe u

variable {R X : Type} (S : Stratum.{u}) (eR : S.Enc R) (G : Growth R)

open Classical in
/-- **`failureMode S eR G φ`**: the least condition that fails for `φ`, at the
    stratum `S` over records growing by `G`, `none` when all three hold.
    `Determined`, `Certifiable`, and `Monotone` carry no `Decidable` instance
    in general, so the branching goes through `Classical.propDecidable` —
    licensed by `Classical.choice`, already in every theorem's axiom budget
    here, and consumed by this `def` for the branching alone. -/
noncomputable def failureMode (φ : R → X → Prop) : Option Factor :=
  if Determined φ then
    if Certifiable S eR φ then
      if Monotone G φ then none else some .monotonicity
    else some .certifiability
  else some .determination

/-- **The four ways `failureMode` can land**, read off its own `ite`
    nesting by hand (no `split_ifs` — `Core` stays Mathlib-free, and that
    tactic lives in `Mathlib.Tactic.SplitIfs`). Every downstream theorem below
    case-splits on this rather than re-unfolding `failureMode` itself. -/
theorem failureMode_cases (φ : R → X → Prop) :
    (¬ Determined φ ∧ failureMode S eR G φ = some .determination) ∨
    (Determined φ ∧ ¬ Certifiable S eR φ ∧
      failureMode S eR G φ = some .certifiability) ∨
    (Certifiable S eR φ ∧ ¬ Monotone G φ ∧
      failureMode S eR G φ = some .monotonicity) ∨
    (Certifiable S eR φ ∧ Monotone G φ ∧ failureMode S eR G φ = none) := by
  unfold failureMode
  by_cases hd : Determined φ
  · by_cases hc : Certifiable S eR φ
    · by_cases hm : Monotone G φ
      · exact Or.inr (Or.inr (Or.inr ⟨hc, hm, by rw [if_pos hd, if_pos hc, if_pos hm]⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨hc, hm, by rw [if_pos hd, if_pos hc, if_neg hm]⟩))
    · exact Or.inr (Or.inl ⟨hd, hc, by rw [if_pos hd, if_neg hc]⟩)
  · exact Or.inl ⟨hd, by rw [if_neg hd]⟩

variable {S eR G}

/-- **Base case.** Once `failureMode` reaches `.determination`, no verifier of
    either soundness flavor exists, at the stratum or any other, over any
    commitment function: a verifier sound along any reflexive relation —
    equality for the snapshot, the growth for endurance — forces
    determination (`Verifiable.determined`). -/
theorem failureMode_determination_no_scheme {Comm : Type} {eC : S.Enc Comm} (C : R → Comm)
    {reach : R → R → Prop} (hrefl : ∀ w, reach w w) {φ : R → X → Prop}
    (h : failureMode S eR G φ = some .determination) :
    ¬ Verifiable S eC C reach φ := by
  rcases failureMode_cases S eR G φ with ⟨hnd, _⟩ | ⟨_, _, heq⟩ | ⟨_, _, heq⟩ | ⟨_, _, heq⟩
  · exact fun hv => hnd (hv.determined hrefl)
  · exact absurd (h.symm.trans heq) (by decide)
  · exact absurd (h.symm.trans heq) (by decide)
  · exact absurd (h.symm.trans heq) (by decide)

/-- **Snapshot level.** A snapshot verifier exists iff `failureMode` has not
    stopped at `.determination` or `.certifiability` — i.e. is `none` or
    `.monotonicity`, the one condition snapshot verification never depends
    on. Exactly `snapshot`, repackaged through `failureMode`. -/
theorem failureMode_le_certifiability_iff (hS : S.Closed) {Comm : Type} {eC : S.Enc Comm}
    (C : R → Comm) (hbind : ∀ w w', C w = C w' → w = w') (hC : S.Fn eR eC C)
    (hEq : S.Dec (S.prod eC eC) (fun p => p.1 = p.2)) (φ : R → X → Prop) :
    (failureMode S eR G φ = none ∨ failureMode S eR G φ = some .monotonicity) ↔
      Verifiable S eC C Eq φ := by
  rw [snapshot hS C hbind hC hEq φ]
  rcases failureMode_cases S eR G φ with ⟨hnd, heq⟩ | ⟨_, hnc, heq⟩ | ⟨hc, _, heq⟩ | ⟨hc, _, heq⟩
  · rw [heq]
    exact ⟨fun h => absurd h (by decide), fun hc => absurd hc.determined hnd⟩
  · rw [heq]
    exact ⟨fun h => absurd h (by decide), fun hc => absurd hc hnc⟩
  · rw [heq]
    exact ⟨fun _ => hc, fun _ => Or.inr rfl⟩
  · rw [heq]
    exact ⟨fun _ => hc, fun _ => Or.inl rfl⟩

/-- **Enduring level.** An enduring verifier exists iff every gate passes —
    `failureMode` is `none`. Exactly `characterization`, repackaged
    through `failureMode`. -/
theorem failureMode_eq_none_iff (hS : S.Closed) {Comm : Type} {eC : S.Enc Comm}
    (Γ : Commitment G Comm) (eπ : S.Enc Γ.VCProof) (hC : S.Fn eR eC Γ.C)
    (hVC : S.Dec (S.prod eC (S.prod eC eπ)) (fun p => Γ.VC p.1 p.2.1 p.2.2))
    (φ : R → X → Prop) :
    failureMode S eR G φ = none ↔ Verifiable S eC Γ.C G.grow φ := by
  rw [characterization hS Γ eπ hC hVC φ]
  rcases failureMode_cases S eR G φ with ⟨hnd, heq⟩ | ⟨_, hnc, heq⟩ | ⟨_, hnm, heq⟩ | ⟨hc, hm, heq⟩
  · rw [heq]
    exact ⟨fun h => absurd h (by decide), fun ⟨hc, _⟩ => absurd hc.determined hnd⟩
  · rw [heq]
    exact ⟨fun h => absurd h (by decide), fun ⟨hc, _⟩ => absurd hc hnc⟩
  · rw [heq]
    exact ⟨fun h => absurd h (by decide), fun ⟨_, hm⟩ => absurd hm hnm⟩
  · rw [heq]
    exact ⟨fun _ => ⟨hc, hm⟩, fun _ => rfl⟩

end FailureMode

end Factoring
