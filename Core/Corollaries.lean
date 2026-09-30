import Core.Endurance

/-!
# Corollaries — the determination gate, EON, and the order of failure

Displays scoped inside the snapshot/endurance characterizations of `Core.Snapshot`
and `Core.Endurance`:

* the **determination gate** — a claim that is not record-determined admits no scheme
  at any stratum, since the underlying fact (`snapshot_characterization_determined`)
  does not depend on the verifier's certifiability at all. It is the determination
  trilemma's impossibility corner (offline, sound, complete: pick two), the CAP
  reading, as `eon_trilemma_impossibility` below is the monotonicity one;
* **the EON trilemma's impossibility corner** — no scheme for a **non-monotone**
  claim is both offline and eternal. Offline is not a separate hypothesis:
  `Scheme.V`'s type already excludes record/oracle/clock/`ξ` access, so every
  `Scheme` in this model is offline by construction — what remains to state is
  the impossibility content itself, a direct consequence of
  `characterization_oracle`'s forward direction;
* **`failureMode`** — the three conditions checked in order, the first that
  fails being the mode.
-/

namespace EonEalm

variable {Entry Context : Type}

/-- A claim that is not record-determined admits no snapshot-sound scheme over any
    commitment — the contrapositive of `snapshot_characterization_determined`, and
    hence a fortiori no enduring-sound scheme either (via
    `enduringSound_snapshotSound`).

    This is the determination trilemma's impossibility corner: offline, sound,
    complete, for a claim the record does not determine — pick two. Every `Scheme`
    is offline by the type of `V` and complete by its `completeness` field, so the
    statement is the missing soundness. It is the reading behind CAP: a verifier
    that sees only the commitment cannot tell apart two contexts that leave the
    record the same, and completeness at one forces acceptance at the other. A
    direct consequence of `snapshot_characterization_determined`. -/
theorem determination_gate {Comm : Type} {Γ : Factoring.Commitment (prefixGrowth Entry) Comm} {φ : Claim Entry Context}
    (hnd : ¬ Factoring.Determined φ) : ¬ ∃ S : Scheme Γ φ, SnapshotSound S :=
  fun ⟨S, hsound⟩ => hnd (snapshot_characterization_determined S hsound)

/-- The EON trilemma's impossibility corner: offline, unexpiring, non-monotone — pick
    two. An enduring scheme forces monotonicity (`characterization_oracle`), so a
    non-monotone claim has none. -/
theorem eon_trilemma_impossibility {Comm : Type} (Γ : Factoring.Commitment (prefixGrowth Entry) Comm)
    (φ : Claim Entry Context) (hnm : ¬ Factoring.Monotone (prefixGrowth Entry) φ) :
    ¬ ∃ S : Scheme Γ φ, EnduringSound S :=
  fun h => hnm ((characterization_oracle Γ φ).mp h).2

/-! ## `failureMode` — the ordered gates

`Factoring.Certifiable.determined`, `Factoring.snapshot`, and
`Factoring.trichotomy` are three separately-stated facts that share a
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
inductive Axis where
  | determination
  | certifiability
  | monotonicity
  deriving DecidableEq, Repr

section FailureMode

universe u

variable {R X : Type} (S : Stratum.{u}) (eR : S.Enc R) (G : Factoring.Growth R)

open Classical in
/-- **`failureMode S eR G φ`**: the least condition that fails for `φ`, at the
    stratum `S` over records growing by `G`, `none` when all three hold.
    `Determined`, `Certifiable`, and `Monotone` carry no `Decidable` instance
    in general, so the branching goes through `Classical.propDecidable` —
    licensed by `Classical.choice`, already in every theorem's axiom budget
    here, and consumed by this `def` for the branching alone. -/
noncomputable def failureMode (φ : R → X → Prop) : Option Axis :=
  if Factoring.Determined φ then
    if Factoring.Certifiable S eR φ then
      if Factoring.Monotone G φ then none else some .monotonicity
    else some .certifiability
  else some .determination

/-- **The four ways `failureMode` can land**, read off its own `ite`
    nesting by hand (no `split_ifs` — `Core` stays Mathlib-free, and that
    tactic lives in `Mathlib.Tactic.SplitIfs`). Every downstream theorem below
    case-splits on this rather than re-unfolding `failureMode` itself. -/
theorem failureMode_cases (φ : R → X → Prop) :
    (¬ Factoring.Determined φ ∧ failureMode S eR G φ = some .determination) ∨
    (Factoring.Determined φ ∧ ¬ Factoring.Certifiable S eR φ ∧
      failureMode S eR G φ = some .certifiability) ∨
    (Factoring.Certifiable S eR φ ∧ ¬ Factoring.Monotone G φ ∧
      failureMode S eR G φ = some .monotonicity) ∨
    (Factoring.Certifiable S eR φ ∧ Factoring.Monotone G φ ∧ failureMode S eR G φ = none) := by
  unfold failureMode
  by_cases hd : Factoring.Determined φ
  · by_cases hc : Factoring.Certifiable S eR φ
    · by_cases hm : Factoring.Monotone G φ
      · exact Or.inr (Or.inr (Or.inr ⟨hc, hm, by rw [if_pos hd, if_pos hc, if_pos hm]⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨hc, hm, by rw [if_pos hd, if_pos hc, if_neg hm]⟩))
    · exact Or.inr (Or.inl ⟨hd, hc, by rw [if_pos hd, if_neg hc]⟩)
  · exact Or.inl ⟨hd, by rw [if_neg hd]⟩

variable {S eR G}

/-- **Base case.** Once `failureMode` reaches `.determination`, no verifier of
    either soundness flavor exists, at the stratum or any other, over any
    commitment function: a verifier sound along any reflexive relation —
    equality for the snapshot, the growth for endurance — forces
    determination (`Factoring.Verifiable.determined`). -/
theorem failureMode_determination_no_scheme {Comm : Type} {eC : S.Enc Comm} (C : R → Comm)
    {reach : R → R → Prop} (hrefl : ∀ w, reach w w) {φ : R → X → Prop}
    (h : failureMode S eR G φ = some .determination) :
    ¬ Factoring.Verifiable S eC C reach φ := by
  rcases failureMode_cases S eR G φ with ⟨hnd, _⟩ | ⟨_, _, heq⟩ | ⟨_, _, heq⟩ | ⟨_, _, heq⟩
  · exact fun hv => hnd (hv.determined hrefl)
  · exact absurd (h.symm.trans heq) (by decide)
  · exact absurd (h.symm.trans heq) (by decide)
  · exact absurd (h.symm.trans heq) (by decide)

/-- **Snapshot level.** A snapshot verifier exists iff `failureMode` has not
    stopped at `.determination` or `.certifiability` — i.e. is `none` or
    `.monotonicity`, the one condition snapshot verification never depends
    on. Exactly `Factoring.snapshot`, repackaged through `failureMode`. -/
theorem failureMode_le_certifiability_iff (hS : S.Closed) {Comm : Type} {eC : S.Enc Comm}
    (C : R → Comm) (hbind : ∀ w w', C w = C w' → w = w') (hC : S.Fn eR eC C)
    (hEq : S.Dec (S.prod eC eC) (fun p => p.1 = p.2)) (φ : R → X → Prop) :
    (failureMode S eR G φ = none ∨ failureMode S eR G φ = some .monotonicity) ↔
      Factoring.Verifiable S eC C Eq φ := by
  rw [Factoring.snapshot hS C hbind hC hEq φ]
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
    `failureMode` is `none`. Exactly `Factoring.trichotomy`, repackaged
    through `failureMode`. -/
theorem failureMode_eq_none_iff (hS : S.Closed) {Comm : Type} {eC : S.Enc Comm}
    (Γ : Factoring.Commitment G Comm) (eπ : S.Enc Γ.VCProof) (hC : S.Fn eR eC Γ.C)
    (hVC : S.Dec (S.prod eC (S.prod eC eπ)) (fun p => Γ.VC p.1 p.2.1 p.2.2))
    (φ : R → X → Prop) :
    failureMode S eR G φ = none ↔ Factoring.Verifiable S eC Γ.C G.grow φ := by
  rw [Factoring.trichotomy hS Γ eπ hC hVC φ]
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

end EonEalm
