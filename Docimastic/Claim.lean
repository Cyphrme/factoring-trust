import Docimastic.Classify

/-!
# Docimastic — Claim: closure is a claim of the calculus

`classify`'s verdict `closed`, read at an evidence record with a part as the
context, is a claim of the calculus `Core.Factoring` states once
(`closedClaim`). Its records are evidence records, which grow by inclusion
(`Docimastic.Evidence`); its context is the part asked about. The three
conditions read on it as on any other claim.

* **Monotone** (`closedClaim_monotone`). `classify` only ever asks whether a
  matching admitted entry is on record, never whether one is absent, and
  growth by inclusion erases nothing (`any_persists`). So a verdict `closed`,
  once reached, survives every growth of the evidence record. This is the one
  proof in this module that is about the instance and not the calculus: a
  recursion over the part, the same recursion `classify` makes.
* **Not determined, while the part is the context**
  (`closedClaim_not_determined`). Evidence names an id, and the record does
  not carry the parts: one evidence record closes one part and leaves another
  anonymous. So nothing verifies closure from the evidence record alone while
  the part is left to the context (`Factoring.Verifiable.determined`); what is
  unrecorded is the artifact itself. Fix the part, and the claim reads the
  record alone.
* **Enduring, for a fixed part** (`closedClaim_verifiable`). Determined and
  monotone, the claim that a fixed part is closed has an enduring scheme at
  the oracle stratum over any commitment to the evidence record, by the
  characterization's sufficiency. What `Docimastic.Accounting` proves about
  growing evidence (the open surface contracts, the basis grows, `Total`
  persists) is this monotonicity read over an artifact's closure.

## Refutation over the evidence record

A vouch and a binding claim answer different questions. Binding asks whether a
part's content matches its label, and when the record carries the content that
question is determined. A vouch asserts something no record determines: that a
responsible party stands behind this part, in this artifact. What gives that
assertion weight is not that it is believed but that it is accountable.
Refutation, stated growth-generically in `Core.Growth`, holds over the
evidence record as over the log (`vouch_refutation_endures`): a vouch, once
recorded, stays recorded; a refutation of it, once recorded, stays recorded
beside it; and every verdict read at an evidence record stays the verdict as
of that record. A false vouch is therefore on record as false for good,
against the signer who made it, and verifiably so.
-/

namespace Docimastic

open Factoring

variable {Payload Label Signer : Type} [DecidableEq Label]

/-- **The claim that a part is closed**, read at an evidence record `σ`, with
    the part `m` as the context. -/
def closedClaim (wellFormed : Payload → Bool) (labelOf : Payload → Label)
    (closureOk : Payload → Bool) (P : Policy Signer) :
    Claim (Evidence Signer Label) (Node Payload) :=
  fun σ m => classify wellFormed labelOf closureOk P σ m = .closed

omit [DecidableEq Label] in
/-- A test for some entry on record stays passed as the record grows by
    inclusion: the entry that passed it is still there. -/
theorem any_persists {E : Type} {σ σ' : Record E} (hg : Incl σ σ') {f : E → Bool}
    (h : σ.any f = true) : σ'.any f = true := by
  rw [List.any_eq_true] at h ⊢
  obtain ⟨e, he, hf⟩ := h
  exact ⟨e, hg e he, hf⟩

/-- **Closure is monotone** over the evidence record's growth: a part
    `classify` closes at `σ` it still closes at every `σ'` that includes `σ`.
    Establishment and corroboration each test for an admitted entry on
    record (`any_persists`), and recursive closure is this theorem at the
    part's inputs, by the recursion `classify` itself uses. -/
theorem closedClaim_monotone (wellFormed : Payload → Bool) (labelOf : Payload → Label)
    (closureOk : Payload → Bool) (P : Policy Signer) :
    Monotone (inclGrowth (Evidence Signer Label)) (closedClaim wellFormed labelOf closureOk P)
  | σ, _, .ground i isSeed, h, _ =>
      absurd h (ground_never_closed wellFormed labelOf closureOk P σ i isSeed)
  | σ, σ', .derived i payload inputs, h, hg => by
      have hpieces :
          established wellFormed labelOf P σ i payload = true ∧
          closureOk payload = true ∧
          corroborated P σ (Node.derived i payload inputs) = true ∧
          (inputs.attach.all fun p =>
            p.1.seed? || decide (classify wellFormed labelOf closureOk P σ p.1 = .closed)) = true := by
        simp only [closedClaim, classify] at h
        by_cases he : established wellFormed labelOf P σ i payload = true
        · simp only [he, Bool.not_true, if_neg (by simp : ¬ ((false : Bool) = true))] at h
          by_cases hc :
              (closureOk payload && corroborated P σ (Node.derived i payload inputs) &&
                inputs.attach.all fun p =>
                  p.1.seed? || decide (classify wellFormed labelOf closureOk P σ p.1 = .closed)) = true
          · simp only [Bool.and_eq_true_iff] at hc
            exact ⟨he, hc.1.1, hc.1.2, hc.2⟩
          · simp [hc] at h
        · simp [he] at h
      obtain ⟨hest, hco, hcorr, hrec⟩ := hpieces
      have hest' : established wellFormed labelOf P σ' i payload = true := by
        simp only [established, Bool.and_eq_true_iff] at hest ⊢
        exact ⟨hest.1, any_persists hg hest.2⟩
      have hcorr' : corroborated P σ' (Node.derived i payload inputs) = true :=
        any_persists hg hcorr
      have hrec' :
          (inputs.attach.all fun p =>
            p.1.seed? || decide (classify wellFormed labelOf closureOk P σ' p.1 = .closed)) = true := by
        rw [List.all_eq_true] at hrec ⊢
        intro x hx
        have hx' := hrec x hx
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hx' ⊢
        rcases hx' with hseed | hc2
        · exact Or.inl hseed
        · exact Or.inr (closedClaim_monotone wellFormed labelOf closureOk P σ σ' x.1 hc2 hg)
      show classify wellFormed labelOf closureOk P σ' (Node.derived i payload inputs) = .closed
      simp [classify, hest', hco, hcorr', hrec']
termination_by _ _ m => sizeOf m
decreasing_by
  simp_wf
  have := List.sizeOf_lt_of_mem x.2
  omega

/-- **Closure is not determined while the part is the context.** One
    evidence record, a vouch and a corroboration for id `1`, closes the part
    with id `1` and leaves the part with id `2` anonymous. -/
theorem closedClaim_not_determined :
    ¬ Determined (closedClaim (Signer := Unit) (fun _ : Unit => true) (fun _ : Unit => ())
      (fun _ => true) ⟨fun _ => true, fun _ => true⟩) := by
  intro h
  have h2 := (h [.vouch () 1 (), .corroboration () 1] (.derived 1 () []) (.derived 2 () [])).mp
    (by simp [closedClaim, classify, established, corroborated, Node.id])
  simp [closedClaim, classify, established] at h2

/-- **A fixed part's closure endures.** Over any commitment to the evidence
    record's growth, at the oracle stratum, the claim that the part `m` is
    closed has an enduring scheme: with `m` fixed it reads the record alone,
    and it is monotone (`closedClaim_monotone`). -/
theorem closedClaim_verifiable {Context Comm : Type}
    (Γ : Commitment (inclGrowth (Evidence Signer Label)) Comm)
    (wellFormed : Payload → Bool) (labelOf : Payload → Label) (closureOk : Payload → Bool)
    (P : Policy Signer) (m : Node Payload) :
    Verifiable oracle () Γ.C (inclGrowth (Evidence Signer Label)).grow
      (fun σ (_ : Context) => closedClaim wellFormed labelOf closureOk P σ m) :=
  (characterization (eR := ()) oracle_closed Γ () trivial trivial _).mpr
    ⟨(oracle_certifiable_iff _).mpr fun _ _ _ => Iff.rfl,
      fun σ σ' _ h hg => closedClaim_monotone wellFormed labelOf closureOk P σ σ' m h hg⟩

/-- **A vouch and its refutation both endure.** Over any commitment to the
    evidence record's inclusion growth, at the oracle stratum: that the vouch
    `v` is recorded and some recorded entry refutes it has an enduring scheme,
    whatever the domain counts as refuting a vouch; and the verdict `b` that
    `classify` gives a part at an evidence record `σ_t`, read as of `σ_t`, has
    one too, however the part's current verdict moves as evidence grows. -/
theorem vouch_refutation_endures {Context Comm : Type}
    (Γ : Commitment (inclGrowth (Evidence Signer Label)) Comm)
    (wellFormed : Payload → Bool) (labelOf : Payload → Label) (closureOk : Payload → Bool)
    (P : Policy Signer) :
    (∀ (v : Evidence Signer Label) (refutes : Evidence Signer Label → Prop),
      Verifiable oracle () Γ.C (inclGrowth (Evidence Signer Label)).grow
        (fun σ (_ : Context) => v ∈ σ ∧ ∃ e ∈ σ, refutes e)) ∧
    (∀ (σ_t : EvidenceRecord Signer Label) (m : Node Payload) (b : Bucket),
      Verifiable oracle () Γ.C (inclGrowth (Evidence Signer Label)).grow
        (asOfAlong (inclGrowth (Evidence Signer Label)) σ_t
          (fun σ (_ : Context) => classify wellFormed labelOf closureOk P σ m = b))) :=
  ⟨fun v refutes => refuted_verifiable (fun _ _ h => h) Γ v refutes,
    fun σ_t _ _ => asOfAlong_verifiable (fun _ _ _ => incl_trans) Γ (fun _ _ _ => Iff.rfl) σ_t⟩

end Docimastic
