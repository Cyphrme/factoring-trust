import Evidence.Classify

/-!
# Evidence — Claim: closure is a claim of the model

**Rank: structures (3), the evidence record.** It reads the three
conditions from the foundation (`Factoring.Determined`, `Factoring.Monotone`,
`Factoring.Verifiable`), the determination of a verifiable claim
(`Factoring.Verifiable.determined`) and Refutation from the maps
(`Factoring.refuted_verifiable`, `Factoring.asOfStar_verifiable`), and
contributes the one translation the evidence record needs: the verdict
`closed` is a claim, over records `σ` growing by inclusion, with the part as
its context. Of the model's results it proves only the instance's own
monotonicity, by `classify`'s recursion (`closedClaim_monotone`, a theorem
of this module); the rest are readings of lower ranks.

`classify`'s verdict `closed`, read at an evidence record with a part as the
context, is a claim of the model `Core.Foundation` states once
(`closedClaim`). Its records are evidence records, which grow by inclusion
(`Evidence.Items`); its context is the part asked about. The three
conditions read on it as on any other claim.

* **Monotone** (`closedClaim_monotone`). `classify` only ever asks whether a
  matching admitted entry is on record, never whether one is absent, and
  growth by inclusion erases nothing (`any_persists`). So a verdict `closed`,
  once reached, survives every growth of the evidence record. This is the
  proof that does the instance's own work: a recursion over the part, the
  same recursion `classify` makes.
* **Not determined, while the part is the context**
  (`closedClaim_not_determined`). Evidence names an id, and the record does
  not carry the parts: one evidence record closes one part and leaves another
  anonymous. So nothing verifies closure from the evidence record alone while
  the part is left to the context (`Factoring.Verifiable.determined`); what is
  unrecorded is the artifact itself. Fix the part, and the claim reads the
  record alone.
* **Enduring, for a fixed part** (`closed_fixed_verifiable`). With the part
  fixed, its closure has an enduring scheme at the oracle stratum over any
  commitment function cohesive along the evidence record's growth.
* **Enduring, for a set of roots** (`Evidence.standsOnSeeds_enduring`, in
  `Evidence.Accounting`). With the roots fixed, the claim reads the record
  alone, so it is determined; it is monotone; so it has an enduring scheme
  at the oracle stratum. What `Evidence.Accounting` proves about growing
  evidence (the open surface contracts, the basis grows, `StandsOnSeeds`
  persists) is this monotonicity read over an artifact's closure.

## Refutation over the evidence record

A vouch and a binding claim answer different questions. Binding asks whether a
part's content matches its label, and when the record carries the content that
question is determined. A vouch asserts something no record determines: that a
responsible party stands behind this part, in this artifact. What gives that
assertion weight is not that it is believed but that it is accountable.
Refutation, stated growth-generically in `Core.Maps.Exits`, holds over the
evidence record as over the log, since growth by inclusion erases nothing
(`Factoring.refuted_verifiable` at `inclGrowth`, and
`Factoring.asOfStar_verifiable` for the as-of verdicts): a vouch,
once recorded, stays recorded; a refutation of it, once recorded, stays
recorded beside it; and every verdict read at an evidence record stays the
verdict as of that record. A false vouch is therefore on record as false for good,
against the signer who made it, and verifiably so.

## The party relied on

A vouch also answers whom a part's witness is. The party relied on for a part
is the party the record names behind it or, where the record names none, the
party the world holds (`reliedOnClaim`). At one record that claim is
determined exactly when the record names a party (`reliedOnClaim_determined_at_iff`),
and where the record names none it is not monotone: the next vouch
overturns it (`reliedOnClaim_not_monotone`). `Evidence.Accounting` reads it
over an artifact's closure, where it characterizes the provenance threshold.
-/

namespace Evidence

open Factoring

variable {Payload Label Signer : Type} [DecidableEq Label]

/-- **The claim that a part is closed**, read at an evidence record `σ`, with
    the part `m` as the context. -/
def closedClaim (wellFormed : Payload → Bool) (labelOf : Payload → Label)
    (closureOk : Payload → Bool) (P : Policy Signer) :
    Claim (Item Signer Label) (Node Payload) :=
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
    Monotone (inclGrowth (Item Signer Label)) (closedClaim wellFormed labelOf closureOk P)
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

/-- **A fixed part's closure endures.** For a fixed part, fixed checks and a
    fixed policy, the claim that the part is closed has an enduring scheme at
    the oracle stratum, over any commitment function cohesive along the
    evidence record's growth: with the part fixed it reads the record alone,
    so it is determined, and it is monotone (`closedClaim_monotone`); the
    oracle line along growth (`Factoring.non_crossing_hidden_oracle_G`)
    reads the scheme off the two. -/
theorem closed_fixed_verifiable {Context Comm : Type}
    (κ : EvidenceRecord Signer Label → Comm)
    (hcoh : Cohesive (inclGrowth (Item Signer Label)) κ)
    (wellFormed : Payload → Bool) (labelOf : Payload → Label)
    (closureOk : Payload → Bool) (P : Policy Signer) (m : Node Payload) :
    Verifiable oracle () κ (inclGrowth (Item Signer Label)).grow
      (fun σ (_ : Context) =>
        closedClaim wellFormed labelOf closureOk P σ m) :=
  (non_crossing_hidden_oracle_G κ hcoh _).mpr
    ⟨fun _ _ _ => Iff.rfl,
      fun σ σ' _ h hg =>
        closedClaim_monotone wellFormed labelOf closureOk P σ σ' m h hg⟩

/-! ## The party relied on

A part's own binding claim owes a witness at every grade. The next question is
whom that witness is: the party relied on for the part. `Names` reads the
record's answer, an admitted vouch for the part's own id at its own label;
`reliedOnClaim` reads the party relied on as the party the record names or,
where it names none, the party the world holds, which is the context. -/

/-- The record names `s` as the party behind `m`: an admitted vouch by `s`
    for `m`'s own id at `m`'s own label. A `ground` part has no label, so
    nothing names a party for it. -/
def Names (labelOf : Payload → Label) (P : Policy Signer)
    (σ : EvidenceRecord Signer Label) : Node Payload → Signer → Prop
  | .ground _ _, _ => False
  | .derived i payload _, s => P.admittedVoucher s = true ∧ Item.vouch s i (labelOf payload) ∈ σ

/-- **The party relied on for `m`**, read at an evidence record with the
    world's party as the context: `p` is relied on when the record names `p`
    behind `m`, or, where the record names no one, when `p` is the party the
    world holds. -/
def reliedOnClaim (labelOf : Payload → Label) (P : Policy Signer) (m : Node Payload) (p : Signer) :
    Claim (Item Signer Label) Signer :=
  fun σ x => Names labelOf P σ m p ∨ ((∀ s, ¬ Names labelOf P σ m s) ∧ x = p)

omit [DecidableEq Label] in
/-- A party named at `σ` stays named at every record that includes `σ`. -/
theorem names_mono {labelOf : Payload → Label} {P : Policy Signer}
    {σ σ' : EvidenceRecord Signer Label} (h : Incl σ σ') {m : Node Payload} {s : Signer} :
    Names labelOf P σ m s → Names labelOf P σ' m s := by
  cases m with
  | ground => exact id
  | derived i payload xs => exact fun ⟨ha, hv⟩ => ⟨ha, h _ hv⟩

omit [DecidableEq Label] in
/-- `Names` depends only on the set of policy-admitted items in `σ`. -/
theorem names_iff_of_admitted_iff {labelOf : Payload → Label} {P : Policy Signer}
    {σ₁ σ₂ : EvidenceRecord Signer Label}
    (h : ∀ e, e.admitted P = true → (e ∈ σ₁ ↔ e ∈ σ₂)) (m : Node Payload) (s : Signer) :
    Names labelOf P σ₁ m s ↔ Names labelOf P σ₂ m s := by
  cases m with
  | ground => exact Iff.rfl
  | derived i payload xs =>
      exact ⟨fun ⟨ha, hv⟩ => ⟨ha, (h (.vouch s i (labelOf payload)) ha).mp hv⟩,
        fun ⟨ha, hv⟩ => ⟨ha, (h (.vouch s i (labelOf payload)) ha).mpr hv⟩⟩

omit [DecidableEq Label] in
/-- **At one record, the party relied on is fixed exactly when the record
    names one.** Given two distinct parties, the claim reads the same at
    every context for every `p` exactly when the record names someone behind
    `m`; where it names no one, the world's party decides it. -/
theorem reliedOnClaim_determined_at_iff (hnt : ∃ s s' : Signer, s ≠ s')
    (labelOf : Payload → Label) (P : Policy Signer) (σ : EvidenceRecord Signer Label)
    (m : Node Payload) :
    (∀ p x x', reliedOnClaim labelOf P m p σ x ↔ reliedOnClaim labelOf P m p σ x') ↔
      ∃ s, Names labelOf P σ m s := by
  constructor
  · intro h
    refine Classical.byContradiction fun hn' => ?_
    have hn : ∀ s, ¬ Names labelOf P σ m s := fun s hs => hn' ⟨s, hs⟩
    obtain ⟨s, s', hne⟩ := hnt
    have := (h s s s').mp (Or.inr ⟨hn, rfl⟩)
    rcases this with hc | ⟨_, he⟩
    · exact hn s hc
    · exact hne he.symm
  · rintro ⟨s, hs⟩ p x x'
    have hno : ¬ ∀ t, ¬ Names labelOf P σ m t := fun h => h s hs
    simp only [reliedOnClaim, hno, false_and, or_false]

omit [DecidableEq Label] in
/-- **Where the record names no one, the party relied on is not monotone.**
    At the empty record the world's party `p` is the one relied on for a
    derived part; once an admitted signer `s ≠ p` vouches for it, `s` is
    named and `p` is not. -/
theorem reliedOnClaim_not_monotone (labelOf : Payload → Label) (P : Policy Signer)
    (i : Nat) (payload : Payload) (xs : List (Node Payload)) (p s : Signer) (hne : s ≠ p)
    (hs : P.admittedVoucher s = true) :
    ¬ Monotone (inclGrowth (Item Signer Label))
      (reliedOnClaim labelOf P (.derived i payload xs) p) := by
  intro hmono
  have h0 : reliedOnClaim labelOf P (.derived i payload xs) p [] p :=
    Or.inr ⟨fun _ h => by simp [Names] at h, rfl⟩
  have h1 := hmono [] [Item.vouch s i (labelOf payload)] p h0 (fun _ h => by simp at h)
  rcases h1 with ⟨_, hv⟩ | ⟨hn, _⟩
  · simp at hv; exact hne hv.symm
  · exact hn s ⟨hs, by simp⟩

end Evidence
