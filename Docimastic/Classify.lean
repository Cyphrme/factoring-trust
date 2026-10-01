import Docimastic.Node
import Docimastic.Evidence

/-!
# Docimastic — Classify: establishment and the four-bucket cascade

The neutral core fixes the SHAPE of establishment and closure; the domain
supplies only payload-level predicates (`wellFormed`, `labelOf`, `closureOk`).
Establishment is `wellFormed ∧ admitted-vouch`; closure additionally demands
`closureOk ∧ corroborated ∧ recursive closure`. This is not domain
parochialism promoted to a core — it is the derived/asserted evidence
partition (`Docimastic.Evidence`) made structural: every `closed` verdict rests
on at least one **derived** item (a corroboration) and at least one
**asserted** item (a vouch), the two mandatory species of the determination
split showing up in the accounting. (Monotonicity is not a third evidence
species here — it enters elsewhere, as σ-relativity: retraction-as-omission
and re-evaluation.)

Recursive closure: every build input is either a seed or itself classifies
`closed` — acyclicity by the shape of `Node` (`Docimastic.Node`'s module
docstring), so the circular-justification differential is inexpressible
here, not merely excluded.
-/

namespace Docimastic

variable {Payload Label Signer : Type} [DecidableEq Label]

/-- The four classification buckets: `given` (a declared seed — clause 1),
    `anonymous` (not established — clause 2, reached both by an undeclared
    leaf — no payload for anything to gate or vouch — and by an unestablished
    `derived` node), `vouched` (established but the closure-mode
    conjunction fails — clause 3), `closed` (all conditions hold). -/
inductive Bucket where
  | closed | vouched | anonymous | given
  deriving DecidableEq, Repr

/-- Condition (ii)'s empirical half: at least one policy-admitted
    corroboration targets `m`. -/
def corroborated (P : Policy Signer) (σ : EvidenceRecord Signer Label)
    (m : Node Payload) : Bool :=
  σ.any fun e => match e with
    | .corroboration s t => P.admittedCorroborator s && decide (t = m.id)
    | .vouch .. => false

/-- `established (id, payload)`: the domain's mechanical `wellFormed` passes over
    `payload`, and an admitted vouch for exactly `(id, labelOf payload)` exists
    in `σ`. The two conjuncts are the wellFormed half (mechanical, over the node's
    own committed content) and the testimony half (asserted, keyed judgment)
    — establishment is never carried by either alone. -/
def established (wellFormed : Payload → Bool) (labelOf : Payload → Label)
    (P : Policy Signer) (σ : EvidenceRecord Signer Label)
    (id : Nat) (payload : Payload) : Bool :=
  wellFormed payload &&
    σ.any fun e => match e with
      | .vouch s t label => P.admittedVoucher s && decide (t = id) && decide (label = labelOf payload)
      | .corroboration .. => false

/-- **`classify`**: total by construction — every case of `Node` is matched,
    and the `if`/`else` cascade always yields exactly one `Bucket`. `.ground`
    splits on `isSeed`: a DECLARED seed is clause 1 (`given`, the permanent,
    named trust-given). An UNDECLARED leaf carries no payload at all —
    nothing in the cascade can gate or vouch for it — so it lands
    `anonymous` (clause 2), permanently: its cure is the domain's (declare
    it given, or record it), not a later evidence event this file can
    express. `.derived` always has a payload, so clause 1 never fires there:
    not established ⟹ `anonymous` (clause 2); established but any of
    (`closureOk`, `corroborated`, recursive closure) fails ⟹ `vouched`
    (clause 3); all hold ⟹ `closed`. -/
def classify (wellFormed : Payload → Bool) (labelOf : Payload → Label) (closureOk : Payload → Bool)
    (P : Policy Signer) (σ : EvidenceRecord Signer Label) :
    Node Payload → Bucket
  | .ground _ isSeed => if isSeed then .given else .anonymous
  | m@(.derived i payload inputs) =>
      let est := established wellFormed labelOf P σ i payload
      let corr := corroborated P σ m
      let recClosed := inputs.attach.all fun p =>
        p.1.seed? || decide (classify wellFormed labelOf closureOk P σ p.1 = .closed)
      if !est then .anonymous
      else if closureOk payload && corr && recClosed then .closed
      else .vouched
termination_by m => sizeOf m
decreasing_by
  all_goals
    simp_wf
    have := List.sizeOf_lt_of_mem p.2
    omega

-- ===========================================================================
-- Cascade lemmas
-- ===========================================================================

/-- `classify_exhaustive` — every closure member lands in exactly one of the
    four buckets (match totality; a cheap lemma, useful for the paper
    display). -/
theorem classify_exhaustive (wellFormed : Payload → Bool) (labelOf : Payload → Label)
    (closureOk : Payload → Bool) (P : Policy Signer) (σ : EvidenceRecord Signer Label)
    (m : Node Payload) :
    classify wellFormed labelOf closureOk P σ m = .given ∨
    classify wellFormed labelOf closureOk P σ m = .anonymous ∨
    classify wellFormed labelOf closureOk P σ m = .vouched ∨
    classify wellFormed labelOf closureOk P σ m = .closed := by
  cases h : classify wellFormed labelOf closureOk P σ m with
  | given => exact Or.inl rfl
  | anonymous => exact Or.inr (Or.inl rfl)
  | vouched => exact Or.inr (Or.inr (Or.inl rfl))
  | closed => exact Or.inr (Or.inr (Or.inr rfl))

/-- A declared seed classifies `given`, unconditionally. -/
theorem seed_ground_given (wellFormed : Payload → Bool) (labelOf : Payload → Label)
    (closureOk : Payload → Bool) (P : Policy Signer) (σ : EvidenceRecord Signer Label)
    (i : Nat) :
    classify wellFormed labelOf closureOk P σ (Node.ground i true) = .given := by
  simp [classify]

/-- An undeclared leaf — a `ground` node the domain never flagged a seed —
    classifies `anonymous`: it carries no payload, so nothing in the
    cascade can gate or vouch for it. This is the anonymous-leaf half of
    `classify`'s split on `isSeed`. Filing such a node `.given` instead
    would count an undeclared leaf as a named seed, and the provenance-floor
    and total marks (`Docimastic.Partition`) would then hold in one direction
    only. -/
theorem nonseed_ground_anonymous (wellFormed : Payload → Bool) (labelOf : Payload → Label)
    (closureOk : Payload → Bool) (P : Policy Signer) (σ : EvidenceRecord Signer Label)
    (i : Nat) :
    classify wellFormed labelOf closureOk P σ (Node.ground i false) = .anonymous := by
  simp [classify]

/-- A `ground` node never classifies `closed`, seed or not — the fact the
    closure-completeness proof sites need about `ground` nodes, whichever
    bucket `isSeed` puts them in. -/
theorem ground_never_closed (wellFormed : Payload → Bool) (labelOf : Payload → Label)
    (closureOk : Payload → Bool) (P : Policy Signer) (σ : EvidenceRecord Signer Label)
    (i : Nat) (isSeed : Bool) :
    classify wellFormed labelOf closureOk P σ (Node.ground i isSeed) ≠ .closed := by
  cases isSeed <;> simp [classify]

/-- Genesis seeds classify `given` — the permanent, named trust-given. -/
theorem seeds_are_given (wellFormed : Payload → Bool) (labelOf : Payload → Label)
    (closureOk : Payload → Bool) (P : Policy Signer) (σ : EvidenceRecord Signer Label)
    (m : Node Payload) (hseed : m.seed? = true) :
    classify wellFormed labelOf closureOk P σ m = .given := by
  cases m with
  | ground i isSeed =>
      simp only [Node.seed?] at hseed
      simp [classify, hseed]
  | derived i payload inputs => simp [Node.seed?] at hseed

/-- `closed` is never reached by testimony alone (or record alone): a
    `closed` node carries both species, pinned to its OWN fields — its own
    `(id, payload)` establishment (so the counted vouch's label matches THIS
    node's payload, which is what `basis` membership needs) and an actual
    corroboration targeting it. `classify`'s cascade only ever calls
    `established` with the node's own fields, so no unrelated witness can
    stand in. Stated on the `derived` constructor: `ground` nodes never
    classify `closed` at all (`ground_never_closed`). -/
theorem declaration_alone_never_closes (wellFormed : Payload → Bool) (labelOf : Payload → Label)
    (closureOk : Payload → Bool) (P : Policy Signer) (σ : EvidenceRecord Signer Label)
    (i : Nat) (payload : Payload) (inputs : List (Node Payload))
    (hclosed : classify wellFormed labelOf closureOk P σ (Node.derived i payload inputs) = .closed) :
    established wellFormed labelOf P σ i payload = true ∧
      corroborated P σ (Node.derived i payload inputs) = true := by
  simp only [classify] at hclosed
  by_cases hest : established wellFormed labelOf P σ i payload = true
  · simp only [hest, Bool.not_true, if_neg (by simp : ¬ ((false : Bool) = true))] at hclosed
    refine ⟨hest, ?_⟩
    by_cases hcascade :
        (closureOk payload && corroborated P σ (Node.derived i payload inputs) &&
          inputs.attach.all fun p => p.1.seed? ||
            decide (classify wellFormed labelOf closureOk P σ p.1 = .closed)) = true
    · simp only [Bool.and_eq_true_iff] at hcascade
      exact hcascade.1.2
    · simp [hcascade] at hclosed
  · simp only [Bool.not_eq_true] at hest
    simp [hest] at hclosed

/-- A `closed` node passes the domain's own closure test over its own
    payload: `classify`'s `closed` branch is guarded by `closureOk payload`,
    so no evidence reaches `closed` past a failing test. -/
theorem closed_passes_closureOk (wellFormed : Payload → Bool) (labelOf : Payload → Label)
    (closureOk : Payload → Bool) (P : Policy Signer) (σ : EvidenceRecord Signer Label)
    (i : Nat) (payload : Payload) (inputs : List (Node Payload))
    (hclosed : classify wellFormed labelOf closureOk P σ (Node.derived i payload inputs) = .closed) :
    closureOk payload = true := by
  simp only [classify] at hclosed
  by_cases hest : established wellFormed labelOf P σ i payload = true
  · simp only [hest, Bool.not_true, if_neg (by simp : ¬ ((false : Bool) = true))] at hclosed
    by_cases hcascade :
        (closureOk payload && corroborated P σ (Node.derived i payload inputs) &&
          inputs.attach.all fun p => p.1.seed? ||
            decide (classify wellFormed labelOf closureOk P σ p.1 = .closed)) = true
    · simp only [Bool.and_eq_true_iff] at hcascade
      exact hcascade.1.1
    · simp [hcascade] at hclosed
  · simp only [Bool.not_eq_true] at hest
    simp [hest] at hclosed

/-- **`given_iff_seed`**:`classify` puts `m` in `.given` exactly when `m`
    is a declared seed. It is an iff because of the split above: `.given`
    is reached only through `.ground`'s `isSeed = true` branch, a non-seed
    `ground` node classifies `.anonymous` (`nonseed_ground_anonymous`),
    and `.derived` never reaches `.given` at any cascade outcome. -/
theorem given_iff_seed (wellFormed : Payload → Bool) (labelOf : Payload → Label)
    (closureOk : Payload → Bool) (P : Policy Signer) (σ : EvidenceRecord Signer Label)
    (m : Node Payload) :
    classify wellFormed labelOf closureOk P σ m = .given ↔ m.seed? = true := by
  constructor
  · intro h
    cases m with
    | ground i isSeed =>
        cases isSeed with
        | true => rfl
        | false =>
            rw [nonseed_ground_anonymous] at h
            exact absurd h (by decide)
    | derived i payload inputs =>
        by_cases hest : established wellFormed labelOf P σ i payload = true
        · simp only [classify, hest, Bool.not_true, if_neg (by simp : ¬ ((false : Bool) = true))] at h
          by_cases hcascade :
              (closureOk payload && corroborated P σ (Node.derived i payload inputs) &&
                inputs.attach.all fun p => p.1.seed? ||
                  decide (classify wellFormed labelOf closureOk P σ p.1 = .closed)) = true
          · simp [hcascade] at h
          · simp [hcascade] at h
        · simp only [Bool.not_eq_true] at hest
          simp [classify, hest] at h
  · intro h
    exact seeds_are_given wellFormed labelOf closureOk P σ m h

-- ===========================================================================
-- Growth monotonicity — `corroborated`/`established`/`classify` under a
-- growing evidence snapshot (consumed by `Docimastic.Ceiling` and
-- `Docimastic.Accounting`, homed here because these are the subjects' own
-- lemmas, not either consumer's)
-- ===========================================================================

/-- Evidence-snapshot extension: `σ` grows into `σ'` when every entry of `σ`
    is also present in `σ'` — a SET-growth order (evidence accumulates; a
    later corroboration or vouch never displaces one already admitted), not
    the record-world's sequential PREFIX order `⊑`. Stated as a plain
    quantifier, not `List.Subset`/`⊆`, so this file adds no dependency on
    which `List` API surface happens to carry that notation. -/
def EvidenceExt (σ σ' : EvidenceRecord Signer Label) : Prop := ∀ e ∈ σ, e ∈ σ'

omit [DecidableEq Label] in
theorem corroborated_mono_evidence {σ σ' : EvidenceRecord Signer Label} (hext : EvidenceExt σ σ')
    (P : Policy Signer) (m : Node Payload) (h : corroborated P σ m = true) :
    corroborated P σ' m = true := by
  simp only [corroborated, List.any_eq_true] at h ⊢
  obtain ⟨e, he, hmatch⟩ := h
  exact ⟨e, hext e he, hmatch⟩

theorem established_mono_evidence {σ σ' : EvidenceRecord Signer Label} (hext : EvidenceExt σ σ')
    (wellFormed : Payload → Bool) (labelOf : Payload → Label) (P : Policy Signer)
    (id : Nat) (payload : Payload) (h : established wellFormed labelOf P σ id payload = true) :
    established wellFormed labelOf P σ' id payload = true := by
  simp only [established, Bool.and_eq_true_iff, List.any_eq_true] at h ⊢
  obtain ⟨hgate, e, he, hmatch⟩ := h
  exact ⟨hgate, e, hext e he, hmatch⟩

/-- **Growth alignment, accounting-internal half — aligns for free.**
    `classify`'s admission predicates only ever test "does σ contain a
    matching admitted entry," never its absence, so growing σ can only turn
    `.closed` into `.closed` again, never undo it — proved by the SAME
    well-founded recursion `classify` itself uses. -/
theorem classify_closed_mono_evidence (wellFormed : Payload → Bool) (labelOf : Payload → Label)
    (closureOk : Payload → Bool) (P : Policy Signer) :
    ∀ {σ σ' : EvidenceRecord Signer Label}, EvidenceExt σ σ' → ∀ m : Node Payload,
      classify wellFormed labelOf closureOk P σ m = .closed →
      classify wellFormed labelOf closureOk P σ' m = .closed
  | σ, σ', _, .ground i isSeed, h => absurd h (ground_never_closed wellFormed labelOf closureOk P σ i isSeed)
  | σ, σ', hext, .derived i payload inputs, h => by
      have hpieces :
          established wellFormed labelOf P σ i payload = true ∧
          closureOk payload = true ∧
          corroborated P σ (Node.derived i payload inputs) = true ∧
          (inputs.attach.all fun p =>
            p.1.seed? || decide (classify wellFormed labelOf closureOk P σ p.1 = .closed)) = true := by
        simp only [classify] at h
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
      have hest' := established_mono_evidence hext wellFormed labelOf P i payload hest
      have hcorr' := corroborated_mono_evidence hext P (Node.derived i payload inputs) hcorr
      have hrec' :
          (inputs.attach.all fun p =>
            p.1.seed? || decide (classify wellFormed labelOf closureOk P σ' p.1 = .closed)) = true := by
        rw [List.all_eq_true] at hrec ⊢
        intro x hx
        have hx' := hrec x hx
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hx' ⊢
        rcases hx' with hseed | hc2
        · exact Or.inl hseed
        · exact Or.inr (classify_closed_mono_evidence wellFormed labelOf closureOk P hext x.1 hc2)
      show classify wellFormed labelOf closureOk P σ' (Node.derived i payload inputs) = .closed
      simp [classify, hest', hco, hcorr', hrec']
termination_by σ σ' _hext m _h => sizeOf m
decreasing_by
  simp_wf
  have := List.sizeOf_lt_of_mem x.2
  omega

end Docimastic
