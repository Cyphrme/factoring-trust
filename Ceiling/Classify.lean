import Ceiling.Node
import Ceiling.Evidence

/-!
# Ceiling — Classify: establishment and the four-bucket cascade

The neutral core fixes the SHAPE of establishment and closure; the domain
supplies only payload-level predicates (`gate`, `tagOf`, `closureOk`).
Establishment is `gate ∧ admitted-vouch`; closure additionally demands
`closureOk ∧ corroborated ∧ recursive closure`. This is not domain
parochialism promoted to a core — it is the derived/asserted evidence
partition (`Ceiling.Evidence`) made structural: every `closed` verdict rests
on at least one **derived** item (a corroboration) and at least one
**asserted** item (a vouch), the two mandatory species of the determination
split showing up in the accounting. (Monotonicity is not a third evidence
species here — it enters elsewhere, as σ-relativity: retraction-as-omission
and re-evaluation.)

Recursive closure: every build input is either a seed or itself classifies
`closed` — acyclicity by the shape of `Node` (`Ceiling.Node`'s module
docstring), so the circular-justification differential is inexpressible
here, not merely excluded.
-/

namespace Ceiling

variable {Payload Tag Signer : Type} [DecidableEq Tag]

/-- The four classification buckets: `import` (a declared seed — clause 1),
    `establishGap` (not established — clause 2, reached both by an undeclared
    leaf — no payload for anything to gate or vouch — and by an unestablished
    `derived` node), `attestGap` (established but the closure-mode
    conjunction fails — clause 3), `closed` (all conditions hold). -/
inductive Bucket where
  | closed | attestGap | establishGap | import
  deriving DecidableEq, Repr

/-- Condition (ii)'s empirical half: at least one policy-admitted
    corroboration targets `m`. -/
def corroborated (P : Policy Signer) (σ : Snapshot Signer Tag)
    (m : Node Payload) : Bool :=
  σ.any fun e => match e with
    | .corroboration s t => P.admittedCorroborator s && decide (t = m.id)
    | .vouch .. => false

/-- `established (id, payload)`: the domain's mechanical `gate` passes over
    `payload`, and an admitted vouch for exactly `(id, tagOf payload)` exists
    in `σ`. The two conjuncts are the gate half (mechanical, over the node's
    own committed content) and the testimony half (asserted, keyed judgment)
    — establishment is never carried by either alone. -/
def established (gate : Payload → Bool) (tagOf : Payload → Tag)
    (P : Policy Signer) (σ : Snapshot Signer Tag)
    (id : Nat) (payload : Payload) : Bool :=
  gate payload &&
    σ.any fun e => match e with
      | .vouch s t tag => P.admittedVoucher s && decide (t = id) && decide (tag = tagOf payload)
      | .corroboration .. => false

/-- **`classify`**: total by construction — every case of `Node` is matched,
    and the `if`/`else` cascade always yields exactly one `Bucket`. `.ground`
    splits on `isSeed`: a DECLARED seed is clause 1 (`import`, the permanent,
    named trust-import). An UNDECLARED leaf carries no payload at all —
    nothing in the cascade can gate or vouch for it — so it lands
    `establishGap` (clause 2), permanently: its cure is the domain's (declare
    it given, or record it), not a later evidence event this file can
    express. `.derived` always has a payload, so clause 1 never fires there:
    not established ⟹ `establishGap` (clause 2); established but any of
    (`closureOk`, `corroborated`, recursive closure) fails ⟹ `attestGap`
    (clause 3); all hold ⟹ `closed`. -/
def classify (gate : Payload → Bool) (tagOf : Payload → Tag) (closureOk : Payload → Bool)
    (P : Policy Signer) (σ : Snapshot Signer Tag) :
    Node Payload → Bucket
  | .ground _ isSeed => if isSeed then .import else .establishGap
  | m@(.derived i payload inputs) =>
      let est := established gate tagOf P σ i payload
      let corr := corroborated P σ m
      let recClosed := inputs.attach.all fun p =>
        p.1.seed? || decide (classify gate tagOf closureOk P σ p.1 = .closed)
      if !est then .establishGap
      else if closureOk payload && corr && recClosed then .closed
      else .attestGap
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
theorem classify_exhaustive (gate : Payload → Bool) (tagOf : Payload → Tag)
    (closureOk : Payload → Bool) (P : Policy Signer) (σ : Snapshot Signer Tag)
    (m : Node Payload) :
    classify gate tagOf closureOk P σ m = .import ∨
    classify gate tagOf closureOk P σ m = .establishGap ∨
    classify gate tagOf closureOk P σ m = .attestGap ∨
    classify gate tagOf closureOk P σ m = .closed := by
  cases h : classify gate tagOf closureOk P σ m with
  | «import» => exact Or.inl rfl
  | establishGap => exact Or.inr (Or.inl rfl)
  | attestGap => exact Or.inr (Or.inr (Or.inl rfl))
  | closed => exact Or.inr (Or.inr (Or.inr rfl))

/-- A declared seed classifies `import`, unconditionally. -/
theorem seed_ground_import (gate : Payload → Bool) (tagOf : Payload → Tag)
    (closureOk : Payload → Bool) (P : Policy Signer) (σ : Snapshot Signer Tag)
    (i : Nat) :
    classify gate tagOf closureOk P σ (Node.ground i true) = .import := by
  simp [classify]

/-- An undeclared leaf — a `ground` node the domain never flagged a seed —
    classifies `establishGap`: it carries no payload, so nothing in the
    cascade can gate or vouch for it. This is the anonymous-leaf half of the
    split; the misclassification `.import` used to give such a node
    (`ground_forced_import`, X12) is exactly what made the provenance-floor
    and total marks one-directional. -/
theorem nonseed_ground_anonymous (gate : Payload → Bool) (tagOf : Payload → Tag)
    (closureOk : Payload → Bool) (P : Policy Signer) (σ : Snapshot Signer Tag)
    (i : Nat) :
    classify gate tagOf closureOk P σ (Node.ground i false) = .establishGap := by
  simp [classify]

/-- A `ground` node never classifies `closed`, seed or not — the fact the
    closure-completeness proof sites actually need from the old
    `ground_forced_import`, restated now that `.ground`'s own bucket depends
    on `isSeed`. -/
theorem ground_never_closed (gate : Payload → Bool) (tagOf : Payload → Tag)
    (closureOk : Payload → Bool) (P : Policy Signer) (σ : Snapshot Signer Tag)
    (i : Nat) (isSeed : Bool) :
    classify gate tagOf closureOk P σ (Node.ground i isSeed) ≠ .closed := by
  cases isSeed <;> simp [classify]

/-- Genesis seeds classify `import` — the permanent, named trust-import. -/
theorem seeds_are_imports (gate : Payload → Bool) (tagOf : Payload → Tag)
    (closureOk : Payload → Bool) (P : Policy Signer) (σ : Snapshot Signer Tag)
    (m : Node Payload) (hseed : m.seed? = true) :
    classify gate tagOf closureOk P σ m = .import := by
  cases m with
  | ground i isSeed =>
      simp only [Node.seed?] at hseed
      simp [classify, hseed]
  | derived i payload inputs => simp [Node.seed?] at hseed

/-- `closed` is never reached by testimony alone (or record alone): a
    `closed` node carries both species, pinned to its OWN fields — its own
    `(id, payload)` establishment (so the counted vouch's tag matches THIS
    node's payload, which is what `basis` membership needs) and an actual
    corroboration targeting it. `classify`'s cascade only ever calls
    `established` with the node's own fields, so no unrelated witness can
    stand in. Stated on the `derived` constructor: `ground` nodes never
    classify `closed` at all (`ground_never_closed`). -/
theorem declaration_alone_never_closes (gate : Payload → Bool) (tagOf : Payload → Tag)
    (closureOk : Payload → Bool) (P : Policy Signer) (σ : Snapshot Signer Tag)
    (i : Nat) (payload : Payload) (inputs : List (Node Payload))
    (hclosed : classify gate tagOf closureOk P σ (Node.derived i payload inputs) = .closed) :
    established gate tagOf P σ i payload = true ∧
      corroborated P σ (Node.derived i payload inputs) = true := by
  simp only [classify] at hclosed
  by_cases hest : established gate tagOf P σ i payload = true
  · simp only [hest, Bool.not_true, if_neg (by simp : ¬ ((false : Bool) = true))] at hclosed
    refine ⟨hest, ?_⟩
    by_cases hcascade :
        (closureOk payload && corroborated P σ (Node.derived i payload inputs) &&
          inputs.attach.all fun p => p.1.seed? ||
            decide (classify gate tagOf closureOk P σ p.1 = .closed)) = true
    · simp only [Bool.and_eq_true_iff] at hcascade
      exact hcascade.1.2
    · simp [hcascade] at hclosed
  · simp only [Bool.not_eq_true] at hest
    simp [hest] at hclosed

/-- An unestablished `derived` node is never `closed` — the direct,
    laundering-vocabulary-free statement of clause 2's force: no silent
    self-declaration without a policy-admitted vouch reaches `closed`. -/
theorem unestablished_never_closed (gate : Payload → Bool) (tagOf : Payload → Tag)
    (closureOk : Payload → Bool) (P : Policy Signer) (σ : Snapshot Signer Tag)
    (i : Nat) (payload : Payload) (inputs : List (Node Payload))
    (hnp : established gate tagOf P σ i payload = false) :
    classify gate tagOf closureOk P σ (Node.derived i payload inputs) ≠ .closed := by
  simp [classify, hnp]

/-- **`import_iff_seed`**: `classify` puts `m` in `.import` exactly when `m`
    is a declared seed. Genuinely an iff only after the split above: under
    the old cascade a non-seed `ground` node also classified `.import`
    (`ground_forced_import`, X12), so this failed one direction before —
    `.import` is now reached only through `.ground`'s `isSeed = true`
    branch, and `.derived` never reaches `.import` at any cascade outcome. -/
theorem import_iff_seed (gate : Payload → Bool) (tagOf : Payload → Tag)
    (closureOk : Payload → Bool) (P : Policy Signer) (σ : Snapshot Signer Tag)
    (m : Node Payload) :
    classify gate tagOf closureOk P σ m = .import ↔ m.seed? = true := by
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
        by_cases hest : established gate tagOf P σ i payload = true
        · simp only [classify, hest, Bool.not_true, if_neg (by simp : ¬ ((false : Bool) = true))] at h
          by_cases hcascade :
              (closureOk payload && corroborated P σ (Node.derived i payload inputs) &&
                inputs.attach.all fun p => p.1.seed? ||
                  decide (classify gate tagOf closureOk P σ p.1 = .closed)) = true
          · simp [hcascade] at h
          · simp [hcascade] at h
        · simp only [Bool.not_eq_true] at hest
          simp [classify, hest] at h
  · intro h
    exact seeds_are_imports gate tagOf closureOk P σ m h

-- ===========================================================================
-- Growth monotonicity — `corroborated`/`established`/`classify` under a
-- growing evidence snapshot (Q3; consumed by `Ceiling.Junction` and
-- `Ceiling.Accounting`, homed here because these are the subjects' own
-- lemmas, not either consumer's)
-- ===========================================================================

/-- Evidence-snapshot extension: `σ` grows into `σ'` when every entry of `σ`
    is also present in `σ'` — a SET-growth order (evidence accumulates; a
    later corroboration or vouch never displaces one already admitted), not
    the record-world's sequential PREFIX order `⊑`. Stated as a plain
    quantifier, not `List.Subset`/`⊆`, so this file adds no dependency on
    which `List` API surface happens to carry that notation. -/
def SnapshotExt (σ σ' : Snapshot Signer Tag) : Prop := ∀ e ∈ σ, e ∈ σ'

omit [DecidableEq Tag] in
theorem corroborated_mono_snapshot {σ σ' : Snapshot Signer Tag} (hext : SnapshotExt σ σ')
    (P : Policy Signer) (m : Node Payload) (h : corroborated P σ m = true) :
    corroborated P σ' m = true := by
  simp only [corroborated, List.any_eq_true] at h ⊢
  obtain ⟨e, he, hmatch⟩ := h
  exact ⟨e, hext e he, hmatch⟩

theorem established_mono_snapshot {σ σ' : Snapshot Signer Tag} (hext : SnapshotExt σ σ')
    (gate : Payload → Bool) (tagOf : Payload → Tag) (P : Policy Signer)
    (id : Nat) (payload : Payload) (h : established gate tagOf P σ id payload = true) :
    established gate tagOf P σ' id payload = true := by
  simp only [established, Bool.and_eq_true_iff, List.any_eq_true] at h ⊢
  obtain ⟨hgate, e, he, hmatch⟩ := h
  exact ⟨hgate, e, hext e he, hmatch⟩

/-- **Growth alignment, accounting-internal half — aligns for free.**
    `classify`'s admission predicates only ever test "does σ contain a
    matching admitted entry," never its absence, so growing σ can only turn
    `.closed` into `.closed` again, never undo it — proved by the SAME
    well-founded recursion `classify` itself uses. -/
theorem classify_closed_mono_snapshot (gate : Payload → Bool) (tagOf : Payload → Tag)
    (closureOk : Payload → Bool) (P : Policy Signer) :
    ∀ {σ σ' : Snapshot Signer Tag}, SnapshotExt σ σ' → ∀ m : Node Payload,
      classify gate tagOf closureOk P σ m = .closed →
      classify gate tagOf closureOk P σ' m = .closed
  | σ, σ', _, .ground i isSeed, h => absurd h (ground_never_closed gate tagOf closureOk P σ i isSeed)
  | σ, σ', hext, .derived i payload inputs, h => by
      have hpieces :
          established gate tagOf P σ i payload = true ∧
          closureOk payload = true ∧
          corroborated P σ (Node.derived i payload inputs) = true ∧
          (inputs.attach.all fun p =>
            p.1.seed? || decide (classify gate tagOf closureOk P σ p.1 = .closed)) = true := by
        simp only [classify] at h
        by_cases he : established gate tagOf P σ i payload = true
        · simp only [he, Bool.not_true, if_neg (by simp : ¬ ((false : Bool) = true))] at h
          by_cases hc :
              (closureOk payload && corroborated P σ (Node.derived i payload inputs) &&
                inputs.attach.all fun p =>
                  p.1.seed? || decide (classify gate tagOf closureOk P σ p.1 = .closed)) = true
          · simp only [Bool.and_eq_true_iff] at hc
            exact ⟨he, hc.1.1, hc.1.2, hc.2⟩
          · simp [hc] at h
        · simp [he] at h
      obtain ⟨hest, hco, hcorr, hrec⟩ := hpieces
      have hest' := established_mono_snapshot hext gate tagOf P i payload hest
      have hcorr' := corroborated_mono_snapshot hext P (Node.derived i payload inputs) hcorr
      have hrec' :
          (inputs.attach.all fun p =>
            p.1.seed? || decide (classify gate tagOf closureOk P σ' p.1 = .closed)) = true := by
        rw [List.all_eq_true] at hrec ⊢
        intro x hx
        have hx' := hrec x hx
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hx' ⊢
        rcases hx' with hseed | hc2
        · exact Or.inl hseed
        · exact Or.inr (classify_closed_mono_snapshot gate tagOf closureOk P hext x.1 hc2)
      show classify gate tagOf closureOk P σ' (Node.derived i payload inputs) = .closed
      simp [classify, hest', hco, hcorr', hrec']
termination_by σ σ' _hext m _h => sizeOf m
decreasing_by
  simp_wf
  have := List.sizeOf_lt_of_mem x.2
  omega

end Ceiling
