import Evidence.Node
import Evidence.Items

/-!
# Evidence — Classify: establishment and the four-bucket cascade

The neutral core fixes the SHAPE of establishment and closure; the domain
supplies only payload-level predicates (`wellFormed`, `labelOf`, `closureOk`).
Establishment is `wellFormed ∧ admitted-vouch`; closure additionally demands
`closureOk ∧ corroborated ∧ recursive closure`. This is not domain
parochialism promoted to a core — it is the derived/asserted evidence
partition (`Evidence.Evidence`) made structural: every `closed` verdict rests
on at least one **derived** item (a corroboration) and at least one
**asserted** item (a vouch), the two mandatory species of the determination
split showing up in the accounting. (Monotonicity is not a third evidence
species: it is the calculus's own condition, which the verdict `closed`
meets as the evidence record grows, `Evidence.Claim`.)

Recursive closure: every build input is either a seed or itself classifies
`closed` — acyclicity by the shape of `Node` (`Evidence.Node`'s module
docstring), so the circular-justification differential is inexpressible
here, not merely excluded.
-/

namespace Evidence

variable {Payload Label Signer : Type} [DecidableEq Label]

/-- The four grades `classify` displays: `given` (a declared seed — clause 1),
    `anonymous` (not established — clause 2, reached both by an undeclared
    leaf — no payload for anything to gate or vouch — and by an unestablished
    `derived` node), `vouched` (established but the closure-mode
    conjunction fails — clause 3), `closed` (all conditions hold).

    Two of the four are primary: `given` is the domain's declared cut, and
    `closed` is the forced binary (`closed_iff_weakest_link`). The other two
    are a derived display of one test, establishment: `vouched` is
    established and not closed, `anonymous` is not established
    (`vouched_iff`). -/
inductive Bucket where
  | closed | vouched | anonymous | given
  deriving DecidableEq, Repr

/-- The order of grades along evidence: `anonymous ≤ vouched ≤ closed`. A
    declared seed's grade, `given`, is fixed by declaration and not by
    evidence (`seeds_are_given`), so it stands outside the order, related
    only to itself. -/
def Bucket.Le : Bucket → Bucket → Prop
  | .anonymous, b => b ≠ .given
  | .vouched, b => b = .vouched ∨ b = .closed
  | .closed, b => b = .closed
  | .given, b => b = .given

instance : LE Bucket := ⟨Bucket.Le⟩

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

/-- A part's establishment, read off its own payload; a `ground` part has
    no payload, so none. -/
def estOf (wellFormed : Payload → Bool) (labelOf : Payload → Label) (P : Policy Signer)
    (σ : EvidenceRecord Signer Label) : Node Payload → Bool
  | .ground _ _ => false
  | .derived i payload _ => established wellFormed labelOf P σ i payload

/-- **`classify`**: total by construction — every case of `Node` is matched,
    and the `if`/`else` cascade always yields exactly one `Bucket`. `.ground`
    splits on `isSeed`: a DECLARED seed is clause 1 (`given`: declared, named
    and permanent). An UNDECLARED leaf carries no payload at all —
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
    would count an undeclared leaf as a named seed, and the provenance-threshold
    and total marks (`Evidence.Partition`) would then hold in one direction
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

/-- Genesis seeds classify `given`, permanently: a declared seed is given,
    never established. -/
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

/-- **The intermediate grade is establishment without closure.** A part is
    `vouched` exactly when it is established and not closed, so `vouched`
    and `anonymous` split the parts that are not closed by establishment
    alone, the first conjunct of closure itself. -/
theorem vouched_iff (wellFormed : Payload → Bool) (labelOf : Payload → Label)
    (closureOk : Payload → Bool) (P : Policy Signer) (σ : EvidenceRecord Signer Label)
    (m : Node Payload) :
    classify wellFormed labelOf closureOk P σ m = .vouched ↔
      estOf wellFormed labelOf P σ m = true ∧ classify wellFormed labelOf closureOk P σ m ≠ .closed := by
  cases m with
  | ground i s => cases s <;> simp [classify, estOf]
  | derived i payload inputs =>
      by_cases he : established wellFormed labelOf P σ i payload = true
      · simp only [estOf, he, true_and]
        constructor
        · intro h hc; rw [h] at hc; cases hc
        · intro hnc
          simp only [classify, he, Bool.not_true] at hnc ⊢
          split <;> simp_all
      · simp [estOf, classify, he]

/-! ## The grades are the distinctions the landmarks require -/

/-- **A predicate is readable from a grading exactly when the grading
    separates what the predicate splits.** So a threshold on a notion is
    read off the grades exactly when they already separate that notion, and
    otherwise needs a finer grading. -/
theorem readable_iff {α γ : Type} (g : α → γ) (P : α → Bool) :
    (∃ h : γ → Bool, ∀ a, P a = h (g a)) ↔ ∀ a b, g a = g b → P a = P b := by
  constructor
  · rintro ⟨h, hh⟩ a b hab; rw [hh a, hh b, hab]
  · intro hsep
    classical
    refine ⟨fun c => if hc : ∃ a, g a = c then P hc.choose else false, fun a => ?_⟩
    have hc : ∃ a', g a' = g a := ⟨a, rfl⟩
    simp only [hc, dite_true]
    exact (hsep _ _ hc.choose_spec).symm

/-- Grounding's two landmarks read off a grade: the open surface (not
    `closed`) and the ceiling (`closed` or `given`). -/
def baseLandmarks (b : Bucket) : Bool × Bool := (b == .closed, b == .closed || b == .given)

/-- **The base grading is given, open and closed**: the two landmarks
    separate exactly `given`, `closed`, and the open non-seed grades taken
    together. -/
theorem baseLandmarks_eq_iff (a b : Bucket) :
    baseLandmarks a = baseLandmarks b ↔
      a = b ∨ ((a = .vouched ∨ a = .anonymous) ∧ (b = .vouched ∨ b = .anonymous)) := by
  cases a <;> cases b <;> simp [baseLandmarks] <;> decide

/-- **No coarser grading defines both**: any grading through which the two
    base landmarks factor separates given, closed and open. -/
theorem base_coarsest {β : Type} (f : Bucket → β) (g : β → Bool × Bool)
    (hg : ∀ b, baseLandmarks b = g (f b)) (a b : Bucket) (h : f a = f b) :
    a = b ∨ ((a = .vouched ∨ a = .anonymous) ∧ (b = .vouched ∨ b = .anonymous)) :=
  (baseLandmarks_eq_iff a b).mp (by rw [hg a, hg b, h])

/-- The three landmarks read off a grade: the open surface (not `closed`),
    the ceiling (`closed` or `given`), and the provenance threshold
    (`anonymous`). -/
def landmarks (b : Bucket) : Bool × Bool × Bool :=
  (b == .closed, b == .closed || b == .given, b == .anonymous)

/-- **No finer grading is needed**: distinct grades differ on a
    landmark. -/
theorem landmarks_injective : Function.Injective landmarks := by
  intro a b h
  cases a <;> cases b <;> simp_all [landmarks]

/-- **No coarser grading suffices**: any grading through which the three
    landmarks factor separates all four grades. Each merge of two grades
    loses a landmark. -/
theorem grades_coarsest {β : Type} (f : Bucket → β) (g : β → Bool × Bool × Bool)
    (hg : ∀ b, landmarks b = g (f b)) : Function.Injective f :=
  fun a b h => landmarks_injective (by rw [hg a, hg b, h])

/-- **A threshold on corroboration needs a finer grading**: two parts with
    the same grade, `vouched`, one corroborated and one not. -/
theorem corroboration_not_graded :
    classify (fun _ : Unit => true) (fun _ : Unit => ()) (fun _ : Unit => false)
        (⟨fun _ => true, fun _ => true⟩ : Policy Unit) [Evidence.vouch () 1 ()]
        (Node.derived 1 () []) = .vouched ∧
    classify (fun _ : Unit => true) (fun _ : Unit => ()) (fun _ : Unit => false)
        (⟨fun _ => true, fun _ => true⟩ : Policy Unit)
        [Evidence.vouch () 1 (), Evidence.corroboration () 1]
        (Node.derived 1 () []) = .vouched ∧
    corroborated (⟨fun _ => true, fun _ => true⟩ : Policy Unit)
        ([Evidence.vouch () 1 ()] : EvidenceRecord Unit Unit) (Node.derived 1 () []) = false ∧
    corroborated (⟨fun _ => true, fun _ => true⟩ : Policy Unit)
        ([Evidence.vouch () 1 (), Evidence.corroboration () 1] : EvidenceRecord Unit Unit)
        (Node.derived 1 () []) = true := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [classify, established, corroborated, Node.id]

end Evidence
