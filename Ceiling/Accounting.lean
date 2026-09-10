import Ceiling.Classify

/-!
# Ceiling — Accounting: the trust surface, the assumption basis, and `Total`

Mirrors the axios `docs/models/lean-surety/SuretyCeiling/Ceiling.lean`'s
accounting layer over `Ceiling.Classify`'s inductive `classify`, generalized off the
domain-specific field list onto the abstract `Payload`/`gate`/`tagOf`/
`closureOk` parametrization.
-/

namespace Ceiling

variable {Payload Tag Signer : Type} [DecidableEq Tag]

/-- **The trust surface `T(a)`**: the closure minus its `closed` members —
    every node that classifies into one of the three residue buckets. -/
def trustSurface (gate : Payload → Bool) (tagOf : Payload → Tag) (closureOk : Payload → Bool)
    (P : Policy Signer) (σ : Snapshot Signer Tag) (a : Node Payload) :
    List (Node Payload) :=
  (depclosure a).filter fun m => !decide (classify gate tagOf closureOk P σ m = .closed)

/-- **The assumption basis `B(a)`**: the policy-admitted evidence the walk's
    non-residue classifications rest on — a counted corroboration for each
    `closed` member of `depclosure a`, and a counted vouch for each
    established member of `depclosure a`. (The genesis-seed identities
    themselves are a set of *nodes*, not evidence — read directly off
    `depclosure a` filtered by `Node.seed?`, not folded into this list.) -/
def basis (gate : Payload → Bool) (tagOf : Payload → Tag) (closureOk : Payload → Bool)
    (P : Policy Signer) (σ : Snapshot Signer Tag) (a : Node Payload) :
    Snapshot Signer Tag :=
  σ.filter fun e => match e with
    | .corroboration s t =>
        P.admittedCorroborator s &&
          (depclosure a).any fun m =>
            decide (m.id = t) && decide (classify gate tagOf closureOk P σ m = .closed)
    | .vouch s t tag =>
        P.admittedVoucher s &&
          (depclosure a).any fun m =>
            decide (m.id = t) &&
              match m with
              | .derived _ payload _ =>
                  decide (tag = tagOf payload) && established gate tagOf P σ m.id payload
              | .ground .. => false

-- ===========================================================================
-- Closure monotonicity — the assumption basis grows as the closure does (X10)
-- ===========================================================================

/-- **`depclosure_mono`**: dependency closure is monotone in closure membership —
    if `c` sits anywhere in `d`'s closure, everything in `c`'s own closure sits in
    `d`'s too. Consumed by `basis_mono_closure` below to serve the calculi
    section's "an artifact's basis contains its inputs' bases": every downstream
    node's closure content is already accounted for in the node depending on it.
    Proved by induction on `d`, mirroring `depclosure`'s own well-founded recursion
    (`depclosure.induct`): at `d`'s own root the containment is reflexivity;
    through an input `q`, `c`'s membership in `depclosure d` places it inside
    `depclosure q.1` (the induction hypothesis at that strictly smaller input),
    and `depclosure q.1` is itself one summand of `depclosure d`'s `flatMap`.
    Homed here rather than in `Node.lean` because X10's declared surface is
    `Accounting.lean` and `Growth.lean` only, mirroring
    `attestGap_of_established_not_closed`'s same homing note further below. -/
theorem depclosure_mono :
    ∀ (d c : Node Payload), c ∈ depclosure d → depclosure c ⊆ depclosure d := by
  intro d
  induction d using depclosure.induct with
  | case1 i isSeed =>
      intro c hc
      simp only [depclosure, List.mem_singleton] at hc
      subst hc
      exact fun _ h => h
  | case2 i payload inputs ih =>
      intro c hc
      rw [depclosure] at hc
      simp only [List.mem_cons, List.mem_flatMap] at hc
      rcases hc with hc | ⟨q, hq, hcq⟩
      · subst hc
        exact fun _ h => h
      · have hsub : depclosure c ⊆ depclosure q.1 := ih q c hcq
        intro x hx
        rw [depclosure]
        simp only [List.mem_cons, List.mem_flatMap]
        exact Or.inr ⟨q, hq, hsub hx⟩

/-- **`basis_mono_closure`** (X10): the assumption basis is monotone in closure
    membership — an artifact's basis contains its inputs' bases. For
    `c ∈ depclosure d` (so `c` sits anywhere among `d`'s dependencies, `d` itself
    included), every evidence `basis … c` counts is also counted in `basis … d`.
    Serves the calculi section's reading of `basis` and `depclosure` directly:
    `basis`'s two clauses only ever ask whether SOME member of
    `(depclosure a).any …` matches, never which node `a` itself is, so widening
    the search list along `depclosure_mono` (`c`'s closure ⊆ `d`'s) is the entire
    argument — each evidence species is the same two-line pattern
    `basis_mono_snapshot` (further below) already uses for `σ`-growth, applied
    here to closure containment instead. -/
theorem basis_mono_closure (gate : Payload → Bool) (tagOf : Payload → Tag)
    (closureOk : Payload → Bool) (P : Policy Signer) (σ : Snapshot Signer Tag)
    {c d : Node Payload} (hc : c ∈ depclosure d) :
    ∀ e ∈ basis gate tagOf closureOk P σ c, e ∈ basis gate tagOf closureOk P σ d := by
  intro e he
  simp only [basis, List.mem_filter] at he ⊢
  obtain ⟨heσ, hpred⟩ := he
  refine ⟨heσ, ?_⟩
  cases e with
  | corroboration s t =>
      simp only [Bool.and_eq_true_iff, List.any_eq_true] at hpred ⊢
      obtain ⟨hadm, m, hmem, hmatch⟩ := hpred
      exact ⟨hadm, m, depclosure_mono d c hc hmem, hmatch⟩
  | vouch s t tag =>
      simp only [Bool.and_eq_true_iff, List.any_eq_true] at hpred ⊢
      obtain ⟨hadm, m, hmem, hmatch⟩ := hpred
      exact ⟨hadm, m, depclosure_mono d c hc hmem, hmatch⟩

/-- **`Total(a)`**: the trust surface contains nothing but genesis seeds —
    every non-seed closure member is `closed`. -/
def Total (gate : Payload → Bool) (tagOf : Payload → Tag) (closureOk : Payload → Bool)
    (P : Policy Signer) (σ : Snapshot Signer Tag) (a : Node Payload) : Prop :=
  ∀ m ∈ trustSurface gate tagOf closureOk P σ a, m.seed? = true

/-- **`ProvenanceFloorByBasis(a)`**: the ORIGINAL id-keyed form of the
    provenance floor. Kept under this name only because
    `provenanceFloor_basis_keyed_admits_anonymous` (below) needs it as its
    witness's antecedent; `ProvenanceFloor` (further below) is the current
    floor and the name every other theorem in this file states against.

    Every non-seed member of `a`'s closure is `derived` and carries a
    policy-admitted vouch — for that member's own `id`, at that member's own
    `tagOf` payload — enumerated in `basis a`. The defect this form hides:
    `basis`'s vouch clause discharges through an EXISTENTIAL over some
    closure member sharing the target `id` (`basis`'s vouch clause, above),
    not over the member being asked about, so two distinct members sharing
    an `id` can let one member's establishment stand in for the other's —
    `Node.id` carries no uniqueness invariant (`Ceiling.Node.id`'s own
    docstring: "Evidence targets an `id`, not a full `Node` value"). A
    non-seed `.ground` member is excluded exactly as it is from `Total`:
    `basis`'s vouch match is structurally `false` on `.ground` (the `match m
    with | .ground .. => false` clause), independent of policy or snapshot,
    so it can never supply the vouch this definition asks for. -/
def ProvenanceFloorByBasis (gate : Payload → Bool) (tagOf : Payload → Tag) (closureOk : Payload → Bool)
    (P : Policy Signer) (σ : Snapshot Signer Tag) (a : Node Payload) : Prop :=
  ∀ m ∈ depclosure a, m.seed? = false →
    ∃ i payload inputs, m = Node.derived i payload inputs ∧
      ∃ s, Evidence.vouch s i (tagOf payload) ∈ basis gate tagOf closureOk P σ a

/-- **`provenanceFloor_basis_keyed_admits_anonymous`**: mechanizes the
    lead-maintainer's F5 finding (`.ledger/deposits/reframe/lead-maintainer/
    X7-merge-gate.md`, the `at:: 70414cd` span) against the CURRENT (at the
    time of the finding) `ProvenanceFloorByBasis` — the witness the
    restatement below responds to, landing here so the reader meets the
    failure before the fix.

    Two `derived` children share `id = 1` with different payloads (`true`,
    `false`) under `gate := id` (`fun p => p`) and a constant `tagOf`. One
    admitted vouch for `id = 1` establishes the `true` child (`gate true =
    true`); the `false` child's own `gate` fails (`gate false = false`), so
    it is never established in its own right and `classify` lands it
    `establishGap`. But `ProvenanceFloorByBasis`'s existential search
    inside `basis` is keyed on `id` alone: it asks only whether SOME member
    of the closure sharing `id = 1` is established, and the `true` child
    supplies that — so the SAME evidence value `basis` admits for the `true`
    child is also, mechanically, a member of `basis` when the definition is
    asked about the `false` child. `ProvenanceFloorByBasis` holds at the
    whole closure while one of its non-seed members carries no testimony of
    its own.

    The root (`id = 2`) needs its own vouch to hold the antecedent over the
    WHOLE closure (`ProvenanceFloorByBasis` quantifies over every non-seed
    member, not just the colliding pair); its payload is fixed to `true` so
    `gate` passes on it too. Nothing about the root is part of the finding
    itself. -/
theorem provenanceFloor_basis_keyed_admits_anonymous :
    ∃ (P : Policy Unit) (σ : Snapshot Unit Unit) (a : Node Bool),
      ProvenanceFloorByBasis (fun p : Bool => p) (fun _ : Bool => ()) (fun _ : Bool => true)
        P σ a ∧
      ∃ m ∈ depclosure a, m.seed? = false ∧
        classify (fun p : Bool => p) (fun _ : Bool => ()) (fun _ : Bool => true) P σ m
          = .establishGap := by
  have hlist :
      depclosure (Node.derived (Payload := Bool) 2 true
          [Node.derived 1 true [], Node.derived 1 false []]) =
        [Node.derived 2 true [Node.derived 1 true [], Node.derived 1 false []],
          Node.derived 1 true [], Node.derived 1 false []] := by
    rw [depclosure]; simp [depclosure]
  refine ⟨⟨fun _ => true, fun _ => true⟩,
    [Evidence.vouch () 1 (), Evidence.vouch () 2 ()],
    Node.derived 2 true [Node.derived 1 true [], Node.derived 1 false []], ?_, ?_⟩
  · intro m hmem hnotSeed
    rw [hlist] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hmem | hmem | hmem
    · subst hmem
      exact ⟨2, true, [Node.derived 1 true [], Node.derived 1 false []], rfl, (), by
        simp [basis, established, Node.id, hlist]⟩
    · subst hmem
      exact ⟨1, true, [], rfl, (), by
        simp [basis, established, Node.id, hlist]⟩
    · subst hmem
      exact ⟨1, false, [], rfl, (), by
        simp [basis, established, Node.id, hlist]⟩
  · refine ⟨Node.derived 1 false [], ?_, rfl, ?_⟩
    · rw [hlist]; simp
    · simp [classify, established]

/-- **`ProvenanceFloor(a)`** (formerly `ProvenanceCeiling`; the bounded
    interval has two ends and this is the lower): the provenance floor,
    stated NODE-WISE — every non-seed member of `a`'s closure is itself
    `established`: its own `gate` passes over its own payload, and an
    admitted vouch names its own `id` at its own `tagOf` payload. "Nothing
    anonymous": no non-seed part of the closure stands on testimony that
    names some OTHER part sharing its `id`.

    This restates the id-keyed `ProvenanceFloorByBasis` above: `Node.id`
    carries no uniqueness invariant, so a floor keyed through `basis`'s
    id-only existential search can be met on a different member's
    establishment, not the asked-about member's own —
    `provenanceFloor_basis_keyed_admits_anonymous` above mechanizes the
    gap. This form closes it: `established` is computed at THIS member's
    own `(id, payload)` pair directly, never searched for elsewhere.

    Still deliberately weaker than `Total`: a member can satisfy
    `established` while still failing `closureOk`, `corroborated`, or
    recursive closure — everything else `Total` additionally demands
    (`total_iff_every_nonseed_closed`). A non-seed `.ground` member has no
    payload to gate or vouch for, so it can never satisfy the existential
    below — the same exclusion `ProvenanceFloorByBasis` and `Total` both
    make, now forced by `m`'s shape rather than by `basis`'s match. -/
def ProvenanceFloor (gate : Payload → Bool) (tagOf : Payload → Tag) (closureOk : Payload → Bool)
    (P : Policy Signer) (σ : Snapshot Signer Tag) (a : Node Payload) : Prop :=
  ∀ m ∈ depclosure a, m.seed? = false →
    ∃ i payload inputs, m = Node.derived i payload inputs ∧
      established gate tagOf P σ i payload = true

-- ===========================================================================
-- Distance to the ceiling
-- ===========================================================================

/-- **`distance(a)`**: the number of members of `trustSurface … a` that carry
    an admitted vouch and have not yet closed — the abstract's "the distance
    remaining is derived: it is the number of parts that carry a vouch and
    have not yet closed." Formalized as the `attestGap` bucket's count:
    `attestGap` is exactly `established` (`Classify.established`, `gate ∧`
    admitted vouch) holding while the closure conjunction (`closureOk ∧`
    corroborated `∧` recursive closure) fails — established-but-not-closed,
    read off `Classify.classify`'s cascade (Classify.lean:65) over its four
    buckets (Classify.lean:34).

    Two readings of "carries a vouch" were live here, and were checked
    against each other, not picked silently: a RAW reading (some admitted
    vouch event in `σ` targets this member's `id`/`tag`, `gate` aside) and
    the `attestGap`/`established` reading (`gate` holds too). They diverge
    on a member with an admitted vouch event in `σ` but a failing `gate`: it
    classifies `establishGap`, never `attestGap`, so the raw reading would
    count it and this one would not — a real, non-vacuous divergence in this
    abstract model (`gate` is an arbitrary `Payload → Bool`, so a
    vouched-but-gate-failing member is reachable, e.g. `gate := fun _ =>
    false` over any vouched id). The `attestGap` reading is the one taken,
    because it is not a second, competing formalization of "carries a vouch"
    invented for this definition — it is the SAME conjunction the file
    already uses for that phrase: `basis`'s vouch clause (Accounting.lean:37)
    and `ProvenanceFloor`'s floor (`def ProvenanceFloor` above) both key
    "carries a vouch" on `established`, never on bare σ-membership. Seeds
    are never counted: `seeds_are_imports` puts every seed in `.import`,
    never `.attestGap`, independent of this filter (`trustSurface` itself
    already excludes `.closed`, never seeds).

    `distance` is **not antitone in `σ` in general**
    (`distance_not_anti_snapshot`): a member can gain establishment as
    evidence grows and move from `establishGap` into the counted
    `attestGap` bucket, so the count can rise. It IS antitone **from the
    provenance floor** (`distance_anti_snapshot_of_provenance_floor`):
    once `ProvenanceFloor` holds at `σ`, every non-seed member is already
    established, so growth can only close members out of the count, never
    newly establish one into it. -/
def distance (gate : Payload → Bool) (tagOf : Payload → Tag) (closureOk : Payload → Bool)
    (P : Policy Signer) (σ : Snapshot Signer Tag) (a : Node Payload) : Nat :=
  ((trustSurface gate tagOf closureOk P σ a).filter fun m =>
    decide (classify gate tagOf closureOk P σ m = .attestGap)).length

/-- **`distance_eq_zero_of_total`**: `Total` forces `distance` to zero.
    `Total` puts every trust-surface member into `.import` alone
    (`m.seed? = true`, and `seeds_are_imports` is the only bucket a seed ever
    reaches — `attestGap` is a non-seed bucket by that same lemma's
    contrapositive), so no trust-surface member can classify `.attestGap`
    and `distance`'s filter keeps nothing. Serves the abstract's "distance
    remaining" language at the ceiling itself: nothing remains. -/
theorem distance_eq_zero_of_total (gate : Payload → Bool) (tagOf : Payload → Tag)
    (closureOk : Payload → Bool) (P : Policy Signer) (σ : Snapshot Signer Tag) (a : Node Payload)
    (hTotal : Total gate tagOf closureOk P σ a) :
    distance gate tagOf closureOk P σ a = 0 := by
  simp only [distance, List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro m hmem
  simp only [decide_eq_true_eq]
  intro hattest
  have himport : classify gate tagOf closureOk P σ m = .import :=
    seeds_are_imports gate tagOf closureOk P σ m (hTotal m hmem)
  rw [himport] at hattest
  exact absurd hattest (by decide)

-- ===========================================================================
-- Completeness
-- ===========================================================================

/-- A seed anywhere in `a`'s closure sits in `a`'s trust surface regardless of
    `σ` and `P` — structural: seeds classify `import`, never `closed`. -/
theorem seeds_always_residual (gate : Payload → Bool) (tagOf : Payload → Tag)
    (closureOk : Payload → Bool) (P : Policy Signer) (σ : Snapshot Signer Tag)
    (a m : Node Payload) (hmem : m ∈ depclosure a) (hseed : m.seed? = true) :
    m ∈ trustSurface gate tagOf closureOk P σ a := by
  simp only [trustSurface, List.mem_filter]
  refine ⟨hmem, ?_⟩
  have : classify gate tagOf closureOk P σ m = .import :=
    seeds_are_imports gate tagOf closureOk P σ m hseed
  simp [this]

/-- **`total_iff_every_nonseed_closed`**: `Total a` holds iff every non-seed
    member of `a`'s closure classifies `closed` — the direct unfolding of
    "the trust surface contains nothing but seeds," bypassing the
    `trustSurface` filter at call sites. -/
theorem total_iff_every_nonseed_closed (gate : Payload → Bool) (tagOf : Payload → Tag)
    (closureOk : Payload → Bool) (P : Policy Signer) (σ : Snapshot Signer Tag)
    (a : Node Payload) :
    Total gate tagOf closureOk P σ a ↔
      ∀ m ∈ depclosure a, m.seed? = false → classify gate tagOf closureOk P σ m = .closed := by
  constructor
  · intro hTotal m hmem hnotseed
    by_cases hnc : classify gate tagOf closureOk P σ m = .closed
    · exact hnc
    · exact absurd (hTotal m (by simp only [trustSurface, List.mem_filter]; exact ⟨hmem, by simp [hnc]⟩))
        (by simp [hnotseed])
  · intro h m hmemSurface
    simp only [trustSurface, List.mem_filter] at hmemSurface
    obtain ⟨hmem, hnc⟩ := hmemSurface
    by_cases hnotseed : m.seed? = true
    · exact hnotseed
    · exact absurd (h m hmem (by simpa using hnotseed)) (by simpa using hnc)

/-- One unclosed non-seed member anywhere in the closure defeats `Total` —
    the safety display (the reference's `laundered_never_total`,
    neutralized): a node whose verification did not close cannot be hidden
    by any policy or snapshot; it sits in the trust surface and `Total`
    fails. The contrapositive of `total_iff_every_nonseed_closed`'s forward
    direction, named because it is the sentence instances quote against
    their defeated-`Total` witnesses. -/
theorem unclosed_member_defeats_total (gate : Payload → Bool) (tagOf : Payload → Tag)
    (closureOk : Payload → Bool) (P : Policy Signer) (σ : Snapshot Signer Tag)
    (a m : Node Payload) (hmem : m ∈ depclosure a) (hnotSeed : m.seed? = false)
    (hnc : classify gate tagOf closureOk P σ m ≠ .closed) :
    ¬ Total gate tagOf closureOk P σ a :=
  fun hTotal =>
    hnc ((total_iff_every_nonseed_closed gate tagOf closureOk P σ a).mp hTotal m hmem hnotSeed)

/-- Every `closed` member of `a`'s closure carries a policy-admitted
    corroboration **targeting that member** enumerated in `basis a` — the
    derived-species half of the two-species story (surety's reference proved
    only the vouch half). The conclusion is pinned to `m` through `m.id`,
    which is what `Evidence` targets (`Ceiling.Node.id`): an unrelated
    corroboration sitting elsewhere in the basis does not discharge it. -/
theorem closed_carries_corroboration_in_basis (gate : Payload → Bool) (tagOf : Payload → Tag)
    (closureOk : Payload → Bool) (P : Policy Signer) (σ : Snapshot Signer Tag)
    (a m : Node Payload) (hmem : m ∈ depclosure a)
    (hclosed : classify gate tagOf closureOk P σ m = .closed) :
    ∃ s, Evidence.corroboration (Tag := Tag) s m.id ∈ basis gate tagOf closureOk P σ a := by
  have hcorr : corroborated P σ m = true := by
    cases m with
    | ground i isSeed => simp [classify] at hclosed
    | derived i payload inputs =>
        exact (declaration_alone_never_closes gate tagOf closureOk P σ i payload inputs hclosed).2
  simp only [corroborated, List.any_eq_true] at hcorr
  obtain ⟨e, heσ, hematch⟩ := hcorr
  cases e with
  | corroboration s t =>
      simp only [Bool.and_eq_true_iff, decide_eq_true_eq] at hematch
      obtain ⟨hadm, ht⟩ := hematch
      subst ht
      refine ⟨s, ?_⟩
      simp only [basis, List.mem_filter]
      refine ⟨heσ, ?_⟩
      simp only [hadm, Bool.true_and, List.any_eq_true]
      exact ⟨m, hmem, by simp [hclosed]⟩
  | vouch s t tag => simp at hematch

/-- Every `closed` member of `a`'s closure carries a policy-admitted vouch
    **for that member's own `id` at that member's own tag** enumerated in
    `basis a` — the asserted-species half. Stated on the `derived`
    constructor, like `declaration_alone_never_closes`, because the vouched
    tag is `tagOf` the member's OWN payload and only that constructor has
    one; `ground` nodes never classify `closed` (`ground_forced_import`), so
    nothing is lost. -/
theorem closed_carries_vouch_in_basis (gate : Payload → Bool) (tagOf : Payload → Tag)
    (closureOk : Payload → Bool) (P : Policy Signer) (σ : Snapshot Signer Tag)
    (a : Node Payload) (i : Nat) (payload : Payload) (inputs : List (Node Payload))
    (hmem : Node.derived i payload inputs ∈ depclosure a)
    (hclosed : classify gate tagOf closureOk P σ (Node.derived i payload inputs) = .closed) :
    ∃ s, Evidence.vouch s i (tagOf payload) ∈ basis gate tagOf closureOk P σ a := by
  have hest :=
    (declaration_alone_never_closes gate tagOf closureOk P σ i payload inputs hclosed).1
  have hunfold := hest
  simp only [established] at hunfold
  obtain ⟨_, hv⟩ := Bool.and_eq_true_iff.mp hunfold
  simp only [List.any_eq_true] at hv
  obtain ⟨e, heσ, hematch⟩ := hv
  cases e with
  | vouch s t tag =>
      simp only [Bool.and_eq_true_iff, decide_eq_true_eq] at hematch
      obtain ⟨⟨hsv, htv⟩, htagv⟩ := hematch
      subst htv
      subst htagv
      refine ⟨s, ?_⟩
      simp only [basis, List.mem_filter]
      refine ⟨heσ, ?_⟩
      simp only [hsv, Bool.true_and, List.any_eq_true]
      exact ⟨_, hmem, by simp [Node.id, hest]⟩
  | corroboration s t => simp at hematch

/-- Packaged enumeration: under `Total a`, EVERY non-seed member of `a`'s
    closure is `derived` and carries both evidence species in `basis a`,
    each pinned to THAT member — a corroboration targeting its own `id`, and
    a vouch for its own `id` at `tagOf` its own payload. `Total` forces each
    non-seed member `closed` (`total_iff_every_nonseed_closed`) and a
    `closed` member is never `ground` (`ground_forced_import`), from which
    both per-member halves above apply. This is the "nothing is silently
    trusted at the ceiling" display: the enumeration ranges over the whole
    closure, not just the root, and a counted item can stand in for another
    member only where the two share an `id` — i.e. are the same principal
    under the model's identity notion, which is exactly what `Evidence`
    targets (`Ceiling.Node.id`); the vouch half pins the member's `tagOf`
    payload besides. It needs `Total` nontrivially (an unclosed member has
    no counted evidence to enumerate). The root-only reading follows at
    `m := a` via `self_mem_depclosure`. -/
theorem total_carries_both_species (gate : Payload → Bool) (tagOf : Payload → Tag)
    (closureOk : Payload → Bool) (P : Policy Signer) (σ : Snapshot Signer Tag)
    (a : Node Payload) (hTotal : Total gate tagOf closureOk P σ a)
    (m : Node Payload) (hmem : m ∈ depclosure a) (hnotSeed : m.seed? = false) :
    ∃ i payload inputs, m = .derived i payload inputs ∧
      (∃ s, Evidence.corroboration (Tag := Tag) s i ∈ basis gate tagOf closureOk P σ a) ∧
      (∃ s, Evidence.vouch s i (tagOf payload) ∈ basis gate tagOf closureOk P σ a) := by
  have hclosed : classify gate tagOf closureOk P σ m = .closed :=
    (total_iff_every_nonseed_closed gate tagOf closureOk P σ a).mp hTotal m hmem hnotSeed
  cases m with
  | ground i isSeed =>
      rw [ground_forced_import] at hclosed
      exact absurd hclosed (by decide)
  | derived i payload inputs =>
      refine ⟨i, payload, inputs, rfl, ?_,
        closed_carries_vouch_in_basis gate tagOf closureOk P σ a i payload inputs hmem hclosed⟩
      simpa [Node.id] using
        closed_carries_corroboration_in_basis gate tagOf closureOk P σ a _ hmem hclosed

/-- **`total_subset_provenance_floor`**: `Total a → ProvenanceFloor a` —
    the trust-surface ceiling sits inside the provenance floor, the
    containment half of the paper's bounded interval. Direct from
    `total_iff_every_nonseed_closed` and `declaration_alone_never_closes`:
    under `Total`, every non-seed member classifies `closed`, and a `closed`
    member is never `ground` (`ground_forced_import`) and is established at
    its OWN `(id, payload)` — exactly what the node-wise `ProvenanceFloor`
    now asks for, with no detour through `basis`. -/
theorem total_subset_provenance_floor (gate : Payload → Bool) (tagOf : Payload → Tag)
    (closureOk : Payload → Bool) (P : Policy Signer) (σ : Snapshot Signer Tag)
    (a : Node Payload) (hTotal : Total gate tagOf closureOk P σ a) :
    ProvenanceFloor gate tagOf closureOk P σ a := by
  intro m hmem hnotSeed
  have hclosed : classify gate tagOf closureOk P σ m = .closed :=
    (total_iff_every_nonseed_closed gate tagOf closureOk P σ a).mp hTotal m hmem hnotSeed
  cases m with
  | ground i isSeed =>
      rw [ground_forced_import] at hclosed
      exact absurd hclosed (by decide)
  | derived i payload inputs =>
      exact ⟨i, payload, inputs, rfl,
        (declaration_alone_never_closes gate tagOf closureOk P σ i payload inputs hclosed).1⟩

-- ===========================================================================
-- Non-vacuity (the generic satisfiability-sense pattern)
-- ===========================================================================

/-- A policy admitting no vouchers at all forbids every non-seed `Total`:
    establishment always requires an admitted vouch, so no non-seed node can
    classify `closed`, and `total_iff_every_nonseed_closed` then forces every
    non-seed `a` out of `Total`. -/
theorem no_vouchers_no_total (gate : Payload → Bool) (tagOf : Payload → Tag)
    (closureOk : Payload → Bool) (P : Policy Signer) (σ : Snapshot Signer Tag)
    (hempty : ∀ s, P.admittedVoucher s = false)
    (a : Node Payload) (hnotSeed : a.seed? = false) :
    ¬ Total gate tagOf closureOk P σ a := by
  intro hTotal
  have hclosed : classify gate tagOf closureOk P σ a = .closed :=
    (total_iff_every_nonseed_closed gate tagOf closureOk P σ a).mp hTotal a
      (self_mem_depclosure a) hnotSeed
  cases a with
  | ground i isSeed =>
      have himport := ground_forced_import gate tagOf closureOk P σ i isSeed
      rw [himport] at hclosed
      exact absurd hclosed (by decide)
  | derived i payload inputs =>
      have hest :=
        (declaration_alone_never_closes gate tagOf closureOk P σ i payload inputs hclosed).1
      simp only [established, Bool.and_eq_true_iff] at hest
      obtain ⟨_, hv⟩ := hest
      simp only [List.any_eq_true] at hv
      obtain ⟨e, _heσ, hematch⟩ := hv
      cases e with
      | vouch s t tag =>
          simp only [Bool.and_eq_true_iff] at hematch
          exact absurd hematch.1.1 (by simp [hempty s])
      | corroboration s t => simp at hematch

/-- **`provenance_floor_not_total`**: a concrete node genuinely inside
    `ProvenanceFloor` but outside `Total` — `total_subset_provenance_floor`
    is a proper containment, not an accidental equality; the interval between
    the floor and the ceiling has interior.

    The witness `a := .derived 1 () []` is the SOLE member of its own
    closure (`inputs = []`) and is non-seed unconditionally
    (`Node.seed?` on `.derived` is always `false`) — this is **not** the
    degenerate all-seed configuration the vacuity trap hides behind: with no
    non-seed member at all, `total_iff_every_nonseed_closed`'s universal
    would hold vacuously and `Total` would already be true, making any
    separation from `ProvenanceFloor` impossible to witness. Here the
    universal is instantiated non-vacuously, at `a` itself, and the
    separation is carried entirely by that one `.derived` node: it genuinely
    holds an admitted vouch (`established` is `gate ∧ admitted vouch`, and
    both hold, so `established = true`) while genuinely failing to close
    (`closureOk` is forced `false`, so `classify` lands `.attestGap`, never
    `.closed`). `established` is asked directly at this node's own `(id,
    payload)` — exactly the fact this witness demonstrates, without the
    `basis` indirection `ProvenanceFloorByBasis` used to need. -/
theorem provenance_floor_not_total :
    ∃ (P : Policy Unit) (σ : Snapshot Unit Unit) (a : Node Unit),
      ProvenanceFloor (fun _ : Unit => true) (fun _ : Unit => ()) (fun _ : Unit => false) P σ a ∧
      ¬ Total (fun _ : Unit => true) (fun _ : Unit => ()) (fun _ : Unit => false) P σ a := by
  refine ⟨⟨fun _ => false, fun _ => true⟩, [Evidence.vouch () 1 ()], Node.derived 1 () [], ?_, ?_⟩
  · intro m hmem hnotSeed
    have hlist : depclosure (Node.derived (Payload := Unit) 1 () []) = [Node.derived 1 () []] := by
      rw [depclosure]; simp
    rw [hlist, List.mem_singleton] at hmem
    subst hmem
    exact ⟨1, (), [], rfl, by simp [established]⟩
  · refine unclosed_member_defeats_total (fun _ : Unit => true) (fun _ : Unit => ())
      (fun _ : Unit => false) ⟨fun _ => false, fun _ => true⟩ [Evidence.vouch () 1 ()]
      (Node.derived 1 () []) (Node.derived 1 () []) (self_mem_depclosure _) rfl ?_
    simp [classify, established, corroborated]

/-- **`provenance_floor_interior_climbing`**: a witness genuinely PARTWAY UP
    the bounded interval, strictly stronger than `provenance_floor_not_total`
    along both axes that witness left minimal.

    `closureOk` is **non-constant** — `id : Bool → Bool` on a two-node
    payload, `true` for `child` and `false` for `root` — so the configuration
    is not a world where closure is structurally unreachable: `child` reaches
    `.closed`, `root` does not, and both outcomes are witnessed by the SAME
    `closureOk`, at the SAME `σ` and `P`, differing only in which payload is
    asked. This is what makes the interval genuinely climbable rather than a
    fixed unreachable ceiling.

    `depclosure root` has **two members joined by a real dependency edge**:
    `root := .derived 2 false [child]` names `child` in its own `inputs`, so
    `depclosure root = [root, child]` is composition, not inspection of an
    isolated point — `root`'s own `recClosed` clause is discharged by
    `child`'s classification, exercising the recursive half of `classify`
    that a singleton closure never reaches at all.

    Both members are **established** (each carries an admitted vouch keyed to
    its own `id` and `tagOf`) AND **corroborated** (each carries an admitted
    corroboration targeting its own `id`), so `ProvenanceFloor` holds at
    BOTH and neither is disqualified on the record-and-testimony axes —
    `closureOk` is isolated as the ONE conjunct that tells `root` and `child`
    apart: `child` passes it and reaches `.closed`; `root` fails it alone
    (established ✓, corroborated ✓, recClosed ✓ — trivially, `child` already
    closed) and lands `.attestGap` on `closureOk` by itself, not on some
    other unmet condition riding along with it. Genuinely partway, with one
    real success and one real, precisely-attributable shortfall in the same
    closure, under the same policy and snapshot.

    **The gap is a reported count, not an aspiration**: `trustSurface` at this
    witness is exactly `[root]` — `child` is filtered out because it closed,
    `root` remains because it did not, and nothing else is in the closure to
    pad or hide the count. `root` is precisely the enumerable member that
    meets the floor (`ProvenanceFloor`'s vouch) while failing to close —
    the corpus-reportable gap the paper claims, demonstrated at size 1 rather
    than merely shown non-empty.

    `provenance_floor_not_total`'s singleton witness is KEPT: it remains
    the true minimal case — no composition, `closureOk` constantly `false` —
    useful precisely because it isolates non-vacuity from every other moving
    part. This theorem is the case built on top of it: same shape of claim,
    with the composition and the partial-climb structure the paper's
    "bounded interval a system CLIMBS" language actually describes. -/
theorem provenance_floor_interior_climbing :
    ∃ (P : Policy Unit) (σ : Snapshot Unit Unit) (a : Node Bool),
      ProvenanceFloor (fun _ : Bool => true) (fun _ : Bool => ()) id P σ a ∧
      ¬ Total (fun _ : Bool => true) (fun _ : Bool => ()) id P σ a ∧
      trustSurface (fun _ : Bool => true) (fun _ : Bool => ()) id P σ a =
        [Node.derived 2 false [Node.derived 1 true []]] := by
  have hlist :
      depclosure (Node.derived (Payload := Bool) 2 false [Node.derived 1 true []]) =
        [Node.derived 2 false [Node.derived 1 true []], Node.derived 1 true []] := by
    rw [depclosure]; simp [depclosure]
  refine ⟨⟨fun _ => true, fun _ => true⟩,
    [Evidence.vouch () 1 (), Evidence.corroboration () 1, Evidence.vouch () 2 (), Evidence.corroboration () 2],
    Node.derived 2 false [Node.derived 1 true []], ?_, ?_, ?_⟩
  · intro m hmem hnotSeed
    rw [hlist] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hmem | hmem
    · subst hmem
      exact ⟨2, false, [Node.derived 1 true []], rfl, by simp [established]⟩
    · subst hmem
      exact ⟨1, true, [], rfl, by simp [established]⟩
  · refine unclosed_member_defeats_total (fun _ : Bool => true) (fun _ : Bool => ()) id
      ⟨fun _ => true, fun _ => true⟩
      [Evidence.vouch () 1 (), Evidence.corroboration () 1, Evidence.vouch () 2 (), Evidence.corroboration () 2]
      (Node.derived 2 false [Node.derived 1 true []]) (Node.derived 2 false [Node.derived 1 true []])
      (self_mem_depclosure _) rfl ?_
    simp [classify, established, corroborated]
  · simp only [trustSurface, hlist]
    simp [classify, established, corroborated, Node.id]

/-- **`distance_interior_climbing`**: at `provenance_floor_interior_climbing`'s
    two-node witness — floor met (`ProvenanceFloor`), ceiling missed
    (`¬ Total`) — the distance remaining is exactly **one**. `trustSurface`
    there is `[root]` (that theorem's third conjunct); `root` is `attestGap`
    (established via its own vouch and corroboration, recursively closed
    through `child`, failing only `closureOk`), so `distance`'s filter keeps
    it alone. Serves the introduction's "a two-node artifact past the floor
    and short of the ceiling, its distance proved equal to one." -/
theorem distance_interior_climbing :
    distance (fun _ : Bool => true) (fun _ : Bool => ()) id
      ⟨fun _ => true, fun _ => true⟩
      [Evidence.vouch () 1 (), Evidence.corroboration () 1, Evidence.vouch () 2 (), Evidence.corroboration () 2]
      (Node.derived 2 false [Node.derived 1 true []]) = 1 := by
  have hlist :
      depclosure (Node.derived (Payload := Bool) 2 false [Node.derived 1 true []]) =
        [Node.derived 2 false [Node.derived 1 true []], Node.derived 1 true []] := by
    rw [depclosure]; simp [depclosure]
  have hsurf :
      trustSurface (fun _ : Bool => true) (fun _ : Bool => ()) id
        ⟨fun _ => true, fun _ => true⟩
        [Evidence.vouch () 1 (), Evidence.corroboration () 1, Evidence.vouch () 2 (), Evidence.corroboration () 2]
        (Node.derived 2 false [Node.derived 1 true []]) =
        [Node.derived 2 false [Node.derived 1 true []]] := by
    simp only [trustSurface, hlist]
    simp [classify, established, corroborated, Node.id]
  simp only [distance, hsurf]
  simp [classify, established, corroborated, Node.id]

-- ===========================================================================
-- Growth (Q3) — the assumption basis grows as the evidence snapshot grows
-- ===========================================================================

/-! `trustSurface` (above) and `basis` move in OPPOSITE directions as the evidence
snapshot `σ` grows: the surface can only contract (`Ceiling.trustSurface_anti_snapshot`,
`Ceiling.Classify.classify_closed_mono_snapshot`), while the basis — evidence, not
nodes — can only grow. This section proves the growing half, over the SAME growth
relation those theorems use: `Ceiling.Classify.SnapshotExt`, `∀ e ∈ σ, e ∈ σ'`.
`classify_closed_mono_snapshot`/`established_mono_snapshot` are defined in
`Classify` (this file's own import, transitively) rather than re-derived here —
the duplication the earlier import-cycle apologia justified is gone now that the
shared lemmas sit above both this file and `Junction` instead of only below one of
them. `basis_mono_snapshot` below is TRUE as stated: `basis` filters `σ` by a
`classify`-and-`established` test, and both of those move the same way
`classify_closed_mono_snapshot`/`established_mono_snapshot` already say they do,
so no weakening was needed. -/

/-- **`basis_mono_snapshot`** (Q3): the assumption basis grows as the evidence
    snapshot grows — every corroboration or vouch counted in `basis a` under `σ`
    is still counted under any `σ'` extending it, over the SAME relation
    `total_mono_snapshot`/`classify_closed_mono_snapshot` use. The two evidence
    species split exactly along `basis`'s own match: a counted corroboration
    survives because the `.closed` verdict it witnesses survives
    (`classify_closed_mono_snapshot`); a counted vouch survives because
    `established` survives (`established_mono_snapshot`) — `established` needs
    no recursion at all, it is a bare σ-membership test. -/
theorem basis_mono_snapshot (gate : Payload → Bool) (tagOf : Payload → Tag)
    (closureOk : Payload → Bool) (P : Policy Signer) {σ σ' : Snapshot Signer Tag}
    (hext : SnapshotExt σ σ') (a : Node Payload) :
    ∀ e ∈ basis gate tagOf closureOk P σ a, e ∈ basis gate tagOf closureOk P σ' a := by
  intro e he
  simp only [basis, List.mem_filter] at he ⊢
  obtain ⟨heσ, hpred⟩ := he
  refine ⟨hext e heσ, ?_⟩
  cases e with
  | corroboration s t =>
      simp only [Bool.and_eq_true_iff, List.any_eq_true] at hpred ⊢
      obtain ⟨hadm, m, hmem, hmatch⟩ := hpred
      refine ⟨hadm, m, hmem, ?_⟩
      simp only [decide_eq_true_eq] at hmatch ⊢
      obtain ⟨hid, hclosed⟩ := hmatch
      exact ⟨hid, classify_closed_mono_snapshot gate tagOf closureOk P hext m hclosed⟩
  | vouch s t tag =>
      simp only [Bool.and_eq_true_iff, List.any_eq_true] at hpred ⊢
      obtain ⟨hadm, m, hmem, hmatch⟩ := hpred
      refine ⟨hadm, m, hmem, ?_⟩
      cases m with
      | ground i isSeed => simp at hmatch
      | derived i payload inputs =>
          simp only [Bool.and_eq_true_iff, decide_eq_true_eq] at hmatch ⊢
          obtain ⟨hid, htag, hest⟩ := hmatch
          exact ⟨hid, htag, established_mono_snapshot hext gate tagOf P i payload hest⟩

-- ===========================================================================
-- Growth (Q3), the surface's own half — the trust surface CONTRACTS as the
-- evidence snapshot grows
-- ===========================================================================

/-- **`trustSurface_anti_snapshot`** (Q3, the surface's half of the two-orders
    table `docs/paper/_02-model.qmd` prints): the trust surface is ANTITONE in
    the evidence snapshot — the mirror image of `basis_mono_snapshot`'s
    monotone growth. One growth event moves the two accounting quantities in
    OPPOSITE directions, which is the entire point of carrying a residual
    surface and an assumption basis as two separate counts rather than one:
    the paper's claim that evidence buys down the surface while it spends up
    the basis is this lemma plus `basis_mono_snapshot`, nothing more.
    `trustSurface` filters the SAME `depclosure a` on both sides of the
    growth (`depclosure` never mentions `σ`); only the `classify … = .closed`
    test the filter runs varies with `σ`, and that test only ever checks
    σ-MEMBERSHIP positively, never absence — so growing `σ` can only move a
    member OUT of the surface (by closing it), never back in. That is exactly
    the contrapositive of `Ceiling.classify_closed_mono_snapshot`, applied
    pointwise. -/
theorem trustSurface_anti_snapshot (gate : Payload → Bool) (tagOf : Payload → Tag)
    (closureOk : Payload → Bool) (P : Policy Signer) {σ σ' : Snapshot Signer Tag}
    (hext : SnapshotExt σ σ') (a : Node Payload) :
    ∀ m ∈ trustSurface gate tagOf closureOk P σ' a, m ∈ trustSurface gate tagOf closureOk P σ a := by
  intro m hmem
  simp only [trustSurface, List.mem_filter] at hmem ⊢
  obtain ⟨hmemDC, hnc'⟩ := hmem
  refine ⟨hmemDC, ?_⟩
  by_cases hnc : classify gate tagOf closureOk P σ m = .closed
  · exact absurd (classify_closed_mono_snapshot gate tagOf closureOk P hext m hnc)
      (by simpa using hnc')
  · simp [hnc]

/-- Step lemma for the cardinality corollary below: filtering the SAME list
    by two Bool predicates related by a pointwise implication yields a
    `Sublist`, not just a `Subset` — the stronger fact `List.length_le` needs.
    A bare set-`Subset` would not bound the length here without a `Nodup`
    hypothesis on `depclosure a`, which this development never assumes (a
    shared dependency reached by two build paths duplicates in `depclosure`);
    `Sublist` sidesteps that because it tracks POSITION, not just membership,
    and filtering the one list by two related predicates preserves relative
    order on both sides by construction. -/
private theorem filter_sublist_of_pointwise_imp {α : Type} {l : List α} {p q : α → Bool}
    (himp : ∀ x ∈ l, p x = true → q x = true) :
    List.Sublist (l.filter p) (l.filter q) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      have ihx : ∀ y ∈ xs, p y = true → q y = true :=
        fun y hy hpy => himp y (List.mem_cons_of_mem x hy) hpy
      by_cases hpx : p x = true
      · have hqx : q x = true := himp x List.mem_cons_self hpx
        rw [List.filter_cons_of_pos hpx, List.filter_cons_of_pos hqx]
        exact List.Sublist.cons₂ x (ih ihx)
      · rw [List.filter_cons_of_neg hpx]
        by_cases hqx : q x = true
        · rw [List.filter_cons_of_pos hqx]
          exact List.Sublist.cons x (ih ihx)
        · rw [List.filter_cons_of_neg hqx]
          exact ih ihx

/-- Strengthens the two-orders table's "contracts" cell: under growth the
    surface shrinks to a `Sublist` of what it was, not merely a `Subset` —
    honest about `trustSurface` being a `List` that can carry duplicates (a
    node reachable by two build paths), not a `Finset`, where a bare `⊆`
    argument would not survive duplication. The table prints no length or
    cardinality; this and `trustSurface_length_anti_snapshot` below go
    strictly beyond what it states, rather than restating it. -/
theorem trustSurface_sublist_snapshot (gate : Payload → Bool) (tagOf : Payload → Tag)
    (closureOk : Payload → Bool) (P : Policy Signer) {σ σ' : Snapshot Signer Tag}
    (hext : SnapshotExt σ σ') (a : Node Payload) :
    List.Sublist (trustSurface gate tagOf closureOk P σ' a) (trustSurface gate tagOf closureOk P σ a) := by
  simp only [trustSurface]
  apply filter_sublist_of_pointwise_imp
  intro m hmem hp'
  have hmem' : m ∈ trustSurface gate tagOf closureOk P σ' a := by
    simp only [trustSurface, List.mem_filter]
    exact ⟨hmem, hp'⟩
  have hres := trustSurface_anti_snapshot gate tagOf closureOk P hext a m hmem'
  simp only [trustSurface, List.mem_filter] at hres
  exact hres.2

/-- A further strengthening of the two-orders table's "contracts" cell, read
    off `trustSurface_sublist_snapshot` via `List.Sublist.length_le`: the
    table states no length bound, only that the surface contracts. -/
theorem trustSurface_length_anti_snapshot (gate : Payload → Bool) (tagOf : Payload → Tag)
    (closureOk : Payload → Bool) (P : Policy Signer) {σ σ' : Snapshot Signer Tag}
    (hext : SnapshotExt σ σ') (a : Node Payload) :
    (trustSurface gate tagOf closureOk P σ' a).length ≤
      (trustSurface gate tagOf closureOk P σ a).length :=
  (trustSurface_sublist_snapshot gate tagOf closureOk P hext a).length_le

/-- **`distance_not_anti_snapshot`**: `distance` is **NOT** antitone in the
    evidence snapshot — the natural guess, by analogy with `trustSurface`
    and `Total` (both of which only shrink as `σ` grows,
    `trustSurface_anti_snapshot`/`trustSurface_length_anti_snapshot`), is
    FALSE for `distance`, and this is the refutation. `attestGap` is not a
    monotone filter of `σ` the way `¬ .closed` is: a member can gain an
    admitted vouch as `σ` grows and move OUT of `establishGap` (uncounted)
    INTO `attestGap` (counted), so `distance` can strictly INCREASE even
    though the surface it is drawn from never grows. Witness: a single
    non-seed node whose `gate` always passes and whose `closureOk` always
    fails. At `σ = []` it has no vouch — `established = false`, so it
    classifies `establishGap` and `distance = 0`. Growing to `σ' = [vouch
    1]` (`SnapshotExt [] σ'` holds vacuously) establishes it while
    `closureOk` still fails, so it classifies `attestGap` and `distance =
    1`. `distance σ' a ≤ distance σ a` fails: `1 ≤ 0` is false. -/
theorem distance_not_anti_snapshot :
    ∃ (P : Policy Unit) (σ σ' : Snapshot Unit Unit) (a : Node Unit),
      SnapshotExt σ σ' ∧
      distance (fun _ : Unit => true) (fun _ : Unit => ()) (fun _ : Unit => false) P σ a <
        distance (fun _ : Unit => true) (fun _ : Unit => ()) (fun _ : Unit => false) P σ' a := by
  have hdc : depclosure (Node.derived (Payload := Unit) 1 () []) = [Node.derived 1 () []] := by
    rw [depclosure]; simp
  refine ⟨⟨fun _ => true, fun _ => true⟩, [], [Evidence.vouch () 1 ()],
    Node.derived 1 () [], ?_, ?_⟩
  · intro e he; simp at he
  · have h0 :
        distance (fun _ : Unit => true) (fun _ : Unit => ()) (fun _ : Unit => false)
          ⟨fun _ => true, fun _ => true⟩ ([] : Snapshot Unit Unit) (Node.derived 1 () []) = 0 := by
      simp [distance, trustSurface, hdc, classify, established]
    have h1 :
        distance (fun _ : Unit => true) (fun _ : Unit => ()) (fun _ : Unit => false)
          ⟨fun _ => true, fun _ => true⟩ [Evidence.vouch () 1 ()] (Node.derived 1 () []) = 1 := by
      simp [distance, trustSurface, hdc, classify, established]
    rw [h0, h1]
    decide

/-- **`distance_le_trustSurface_length_anti_snapshot`**: what IS true in
    place of the false antitone claim above — `distance` at the grown
    snapshot is still bounded by the trust surface's length at the OLD one.
    `distance σ' a` is the length of an `attestGap` filter over
    `trustSurface σ' a` (`List.length_filter_le`), and `trustSurface σ' a`
    is no longer than `trustSurface σ a` (`trustSurface_length_anti_snapshot`
    — the genuinely antitone quantity, which `distance_not_anti_snapshot`
    shows `distance` itself is not). Chains the one antitone growth fact
    this file proves into the nearest true bound on `distance`. -/
theorem distance_le_trustSurface_length_anti_snapshot (gate : Payload → Bool) (tagOf : Payload → Tag)
    (closureOk : Payload → Bool) (P : Policy Signer) {σ σ' : Snapshot Signer Tag}
    (hext : SnapshotExt σ σ') (a : Node Payload) :
    distance gate tagOf closureOk P σ' a ≤ (trustSurface gate tagOf closureOk P σ a).length := by
  simp only [distance]
  exact Nat.le_trans (List.length_filter_le _ _)
    (trustSurface_length_anti_snapshot gate tagOf closureOk P hext a)

/-- **`trustSurface_strict_contraction_witness`**: a non-vacuity witness that
    `trustSurface_anti_snapshot`'s inclusion can be STRICT — growth need not
    merely fail to add a member back; it can remove one. Reuses
    `provenance_floor_interior_climbing`'s configuration: at `σ = []`
    nothing is established, so `classify` lands `establishGap` everywhere
    and neither closure member is filtered out of `trustSurface`
    (`= [root, child]`, length 2); growing to that witness's four-evidence
    `σ'` closes `child`, leaving `trustSurface = [root]`, length 1.
    `SnapshotExt [] σ'` holds vacuously. -/
theorem trustSurface_strict_contraction_witness :
    ∃ (P : Policy Unit) (σ σ' : Snapshot Unit Unit) (a : Node Bool),
      SnapshotExt σ σ' ∧
      (trustSurface (fun _ : Bool => true) (fun _ : Bool => ()) id P σ' a).length <
        (trustSurface (fun _ : Bool => true) (fun _ : Bool => ()) id P σ a).length := by
  have hlist :
      depclosure (Node.derived (Payload := Bool) 2 false [Node.derived 1 true []]) =
        [Node.derived 2 false [Node.derived 1 true []], Node.derived 1 true []] := by
    rw [depclosure]; simp [depclosure]
  refine ⟨⟨fun _ => true, fun _ => true⟩, [],
    [Evidence.vouch () 1 (), Evidence.corroboration () 1, Evidence.vouch () 2 (), Evidence.corroboration () 2],
    Node.derived 2 false [Node.derived 1 true []], ?_, ?_⟩
  · intro e he
    simp at he
  · have hσ' :
        trustSurface (fun _ : Bool => true) (fun _ : Bool => ()) id
          ⟨fun _ => true, fun _ => true⟩
          [Evidence.vouch () 1 (), Evidence.corroboration () 1, Evidence.vouch () 2 (), Evidence.corroboration () 2]
          (Node.derived 2 false [Node.derived 1 true []]) =
          [Node.derived 2 false [Node.derived 1 true []]] := by
      simp only [trustSurface, hlist]
      simp [classify, established, corroborated, Node.id]
    have hσ :
        trustSurface (fun _ : Bool => true) (fun _ : Bool => ()) id
          ⟨fun _ => true, fun _ => true⟩ ([] : Snapshot Unit Unit)
          (Node.derived 2 false [Node.derived 1 true []]) =
          [Node.derived 2 false [Node.derived 1 true []], Node.derived 1 true []] := by
      simp only [trustSurface, hlist]
      simp [classify, established]
    rw [hσ, hσ']
    decide

-- ===========================================================================
-- Distance at the floor — the node-wise `ProvenanceFloor` pins `distance`
-- to a plain count, and makes it antitone where it is not antitone in
-- general (X9)
-- ===========================================================================

/-- Step lemma: a non-seed `derived` node that is established and does not
    close is `attestGap` — the direct reading of `classify`'s cascade with
    `est` fixed `true`, so the only remaining branch-point is
    `closureOk ∧ corroborated ∧ recClosed`, which `hnc` rules out of the
    `.closed` side. Mirrors `Ceiling.Classify.declaration_alone_never_closes`'s
    unfolding, homed here (not in `Classify`) because X9's declared surface
    is `Accounting.lean` only. -/
private theorem attestGap_of_established_not_closed (gate : Payload → Bool) (tagOf : Payload → Tag)
    (closureOk : Payload → Bool) (P : Policy Signer) (σ : Snapshot Signer Tag)
    (i : Nat) (payload : Payload) (inputs : List (Node Payload))
    (hest : established gate tagOf P σ i payload = true)
    (hnc : classify gate tagOf closureOk P σ (Node.derived i payload inputs) ≠ .closed) :
    classify gate tagOf closureOk P σ (Node.derived i payload inputs) = .attestGap := by
  simp only [classify, hest, Bool.not_true, if_neg (by simp : ¬ ((false : Bool) = true))] at hnc ⊢
  by_cases hcascade :
      (closureOk payload && corroborated P σ (Node.derived i payload inputs) &&
        inputs.attach.all fun p => p.1.seed? ||
          decide (classify gate tagOf closureOk P σ p.1 = .closed)) = true
  · exact absurd (by simp [hcascade]) hnc
  · simp [hcascade]

/-- **`distance_eq_nonseed_surface_of_provenance_floor`**: at the floor,
    `distance` is exactly the count of non-seed members of the trust
    surface — the plain reading the abstract's "the number of parts that
    carry a vouch and have not yet closed" invites, made true by
    `ProvenanceFloor` rather than assumed. Every surface member is either
    a seed (`import`, never `attestGap`, `seeds_are_imports`) or, under the
    floor, established at its own `(id, payload)` and — being in the
    surface — not closed, hence `attestGap` by
    `attestGap_of_established_not_closed`. The two predicates `= .attestGap`
    and `= ¬seed` agree pointwise over the surface, so `List.filter_congr`
    gives the same list, not merely the same length. -/
theorem distance_eq_nonseed_surface_of_provenance_floor (gate : Payload → Bool) (tagOf : Payload → Tag)
    (closureOk : Payload → Bool) (P : Policy Signer) (σ : Snapshot Signer Tag) (a : Node Payload)
    (hCeil : ProvenanceFloor gate tagOf closureOk P σ a) :
    distance gate tagOf closureOk P σ a =
      ((trustSurface gate tagOf closureOk P σ a).filter fun m => !m.seed?).length := by
  simp only [distance]
  congr 1
  apply List.filter_congr
  intro m hmem
  simp only [trustSurface, List.mem_filter] at hmem
  obtain ⟨hmemDC, hnc⟩ := hmem
  by_cases hseed : m.seed? = true
  · have himport := seeds_are_imports gate tagOf closureOk P σ m hseed
    simp [himport, hseed]
  · have hnotSeed : m.seed? = false := by simpa using hseed
    obtain ⟨i, payload, inputs, heq, hest⟩ := hCeil m hmemDC hnotSeed
    subst heq
    have hnc' : classify gate tagOf closureOk P σ (Node.derived i payload inputs) ≠ .closed := by
      simpa using hnc
    have hatt := attestGap_of_established_not_closed gate tagOf closureOk P σ i payload inputs hest hnc'
    simp [hatt, hnotSeed]

/-- Step lemma: `distance` is the length of `depclosure a` filtered by
    `= .attestGap` directly, bypassing `trustSurface`'s own `≠ .closed`
    filter — sound because `attestGap` and `closed` are two distinct
    `Bucket` constructors, so `attestGap` already implies `≠ closed`
    unconditionally (`classify_exhaustive`'s case split), independent of any
    floor hypothesis. `List.filter_filter` collapses the two filters into
    one over the same source list, which is what the growth argument below
    needs a single `Sublist` step over. -/
private theorem distance_eq_depclosure_filter_attestGap (gate : Payload → Bool) (tagOf : Payload → Tag)
    (closureOk : Payload → Bool) (P : Policy Signer) (σ : Snapshot Signer Tag) (a : Node Payload) :
    distance gate tagOf closureOk P σ a =
      ((depclosure a).filter fun m => decide (classify gate tagOf closureOk P σ m = .attestGap)).length := by
  have hstep : ∀ m : Node Payload,
      (decide (classify gate tagOf closureOk P σ m = .attestGap) &&
        !decide (classify gate tagOf closureOk P σ m = .closed)) =
        decide (classify gate tagOf closureOk P σ m = .attestGap) := by
    intro m
    rcases classify_exhaustive gate tagOf closureOk P σ m with h | h | h | h <;> simp [h]
  simp only [distance, trustSurface, List.filter_filter, hstep]

/-- **`distance_anti_snapshot_of_provenance_floor`**: from the floor,
    growth only ever DECREASES `distance` — the antitone claim that fails
    in general (`distance_not_anti_snapshot`) becomes true once
    `ProvenanceFloor` holds at the starting snapshot `σ`.

    Route: `ProvenanceFloor` already puts every non-seed closure member's
    establishment in place at `σ`; `established` only grows
    (`established_mono_snapshot`), so no member can newly cross from
    `establishGap` into `attestGap` between `σ` and `σ'` — the mechanism
    `distance_not_anti_snapshot`'s counterexample exploits is unavailable
    once the floor is met. A member counted `attestGap` at `σ'` is
    therefore established already at `σ` (from the floor) and, since
    `classify`'s `.closed` verdict only ever grows forward
    (`classify_closed_mono_snapshot`), was already uncloseable at `σ` too —
    so it was `attestGap` at `σ` as well
    (`attestGap_of_established_not_closed`). Every member the later count
    holds, the earlier count already held: a pointwise implication over the
    fixed list `depclosure a`, which `filter_sublist_of_pointwise_imp` turns
    into a `Sublist`, hence a length bound
    (`distance_eq_depclosure_filter_attestGap` reduces both sides to that
    same shape first). This is a different proof route than
    `trustSurface_sublist_snapshot`'s (which tracks the surface, not the
    count), though both rest on the same two growth facts. -/
theorem distance_anti_snapshot_of_provenance_floor (gate : Payload → Bool) (tagOf : Payload → Tag)
    (closureOk : Payload → Bool) (P : Policy Signer) {σ σ' : Snapshot Signer Tag}
    (hext : SnapshotExt σ σ') (a : Node Payload)
    (hCeil : ProvenanceFloor gate tagOf closureOk P σ a) :
    distance gate tagOf closureOk P σ' a ≤ distance gate tagOf closureOk P σ a := by
  rw [distance_eq_depclosure_filter_attestGap, distance_eq_depclosure_filter_attestGap]
  apply List.Sublist.length_le
  apply filter_sublist_of_pointwise_imp
  intro m hmem hp
  have hattσ' : classify gate tagOf closureOk P σ' m = .attestGap := by simpa using hp
  have hnotSeed : m.seed? = false := by
    by_cases hseed : m.seed? = true
    · exfalso
      have himport := seeds_are_imports gate tagOf closureOk P σ' m hseed
      rw [himport] at hattσ'
      exact absurd hattσ' (by decide)
    · simpa using hseed
  obtain ⟨i, payload, inputs, heq, hest⟩ := hCeil m hmem hnotSeed
  subst heq
  have hnc' : classify gate tagOf closureOk P σ' (Node.derived i payload inputs) ≠ .closed := by
    rw [hattσ']; decide
  have hnc : classify gate tagOf closureOk P σ (Node.derived i payload inputs) ≠ .closed :=
    fun hclosed => hnc' (classify_closed_mono_snapshot gate tagOf closureOk P hext _ hclosed)
  have hatt := attestGap_of_established_not_closed gate tagOf closureOk P σ i payload inputs hest hnc
  simp [hatt]

-- ===========================================================================
-- The surface partition: seeds, vouched, anonymous
-- ===========================================================================

/-! The trust surface splits three ways by `classify`'s own cascade, giving the
paper's three named parts of the residue and its two boundary marks as
equations over them: seeds (`.import`), vouched-not-yet-closed
(`.attestGap`), and anonymous (`.establishGap`). The provenance floor is the
statement that the anonymous part is empty; the total ceiling is the
statement that the surface holds nothing but seeds; the distance to the
ceiling is the size of the vouched part. -/

/-- The surface's seed part: every trust-surface member `classify` puts in
    `.import` — genesis seeds and any other build-recordless (`ground`)
    member alike, since `.ground` classifies `.import` unconditionally
    (`ground_forced_import`), not only when it is flagged a seed. -/
def surfaceSeeds (gate : Payload → Bool) (tagOf : Payload → Tag) (closureOk : Payload → Bool)
    (P : Policy Signer) (σ : Snapshot Signer Tag) (a : Node Payload) : List (Node Payload) :=
  (trustSurface gate tagOf closureOk P σ a).filter fun m =>
    decide (classify gate tagOf closureOk P σ m = .import)

/-- The surface's vouched-not-yet-closed part: every trust-surface member
    `classify` puts in `.attestGap` — established but the closure-mode
    conjunction still fails. This is exactly `distance`'s own filter
    (`distance_eq_length_vouched`). -/
def surfaceVouched (gate : Payload → Bool) (tagOf : Payload → Tag) (closureOk : Payload → Bool)
    (P : Policy Signer) (σ : Snapshot Signer Tag) (a : Node Payload) : List (Node Payload) :=
  (trustSurface gate tagOf closureOk P σ a).filter fun m =>
    decide (classify gate tagOf closureOk P σ m = .attestGap)

/-- The surface's anonymous part: every trust-surface member `classify` puts
    in `.establishGap` — not established at all. Empty exactly when the
    provenance floor holds (`provenanceFloor_implies_no_anonymous`; the
    converse fails, `no_anonymous_not_sufficient_for_provenanceFloor`). -/
def surfaceAnonymous (gate : Payload → Bool) (tagOf : Payload → Tag) (closureOk : Payload → Bool)
    (P : Policy Signer) (σ : Snapshot Signer Tag) (a : Node Payload) : List (Node Payload) :=
  (trustSurface gate tagOf closureOk P σ a).filter fun m =>
    decide (classify gate tagOf closureOk P σ m = .establishGap)

/-- Step lemma: a list none of whose members classify `.closed` splits by
    length into its import/attestGap/establishGap parts — `classify`'s own
    exhaustiveness (`classify_exhaustive`) rules out any fourth part once
    `.closed` is excluded, so the three filters are exhaustive and pairwise
    exclusive over `l` by construction (`Bucket`'s constructors are
    pairwise distinct). Proved by induction on `l`, tracking which of the
    three filters the leading element falls into at each step. -/
private theorem length_eq_split_three (gate : Payload → Bool) (tagOf : Payload → Tag)
    (closureOk : Payload → Bool) (P : Policy Signer) (σ : Snapshot Signer Tag) :
    ∀ (l : List (Node Payload)), (∀ m ∈ l, classify gate tagOf closureOk P σ m ≠ .closed) →
      l.length =
        (l.filter fun m => decide (classify gate tagOf closureOk P σ m = .import)).length +
        (l.filter fun m => decide (classify gate tagOf closureOk P σ m = .attestGap)).length +
        (l.filter fun m => decide (classify gate tagOf closureOk P σ m = .establishGap)).length
  | [], _ => by simp
  | m :: l, hnc => by
      have hncl : ∀ x ∈ l, classify gate tagOf closureOk P σ x ≠ .closed :=
        fun x hx => hnc x (List.mem_cons_of_mem m hx)
      have ihh := length_eq_split_three gate tagOf closureOk P σ l hncl
      have hncm := hnc m List.mem_cons_self
      rcases classify_exhaustive gate tagOf closureOk P σ m with h | h | h | h
      · simp only [List.filter_cons, List.length_cons, h]; simp; omega
      · simp only [List.filter_cons, List.length_cons, h]; simp; omega
      · simp only [List.filter_cons, List.length_cons, h]; simp; omega
      · exact absurd h hncm

/-- Step lemma: the same split as `length_eq_split_three`, as a `Perm` rather
    than just a length count — the leading element either stays at the front of its own
    part (`.import`) or moves into the middle of a two-way split via
    `List.perm_cons_append_cons` (`.attestGap`, `.establishGap`). -/
private theorem split_three_perm (gate : Payload → Bool) (tagOf : Payload → Tag)
    (closureOk : Payload → Bool) (P : Policy Signer) (σ : Snapshot Signer Tag) :
    ∀ (l : List (Node Payload)), (∀ m ∈ l, classify gate tagOf closureOk P σ m ≠ .closed) →
      List.Perm l ((l.filter fun x => decide (classify gate tagOf closureOk P σ x = .import)) ++
          (l.filter fun x => decide (classify gate tagOf closureOk P σ x = .attestGap)) ++
          (l.filter fun x => decide (classify gate tagOf closureOk P σ x = .establishGap)))
  | [], _ => by simp
  | m :: l, hnc => by
      have hncl : ∀ x ∈ l, classify gate tagOf closureOk P σ x ≠ .closed :=
        fun x hx => hnc x (List.mem_cons_of_mem m hx)
      have ihh := split_three_perm gate tagOf closureOk P σ l hncl
      have hncm := hnc m List.mem_cons_self
      -- classify_exhaustive's disjunction order: import, establishGap, attestGap, closed
      rcases classify_exhaustive gate tagOf closureOk P σ m with h | h | h | h
      · have h1 : (m :: l).filter (fun x => decide (classify gate tagOf closureOk P σ x = Bucket.import))
            = m :: l.filter (fun x => decide (classify gate tagOf closureOk P σ x = Bucket.import)) := by
          simp [h]
        have h2 : (m :: l).filter (fun x => decide (classify gate tagOf closureOk P σ x = Bucket.attestGap))
            = l.filter (fun x => decide (classify gate tagOf closureOk P σ x = Bucket.attestGap)) := by
          simp [h]
        have h3 : (m :: l).filter (fun x => decide (classify gate tagOf closureOk P σ x = Bucket.establishGap))
            = l.filter (fun x => decide (classify gate tagOf closureOk P σ x = Bucket.establishGap)) := by
          simp [h]
        rw [h1, h2, h3]
        exact ihh.cons m
      · have h1 : (m :: l).filter (fun x => decide (classify gate tagOf closureOk P σ x = Bucket.import))
            = l.filter (fun x => decide (classify gate tagOf closureOk P σ x = Bucket.import)) := by
          simp [h]
        have h2 : (m :: l).filter (fun x => decide (classify gate tagOf closureOk P σ x = Bucket.attestGap))
            = l.filter (fun x => decide (classify gate tagOf closureOk P σ x = Bucket.attestGap)) := by
          simp [h]
        have h3 : (m :: l).filter (fun x => decide (classify gate tagOf closureOk P σ x = Bucket.establishGap))
            = m :: l.filter (fun x => decide (classify gate tagOf closureOk P σ x = Bucket.establishGap)) := by
          simp [h]
        rw [h1, h2, h3]
        exact List.perm_cons_append_cons m ihh
      · have h1 : (m :: l).filter (fun x => decide (classify gate tagOf closureOk P σ x = Bucket.import))
            = l.filter (fun x => decide (classify gate tagOf closureOk P σ x = Bucket.import)) := by
          simp [h]
        have h2 : (m :: l).filter (fun x => decide (classify gate tagOf closureOk P σ x = Bucket.attestGap))
            = m :: l.filter (fun x => decide (classify gate tagOf closureOk P σ x = Bucket.attestGap)) := by
          simp [h]
        have h3 : (m :: l).filter (fun x => decide (classify gate tagOf closureOk P σ x = Bucket.establishGap))
            = l.filter (fun x => decide (classify gate tagOf closureOk P σ x = Bucket.establishGap)) := by
          simp [h]
        rw [h1, h2, h3,
          List.append_assoc
            (l.filter (fun x => decide (classify gate tagOf closureOk P σ x = Bucket.import)))
            (m :: l.filter (fun x => decide (classify gate tagOf closureOk P σ x = Bucket.attestGap)))
            (l.filter (fun x => decide (classify gate tagOf closureOk P σ x = Bucket.establishGap)))]
        have ihh' : l.Perm
            (l.filter (fun x => decide (classify gate tagOf closureOk P σ x = Bucket.import)) ++
              (l.filter (fun x => decide (classify gate tagOf closureOk P σ x = Bucket.attestGap)) ++
                l.filter (fun x => decide (classify gate tagOf closureOk P σ x = Bucket.establishGap)))) := by
          rw [← List.append_assoc]; exact ihh
        exact List.perm_cons_append_cons m ihh'
      · exact absurd h hncm

/-- The surface's cover half: every trust-surface member falls into one of
    the three named parts — the case split `classify_exhaustive` gives once
    `.closed` is excluded by `trustSurface`'s own filter. -/
theorem trustSurface_partition_cover (gate : Payload → Bool) (tagOf : Payload → Tag)
    (closureOk : Payload → Bool) (P : Policy Signer) (σ : Snapshot Signer Tag) (a : Node Payload)
    (m : Node Payload) (hmem : m ∈ trustSurface gate tagOf closureOk P σ a) :
    m ∈ surfaceSeeds gate tagOf closureOk P σ a ∨
    m ∈ surfaceVouched gate tagOf closureOk P σ a ∨
    m ∈ surfaceAnonymous gate tagOf closureOk P σ a := by
  simp only [trustSurface, List.mem_filter] at hmem
  obtain ⟨hmemDC, hnc⟩ := hmem
  rcases classify_exhaustive gate tagOf closureOk P σ m with h | h | h | h
  · left; simp [surfaceSeeds, trustSurface, List.mem_filter, hmemDC, h]
  · right; right; simp [surfaceAnonymous, trustSurface, List.mem_filter, hmemDC, h]
  · right; left; simp [surfaceVouched, trustSurface, List.mem_filter, hmemDC, h]
  · exact absurd h (by simpa using hnc)

/-- The surface's disjointness half, pairwise over the three named parts —
    `Bucket`'s constructors are pairwise distinct, so no member's `classify`
    can match two of the three filters at once. -/
theorem trustSurface_partition_disjoint_seeds_vouched (gate : Payload → Bool) (tagOf : Payload → Tag)
    (closureOk : Payload → Bool) (P : Policy Signer) (σ : Snapshot Signer Tag) (a : Node Payload)
    (m : Node Payload) (h1 : m ∈ surfaceSeeds gate tagOf closureOk P σ a)
    (h2 : m ∈ surfaceVouched gate tagOf closureOk P σ a) : False := by
  simp only [surfaceSeeds, surfaceVouched, List.mem_filter, decide_eq_true_eq] at h1 h2
  rw [h1.2] at h2
  exact absurd h2.2 (by decide)

theorem trustSurface_partition_disjoint_seeds_anonymous (gate : Payload → Bool) (tagOf : Payload → Tag)
    (closureOk : Payload → Bool) (P : Policy Signer) (σ : Snapshot Signer Tag) (a : Node Payload)
    (m : Node Payload) (h1 : m ∈ surfaceSeeds gate tagOf closureOk P σ a)
    (h2 : m ∈ surfaceAnonymous gate tagOf closureOk P σ a) : False := by
  simp only [surfaceSeeds, surfaceAnonymous, List.mem_filter, decide_eq_true_eq] at h1 h2
  rw [h1.2] at h2
  exact absurd h2.2 (by decide)

theorem trustSurface_partition_disjoint_vouched_anonymous (gate : Payload → Bool) (tagOf : Payload → Tag)
    (closureOk : Payload → Bool) (P : Policy Signer) (σ : Snapshot Signer Tag) (a : Node Payload)
    (m : Node Payload) (h1 : m ∈ surfaceVouched gate tagOf closureOk P σ a)
    (h2 : m ∈ surfaceAnonymous gate tagOf closureOk P σ a) : False := by
  simp only [surfaceVouched, surfaceAnonymous, List.mem_filter, decide_eq_true_eq] at h1 h2
  rw [h1.2] at h2
  exact absurd h2.2 (by decide)

/-- The length identity the figure draws: the surface's size is the sum of
    its three named parts' sizes. -/
theorem trustSurface_partition_length (gate : Payload → Bool) (tagOf : Payload → Tag)
    (closureOk : Payload → Bool) (P : Policy Signer) (σ : Snapshot Signer Tag) (a : Node Payload) :
    (trustSurface gate tagOf closureOk P σ a).length =
      (surfaceSeeds gate tagOf closureOk P σ a).length +
      (surfaceVouched gate tagOf closureOk P σ a).length +
      (surfaceAnonymous gate tagOf closureOk P σ a).length := by
  unfold surfaceSeeds surfaceVouched surfaceAnonymous
  apply length_eq_split_three
  intro m hmem
  simp only [trustSurface, List.mem_filter] at hmem
  simpa using hmem.2

/-- The same partition as a `Perm`, not just a length count — the surface is
    a rearrangement of its three named parts concatenated. -/
theorem trustSurface_partition_perm (gate : Payload → Bool) (tagOf : Payload → Tag)
    (closureOk : Payload → Bool) (P : Policy Signer) (σ : Snapshot Signer Tag) (a : Node Payload) :
    List.Perm (trustSurface gate tagOf closureOk P σ a)
      (surfaceSeeds gate tagOf closureOk P σ a ++ surfaceVouched gate tagOf closureOk P σ a ++
        surfaceAnonymous gate tagOf closureOk P σ a) := by
  unfold surfaceSeeds surfaceVouched surfaceAnonymous
  apply split_three_perm
  intro m hmem
  simp only [trustSurface, List.mem_filter] at hmem
  simpa using hmem.2

/-- **`trustSurface_partition`**: the surface is partitioned by its three
    named parts — every member falls into exactly one (cover and pairwise
    disjointness) and the sizes add up (the length identity the figure
    draws), bundling `trustSurface_partition_cover`, the three
    `trustSurface_partition_disjoint_*` lemmas, and
    `trustSurface_partition_length`. -/
theorem trustSurface_partition (gate : Payload → Bool) (tagOf : Payload → Tag)
    (closureOk : Payload → Bool) (P : Policy Signer) (σ : Snapshot Signer Tag) (a : Node Payload) :
    (∀ m ∈ trustSurface gate tagOf closureOk P σ a,
        m ∈ surfaceSeeds gate tagOf closureOk P σ a ∨
        m ∈ surfaceVouched gate tagOf closureOk P σ a ∨
        m ∈ surfaceAnonymous gate tagOf closureOk P σ a) ∧
    ((∀ m, m ∈ surfaceSeeds gate tagOf closureOk P σ a → m ∉ surfaceVouched gate tagOf closureOk P σ a) ∧
     (∀ m, m ∈ surfaceSeeds gate tagOf closureOk P σ a → m ∉ surfaceAnonymous gate tagOf closureOk P σ a) ∧
     (∀ m, m ∈ surfaceVouched gate tagOf closureOk P σ a → m ∉ surfaceAnonymous gate tagOf closureOk P σ a)) ∧
    (trustSurface gate tagOf closureOk P σ a).length =
      (surfaceSeeds gate tagOf closureOk P σ a).length +
      (surfaceVouched gate tagOf closureOk P σ a).length +
      (surfaceAnonymous gate tagOf closureOk P σ a).length :=
  ⟨fun m hmem => trustSurface_partition_cover gate tagOf closureOk P σ a m hmem,
    ⟨fun m h1 h2 => trustSurface_partition_disjoint_seeds_vouched gate tagOf closureOk P σ a m h1 h2,
     fun m h1 h2 => trustSurface_partition_disjoint_seeds_anonymous gate tagOf closureOk P σ a m h1 h2,
     fun m h1 h2 => trustSurface_partition_disjoint_vouched_anonymous gate tagOf closureOk P σ a m h1 h2⟩,
    trustSurface_partition_length gate tagOf closureOk P σ a⟩

/-- **`distance_eq_length_vouched`**: the distance to the ceiling is exactly
    the size of the vouched-not-yet-closed part — `distance` and
    `surfaceVouched` filter the same predicate over the same list, so this
    holds by definition. Lets the paper cite `|V|` directly. -/
theorem distance_eq_length_vouched (gate : Payload → Bool) (tagOf : Payload → Tag)
    (closureOk : Payload → Bool) (P : Policy Signer) (σ : Snapshot Signer Tag) (a : Node Payload) :
    distance gate tagOf closureOk P σ a = (surfaceVouched gate tagOf closureOk P σ a).length := rfl

/-- Step lemma: a `derived` node's `classify` verdict `.establishGap` forces
    its own establishment false — the cascade only reaches `.establishGap`
    through the `!est` branch. Mirrors `attestGap_of_established_not_closed`'s
    unfolding, on the opposite branch of the same `if`. -/
private theorem establishGap_forces_unestablished (gate : Payload → Bool) (tagOf : Payload → Tag)
    (closureOk : Payload → Bool) (P : Policy Signer) (σ : Snapshot Signer Tag)
    (i : Nat) (payload : Payload) (inputs : List (Node Payload))
    (h : classify gate tagOf closureOk P σ (Node.derived i payload inputs) = .establishGap) :
    established gate tagOf P σ i payload = false := by
  by_cases hest : established gate tagOf P σ i payload = true
  · simp only [classify, hest, Bool.not_true, if_neg (by simp : ¬ ((false : Bool) = true))] at h
    by_cases hcascade :
        (closureOk payload && corroborated P σ (Node.derived i payload inputs) &&
          inputs.attach.all fun p => p.1.seed? ||
            decide (classify gate tagOf closureOk P σ p.1 = .closed)) = true
    · simp [hcascade] at h
    · simp [hcascade] at h
  · simpa using hest

/-- **`provenanceFloor_implies_no_anonymous`**: the provenance-floor-to-empty
    direction of the mark. Every non-seed member of `a`'s closure is
    `ProvenanceFloor`-established at its own `(id, payload)`; a `ground`
    member always classifies `.import` (`ground_forced_import`), never
    `.establishGap`, and a `derived` member that is established can never
    classify `.establishGap` either (`establishGap_forces_unestablished`'s
    contrapositive). So no surface member can land in the anonymous part. -/
theorem provenanceFloor_implies_no_anonymous (gate : Payload → Bool) (tagOf : Payload → Tag)
    (closureOk : Payload → Bool) (P : Policy Signer) (σ : Snapshot Signer Tag) (a : Node Payload)
    (hpf : ProvenanceFloor gate tagOf closureOk P σ a) :
    surfaceAnonymous gate tagOf closureOk P σ a = [] := by
  simp only [surfaceAnonymous, List.filter_eq_nil_iff]
  intro m hmem
  simp only [decide_eq_true_eq]
  intro heg
  have hmemDC : m ∈ depclosure a := by
    simp only [trustSurface, List.mem_filter] at hmem; exact hmem.1
  cases m with
  | ground i s =>
      have himp := ground_forced_import gate tagOf closureOk P σ i s
      rw [himp] at heg
      exact absurd heg (by decide)
  | derived i payload inputs =>
      have hnotseed : (Node.derived i payload inputs : Node Payload).seed? = false := rfl
      obtain ⟨i', payload', inputs', heq, hest⟩ := hpf _ hmemDC hnotseed
      injection heq with hi hp hinp
      subst hi
      subst hp
      have hestf := establishGap_forces_unestablished gate tagOf closureOk P σ i payload inputs heg
      rw [hestf] at hest
      exact absurd hest (by decide)

/-- **`no_anonymous_not_sufficient_for_provenanceFloor`**: the converse of
    `provenanceFloor_implies_no_anonymous` FAILS — the provenance-floor mark
    is a one-directional implication, not an iff, under these definitions. A
    non-seed `ground` member (no build record, `isSeed = false`) always
    classifies `.import`, so it is never counted anonymous — yet
    `ProvenanceFloor` demands the `.derived` existential of every non-seed
    closure member, which such a member can never supply
    (`ProvenanceFloor`'s own docstring anticipates exactly this gap). The
    single-node closure `Node.ground 1 false` witnesses both halves at
    once. -/
theorem no_anonymous_not_sufficient_for_provenanceFloor :
    ∃ (P : Policy Unit) (σ : Snapshot Unit Unit) (a : Node Bool),
      surfaceAnonymous (fun p : Bool => p) (fun _ : Bool => ()) (fun _ : Bool => true) P σ a = [] ∧
      ¬ ProvenanceFloor (fun p : Bool => p) (fun _ : Bool => ()) (fun _ : Bool => true) P σ a := by
  refine ⟨⟨fun _ => true, fun _ => true⟩, [], Node.ground 1 false, ?_, ?_⟩
  · have hdc : depclosure (Node.ground (Payload := Bool) 1 false) = [Node.ground 1 false] := by
      rw [depclosure]
    have himp : classify (fun p : Bool => p) (fun _ : Bool => ()) (fun _ : Bool => true)
        (⟨fun _ => true, fun _ => true⟩ : Policy Unit) ([] : Snapshot Unit Unit)
        (Node.ground (Payload := Bool) 1 false) = .import := by
      simp [classify]
    simp [surfaceAnonymous, trustSurface, hdc, himp]
  · intro hpf
    have hmem : (Node.ground (Payload := Bool) 1 false) ∈
        depclosure (Node.ground (Payload := Bool) 1 false) := by
      rw [depclosure]; simp
    have hnotseed : (Node.ground (Payload := Bool) 1 false).seed? = false := rfl
    obtain ⟨i, payload, inputs, heq, _⟩ := hpf _ hmem hnotseed
    injection heq

/-- **`total_implies_surface_eq_seeds`**: the total-ceiling-to-seeds-only
    direction of the mark. `Total` puts every surface member's `seed?` true,
    and `seeds_are_imports` then puts every one of them in `.import`, so the
    `.import` filter (`surfaceSeeds`) keeps the surface unchanged. -/
theorem total_implies_surface_eq_seeds (gate : Payload → Bool) (tagOf : Payload → Tag)
    (closureOk : Payload → Bool) (P : Policy Signer) (σ : Snapshot Signer Tag) (a : Node Payload)
    (hTotal : Total gate tagOf closureOk P σ a) :
    trustSurface gate tagOf closureOk P σ a = surfaceSeeds gate tagOf closureOk P σ a := by
  unfold surfaceSeeds
  refine (List.filter_eq_self.mpr ?_).symm
  intro m hmem
  have hseed := hTotal m hmem
  have himp := seeds_are_imports gate tagOf closureOk P σ m hseed
  simpa using himp

/-- **`surface_eq_seeds_not_sufficient_for_total`**: the converse of
    `total_implies_surface_eq_seeds` FAILS — this mark is a one-directional
    implication too, and the same witness refutes it: a non-seed
    `ground` member classifies `.import` (so the surface already equals its
    own `.import` filter) without ever satisfying `Total`'s `seed? = true`
    demand. -/
theorem surface_eq_seeds_not_sufficient_for_total :
    ∃ (P : Policy Unit) (σ : Snapshot Unit Unit) (a : Node Bool),
      trustSurface (fun p : Bool => p) (fun _ : Bool => ()) (fun _ : Bool => true) P σ a =
        surfaceSeeds (fun p : Bool => p) (fun _ : Bool => ()) (fun _ : Bool => true) P σ a ∧
      ¬ Total (fun p : Bool => p) (fun _ : Bool => ()) (fun _ : Bool => true) P σ a := by
  refine ⟨⟨fun _ => true, fun _ => true⟩, [], Node.ground 1 false, ?_, ?_⟩
  · have hdc : depclosure (Node.ground (Payload := Bool) 1 false) = [Node.ground 1 false] := by
      rw [depclosure]
    have himp : classify (fun p : Bool => p) (fun _ : Bool => ()) (fun _ : Bool => true)
        (⟨fun _ => true, fun _ => true⟩ : Policy Unit) ([] : Snapshot Unit Unit)
        (Node.ground (Payload := Bool) 1 false) = .import := by
      simp [classify]
    simp [surfaceSeeds, trustSurface, hdc, himp]
  · intro hTotal
    have hdc : depclosure (Node.ground (Payload := Bool) 1 false) = [Node.ground 1 false] := by
      rw [depclosure]
    have himp : classify (fun p : Bool => p) (fun _ : Bool => ()) (fun _ : Bool => true)
        (⟨fun _ => true, fun _ => true⟩ : Policy Unit) ([] : Snapshot Unit Unit)
        (Node.ground (Payload := Bool) 1 false) = .import := by
      simp [classify]
    have hmem : (Node.ground (Payload := Bool) 1 false) ∈
        trustSurface (fun p : Bool => p) (fun _ : Bool => ()) (fun _ : Bool => true)
          (⟨fun _ => true, fun _ => true⟩ : Policy Unit) ([] : Snapshot Unit Unit)
          (Node.ground (Payload := Bool) 1 false) := by
      simp [trustSurface, hdc, himp]
    have := hTotal _ hmem
    simp [Node.seed?] at this

/-- **`total_implies_no_vouched_no_anonymous`**: the total-ceiling-to-empty
    corollary. `Total` forces every surface member's `classify` to `.import`
    (as in `total_implies_surface_eq_seeds`), so neither the vouched nor the
    anonymous filter keeps anything. -/
theorem total_implies_no_vouched_no_anonymous (gate : Payload → Bool) (tagOf : Payload → Tag)
    (closureOk : Payload → Bool) (P : Policy Signer) (σ : Snapshot Signer Tag) (a : Node Payload)
    (hTotal : Total gate tagOf closureOk P σ a) :
    surfaceVouched gate tagOf closureOk P σ a = [] ∧ surfaceAnonymous gate tagOf closureOk P σ a = [] := by
  constructor
  · simp only [surfaceVouched, List.filter_eq_nil_iff]
    intro m hmem
    have hseed := hTotal m hmem
    have himp := seeds_are_imports gate tagOf closureOk P σ m hseed
    simp [himp]
  · simp only [surfaceAnonymous, List.filter_eq_nil_iff]
    intro m hmem
    have hseed := hTotal m hmem
    have himp := seeds_are_imports gate tagOf closureOk P σ m hseed
    simp [himp]

/-- **`no_vouched_no_anonymous_not_sufficient_for_total`**: the converse of
    `total_implies_no_vouched_no_anonymous` FAILS too, same root cause and
    same witness: `V = [] ∧ A = []` only forces every surface member to
    classify `.import`, and a non-seed `ground` member meets that without
    ever satisfying `Total`. -/
theorem no_vouched_no_anonymous_not_sufficient_for_total :
    ∃ (P : Policy Unit) (σ : Snapshot Unit Unit) (a : Node Bool),
      surfaceVouched (fun p : Bool => p) (fun _ : Bool => ()) (fun _ : Bool => true) P σ a = [] ∧
      surfaceAnonymous (fun p : Bool => p) (fun _ : Bool => ()) (fun _ : Bool => true) P σ a = [] ∧
      ¬ Total (fun p : Bool => p) (fun _ : Bool => ()) (fun _ : Bool => true) P σ a := by
  refine ⟨⟨fun _ => true, fun _ => true⟩, [], Node.ground 1 false, ?_, ?_, ?_⟩
  · have hdc : depclosure (Node.ground (Payload := Bool) 1 false) = [Node.ground 1 false] := by
      rw [depclosure]
    have himp : classify (fun p : Bool => p) (fun _ : Bool => ()) (fun _ : Bool => true)
        (⟨fun _ => true, fun _ => true⟩ : Policy Unit) ([] : Snapshot Unit Unit)
        (Node.ground (Payload := Bool) 1 false) = .import := by
      simp [classify]
    simp [surfaceVouched, trustSurface, hdc, himp]
  · have hdc : depclosure (Node.ground (Payload := Bool) 1 false) = [Node.ground 1 false] := by
      rw [depclosure]
    have himp : classify (fun p : Bool => p) (fun _ : Bool => ()) (fun _ : Bool => true)
        (⟨fun _ => true, fun _ => true⟩ : Policy Unit) ([] : Snapshot Unit Unit)
        (Node.ground (Payload := Bool) 1 false) = .import := by
      simp [classify]
    simp [surfaceAnonymous, trustSurface, hdc, himp]
  · intro hTotal
    have hdc : depclosure (Node.ground (Payload := Bool) 1 false) = [Node.ground 1 false] := by
      rw [depclosure]
    have himp : classify (fun p : Bool => p) (fun _ : Bool => ()) (fun _ : Bool => true)
        (⟨fun _ => true, fun _ => true⟩ : Policy Unit) ([] : Snapshot Unit Unit)
        (Node.ground (Payload := Bool) 1 false) = .import := by
      simp [classify]
    have hmem : (Node.ground (Payload := Bool) 1 false) ∈
        trustSurface (fun p : Bool => p) (fun _ : Bool => ()) (fun _ : Bool => true)
          (⟨fun _ => true, fun _ => true⟩ : Policy Unit) ([] : Snapshot Unit Unit)
          (Node.ground (Payload := Bool) 1 false) := by
      simp [trustSurface, hdc, himp]
    have := hTotal _ hmem
    simp [Node.seed?] at this

end Ceiling
