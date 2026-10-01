import Evidence.Claim
import Evidence.Distinct

/-!
# Evidence — Accounting: the open surface, the assumption basis, and `Total`

`classify` judges one part; an artifact is its whole dependency closure. This
module reads the per-part verdicts over a closure, stated over the abstract
`Payload`/`wellFormed`/`labelOf`/`closureOk` parametrization rather than any
domain's own field list.

* `openSurface`, the parts not closed, and `basis`, the admitted evidence the
  closed and established parts rest on;
* `Total`, the open surface holding nothing but seeds, which is every
  non-seed part closed (`total_iff_every_nonseed_closed`);
* `ProvenanceThreshold`, every non-seed part established, which `Total`
  implies and does not follow from (`total_subset_provenance_threshold`,
  `provenance_threshold_not_total`);
* `distance`, the number of distinct parts established and not yet closed.

At `Total` every non-seed part carries both evidence species in the basis,
each naming that part (`total_carries_both_species`). As the evidence record
grows, each of these moves the one way closure's monotonicity
(`closedClaim_monotone`) sends it, except the distance, which can rise until
the threshold is met.
-/

namespace Evidence

open Factoring (Incl inclGrowth Monotone)

variable {Payload Label Signer : Type} [DecidableEq Label]

/-- **The open surface of `a`**: the closure minus its `closed` members —
    every node that classifies into one of the three buckets other than
    `closed`. -/
def openSurface (wellFormed : Payload → Bool) (labelOf : Payload → Label) (closureOk : Payload → Bool)
    (P : Policy Signer) (σ : EvidenceRecord Signer Label) (a : Node Payload) :
    List (Node Payload) :=
  (depclosure a).filter fun m => !decide (classify wellFormed labelOf closureOk P σ m = .closed)

/-- **The assumption basis `B(a)`**: the policy-admitted evidence the walk's
    closed and established verdicts rest on — a counted corroboration for each
    `closed` member of `depclosure a`, and a counted vouch for each
    established member of `depclosure a`. (The genesis-seed identities
    themselves are a set of *nodes*, not evidence — read directly off
    `depclosure a` filtered by `Node.seed?`, not folded into this list.) -/
def basis (wellFormed : Payload → Bool) (labelOf : Payload → Label) (closureOk : Payload → Bool)
    (P : Policy Signer) (σ : EvidenceRecord Signer Label) (a : Node Payload) :
    EvidenceRecord Signer Label :=
  σ.filter fun e => match e with
    | .corroboration s t =>
        P.admittedCorroborator s &&
          (depclosure a).any fun m =>
            decide (m.id = t) && decide (classify wellFormed labelOf closureOk P σ m = .closed)
    | .vouch s t label =>
        P.admittedVoucher s &&
          (depclosure a).any fun m =>
            decide (m.id = t) &&
              match m with
              | .derived _ payload _ =>
                  decide (label = labelOf payload) && established wellFormed labelOf P σ m.id payload
              | .ground .. => false

-- ===========================================================================
-- Closure monotonicity — the assumption basis grows as the closure does
-- ===========================================================================

/-- **`depclosure_mono`**: dependency closure is monotone in closure membership —
    if `c` sits anywhere in `d`'s closure, everything in `c`'s own closure sits in
    `d`'s too. Consumed by `basis_mono_closure` below, "an artifact's basis
    contains its inputs' bases": every downstream node's closure content is
    already accounted for in the node depending on it.
    Proved by induction on `d`, mirroring `depclosure`'s own well-founded recursion
    (`depclosure.induct`): at `d`'s own root the containment is reflexivity;
    through an input `q`, `c`'s membership in `depclosure d` places it inside
    `depclosure q.1` (the induction hypothesis at that strictly smaller input),
    and `depclosure q.1` is itself one summand of `depclosure d`'s `flatMap`.
    Homed here rather than in `Node.lean`, next to the `basis_mono_closure` that
    consumes it — the same homing choice `vouched_of_established_not_closed`
    makes further below. -/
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

/-- **`basis_mono_closure`**: the assumption basis is monotone in closure
    membership — an artifact's basis contains its inputs' bases. For
    `c ∈ depclosure d` (so `c` sits anywhere among `d`'s dependencies, `d` itself
    included), every evidence `basis … c` counts is also counted in `basis … d`.
    `basis`'s two clauses only ever ask whether SOME member of
    `(depclosure a).any …` matches, never which node `a` itself is, so
    widening the search list along `depclosure_mono` (`c`'s closure ⊆ `d`'s)
    is the entire argument, the same for each evidence species. -/
theorem basis_mono_closure (wellFormed : Payload → Bool) (labelOf : Payload → Label)
    (closureOk : Payload → Bool) (P : Policy Signer) (σ : EvidenceRecord Signer Label)
    {c d : Node Payload} (hc : c ∈ depclosure d) :
    ∀ e ∈ basis wellFormed labelOf closureOk P σ c, e ∈ basis wellFormed labelOf closureOk P σ d := by
  intro e he
  simp only [basis, List.mem_filter] at he ⊢
  obtain ⟨heσ, hpred⟩ := he
  refine ⟨heσ, ?_⟩
  cases e with
  | corroboration s t =>
      simp only [Bool.and_eq_true_iff, List.any_eq_true] at hpred ⊢
      obtain ⟨hadm, m, hmem, hmatch⟩ := hpred
      exact ⟨hadm, m, depclosure_mono d c hc hmem, hmatch⟩
  | vouch s t label =>
      simp only [Bool.and_eq_true_iff, List.any_eq_true] at hpred ⊢
      obtain ⟨hadm, m, hmem, hmatch⟩ := hpred
      exact ⟨hadm, m, depclosure_mono d c hc hmem, hmatch⟩

/-- **`Total(a)`**: the open surface contains nothing but genesis seeds —
    every non-seed closure member is `closed`. -/
def Total (wellFormed : Payload → Bool) (labelOf : Payload → Label) (closureOk : Payload → Bool)
    (P : Policy Signer) (σ : EvidenceRecord Signer Label) (a : Node Payload) : Prop :=
  ∀ m ∈ openSurface wellFormed labelOf closureOk P σ a, m.seed? = true

/-- **`ProvenanceThresholdByBasis(a)`**: the ORIGINAL id-keyed form of the
    provenance threshold. Kept under this name only because
    `provenanceThreshold_basis_keyed_admits_anonymous` (below) needs it as its
    witness's antecedent; `ProvenanceThreshold` (further below) is the current
    threshold and the name every other theorem in this file states against.

    Every non-seed member of `a`'s closure is `derived` and carries a
    policy-admitted vouch — for that member's own `id`, at that member's own
    `labelOf` payload — enumerated in `basis a`. The defect this form hides:
    `basis`'s vouch clause discharges through an EXISTENTIAL over some
    closure member sharing the target `id` (`basis`'s vouch clause, above),
    not over the member being asked about, so two distinct members sharing
    an `id` can let one member's establishment stand in for the other's —
    `Evidence` targets an `id`, not a full `Node` value, and an `id` names one
    part only on an `Identified` artifact, where the two forms of the threshold
    agree (`provenanceThresholdByBasis_iff`). A
    non-seed `.ground` member is excluded exactly as it is from `Total`:
    `basis`'s vouch match is structurally `false` on `.ground` (the `match m
    with | .ground .. => false` clause), independent of policy or evidence record,
    so it can never supply the vouch this definition asks for. -/
def ProvenanceThresholdByBasis (wellFormed : Payload → Bool) (labelOf : Payload → Label) (closureOk : Payload → Bool)
    (P : Policy Signer) (σ : EvidenceRecord Signer Label) (a : Node Payload) : Prop :=
  ∀ m ∈ depclosure a, m.seed? = false →
    ∃ i payload inputs, m = Node.derived i payload inputs ∧
      ∃ s, Evidence.vouch s i (labelOf payload) ∈ basis wellFormed labelOf closureOk P σ a

/-- **`provenanceThreshold_basis_keyed_admits_anonymous`**: mechanizes the
    finding that the basis-keyed threshold is id-wise, not node-wise, against
    `ProvenanceThresholdByBasis`, the id-keyed form of the threshold. The
    configuration below is the witness the node-wise `ProvenanceThreshold`
    responds to, placed here so the reader meets the failure before the
    definition that avoids it.

    Two `derived` children share `id = 1` with different payloads (`true`,
    `false`) under `wellFormed := id` (`fun p => p`) and a constant `labelOf`. One
    admitted vouch for `id = 1` establishes the `true` child (`wellFormed true =
    true`); the `false` child's own `wellFormed` fails (`wellFormed false = false`), so
    it is never established in its own right and `classify` lands it
    `anonymous`. But `ProvenanceThresholdByBasis`'s existential search
    inside `basis` is keyed on `id` alone: it asks only whether SOME member
    of the closure sharing `id = 1` is established, and the `true` child
    supplies that — so the SAME evidence value `basis` admits for the `true`
    child is also, mechanically, a member of `basis` when the definition is
    asked about the `false` child. `ProvenanceThresholdByBasis` holds at the
    whole closure while one of its non-seed members carries no testimony of
    its own.

    The root (`id = 2`) needs its own vouch to hold the antecedent over the
    WHOLE closure (`ProvenanceThresholdByBasis` quantifies over every non-seed
    member, not just the colliding pair); its payload is fixed to `true` so
    `wellFormed` passes on it too. Nothing about the root is part of the finding
    itself. -/
theorem provenanceThreshold_basis_keyed_admits_anonymous :
    ∃ (P : Policy Unit) (σ : EvidenceRecord Unit Unit) (a : Node Bool),
      ProvenanceThresholdByBasis (fun p : Bool => p) (fun _ : Bool => ()) (fun _ : Bool => true)
        P σ a ∧
      ∃ m ∈ depclosure a, m.seed? = false ∧
        classify (fun p : Bool => p) (fun _ : Bool => ()) (fun _ : Bool => true) P σ m
          = .anonymous := by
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

/-- **`ProvenanceThreshold(a)`**: the provenance threshold, the lower end of the
    interval whose upper end is `Total`, stated NODE-WISE — every non-seed member of `a`'s closure is itself
    `established`: its own `wellFormed` passes over its own payload, and an
    admitted vouch names its own `id` at its own `labelOf` payload. "Nothing
    anonymous": no non-seed part of the closure stands on testimony that
    names some OTHER part sharing its `id`.

    This restates the id-keyed `ProvenanceThresholdByBasis` above: `Node.id`
    need not be unique, so a threshold keyed through `basis`'s
    id-only existential search can be met on a different member's
    establishment, not the asked-about member's own —
    `provenanceThreshold_basis_keyed_admits_anonymous` above mechanizes the
    gap. This form closes it: `established` is computed at THIS member's
    own `(id, payload)` pair directly, never searched for elsewhere. On an
    `Identified` artifact the two forms agree (`provenanceThresholdByBasis_iff`).

    Still deliberately weaker than `Total`: a member can satisfy
    `established` while still failing `closureOk`, `corroborated`, or
    recursive closure — everything else `Total` additionally demands
    (`total_iff_every_nonseed_closed`). A non-seed `.ground` member has no
    payload to gate or vouch for, so it can never satisfy the existential
    below — the same exclusion `ProvenanceThresholdByBasis` and `Total` both
    make, now forced by `m`'s shape rather than by `basis`'s match. -/
def ProvenanceThreshold (wellFormed : Payload → Bool) (labelOf : Payload → Label)
    (P : Policy Signer) (σ : EvidenceRecord Signer Label) (a : Node Payload) : Prop :=
  ∀ m ∈ depclosure a, m.seed? = false →
    ∃ i payload inputs, m = Node.derived i payload inputs ∧
      established wellFormed labelOf P σ i payload = true

/-- **On an `Identified` artifact the id-keyed threshold is the node-wise threshold.**
    `basis`'s vouch clause finds SOME closure member carrying the vouched
    `id`; when ids are unique within the closure that member is the one asked
    about, so the gap `provenanceThreshold_basis_keyed_admits_anonymous` exhibits
    (two members sharing `id = 1`) is exactly a failure of `Identified`. The
    node-wise threshold implies the id-keyed one on every artifact; only the
    converse needs the invariant. -/
theorem provenanceThresholdByBasis_iff (wellFormed : Payload → Bool) (labelOf : Payload → Label)
    (closureOk : Payload → Bool) (P : Policy Signer) (σ : EvidenceRecord Signer Label)
    {a : Node Payload} (hid : Identified a) :
    ProvenanceThresholdByBasis wellFormed labelOf closureOk P σ a ↔
      ProvenanceThreshold wellFormed labelOf P σ a := by
  constructor
  · intro h m hm hs
    obtain ⟨i, payload, inputs, rfl, s, hv⟩ := h m hm hs
    simp only [basis, List.mem_filter, Bool.and_eq_true_iff, List.any_eq_true] at hv
    obtain ⟨_, _, m', hm', hmatch⟩ := hv
    cases m' with
    | ground j t => simp at hmatch
    | derived j p xs =>
        simp only [Bool.and_eq_true_iff, decide_eq_true_eq, Node.id] at hmatch
        obtain ⟨hj, _, hest⟩ := hmatch
        have heq := hid _ hm' _ hm (by simp [Node.id, hj])
        cases heq
        exact ⟨_, _, _, rfl, hest⟩
  · intro h m hm hs
    obtain ⟨i, payload, inputs, rfl, hest⟩ := h m hm hs
    have hv := hest
    simp only [established, Bool.and_eq_true_iff, List.any_eq_true] at hv
    obtain ⟨_, e, he, hmatch⟩ := hv
    cases e with
    | corroboration _ _ => simp at hmatch
    | vouch s t label =>
        simp only [Bool.and_eq_true_iff, decide_eq_true_eq] at hmatch
        obtain ⟨⟨hs', rfl⟩, rfl⟩ := hmatch
        refine ⟨t, payload, inputs, rfl, s, ?_⟩
        simp only [basis, List.mem_filter, hs', Bool.true_and, List.any_eq_true]
        exact ⟨he, _, hm, by simp [Node.id, hest]⟩

-- ===========================================================================
-- Distance to the ceiling
-- ===========================================================================

/-- **`distance(a)`**: the number of distinct parts of `openSurface … a`
    that carry an admitted vouch and have not yet closed. A part is a `Node` value (`Evidence.Node`,
    "Node identity"): `openSurface` lists a part shared along two build
    paths once per path, and `card` counts it once, so the distance of a
    diamond whose one shared part is vouched and open is one
    (`distance_diamond_shared`), not the number of paths to it. Formalized as the
    distinct count of the `vouched` bucket:
    `vouched` is exactly `established` (`Classify.established`, `wellFormed ∧`
    admitted vouch) holding while the closure conjunction (`closureOk ∧`
    corroborated `∧` recursive closure) fails — established-but-not-closed,
    read off `classify`'s cascade over its four buckets (`Bucket`).

    "Carries a vouch" admits two readings: a RAW reading (some admitted
    vouch event in `σ` targets this member's `id`/`label`, `wellFormed` aside) and
    the `vouched`/`established` reading (`wellFormed` holds too). They diverge
    on a member with an admitted vouch event in `σ` but a failing `wellFormed`: it
    classifies `anonymous`, never `vouched`, so the raw reading would
    count it and this one would not — a real, non-vacuous divergence in this
    abstract model (`wellFormed` is an arbitrary `Payload → Bool`, so a
    vouched-but-wellFormed-failing member is reachable, e.g. `wellFormed := fun _ =>
    false` over any vouched id). The `vouched` reading is the one taken,
    because it is not a second, competing formalization of "carries a vouch"
    invented for this definition — it is the SAME conjunction the file
    already uses for that phrase: `basis`'s vouch clause and `ProvenanceThreshold` (above) both key
    "carries a vouch" on `established`, never on bare σ-membership. Seeds
    are never counted: `seeds_are_given` puts every seed in `.given`,
    never `.vouched`, independent of this filter (`openSurface` itself
    already excludes `.closed`, never seeds).

    `distance` is **not antitone in `σ` in general**
    (`distance_not_anti_evidence`): a member can gain establishment as
    evidence grows and move from `anonymous` into the counted
    `vouched` bucket, so the count can rise. It IS antitone **from the
    provenance threshold** (`distance_anti_evidence_of_provenance_threshold`):
    once `ProvenanceThreshold` holds at `σ`, every non-seed member is already
    established, so growth can only close members out of the count, never
    newly establish one into it. So the distance is read as progress only
    past the provenance threshold: below it, a rising count can be evidence
    arriving. -/
def distance [DecidableEq Payload] (wellFormed : Payload → Bool) (labelOf : Payload → Label)
    (closureOk : Payload → Bool) (P : Policy Signer) (σ : EvidenceRecord Signer Label)
    (a : Node Payload) : Nat :=
  card ((openSurface wellFormed labelOf closureOk P σ a).filter fun m =>
    decide (classify wellFormed labelOf closureOk P σ m = .vouched))

/-- **`distance_eq_zero_of_total`**: `Total` forces `distance` to zero.
    `Total` puts every open-surface member into `.given` alone
    (`m.seed? = true`, and `seeds_are_given` is the only bucket a seed ever
    reaches — `vouched` is a non-seed bucket by that same lemma's
    contrapositive), so no open-surface member can classify `.vouched`
    and `distance`'s filter keeps nothing: at the ceiling, no distance
    remains. -/
theorem distance_eq_zero_of_total [DecidableEq Payload] (wellFormed : Payload → Bool) (labelOf : Payload → Label)
    (closureOk : Payload → Bool) (P : Policy Signer) (σ : EvidenceRecord Signer Label) (a : Node Payload)
    (hTotal : Total wellFormed labelOf closureOk P σ a) :
    distance wellFormed labelOf closureOk P σ a = 0 := by
  simp only [distance, card_eq_zero_iff, List.filter_eq_nil_iff]
  intro m hmem
  simp only [decide_eq_true_eq]
  intro hattest
  have hgiven : classify wellFormed labelOf closureOk P σ m = .given :=
    seeds_are_given wellFormed labelOf closureOk P σ m (hTotal m hmem)
  rw [hgiven] at hattest
  exact absurd hattest (by decide)

-- ===========================================================================
-- Completeness
-- ===========================================================================

/-- A seed anywhere in `a`'s closure sits in `a`'s open surface regardless of
    `σ` and `P` — structural: seeds classify `given`, never `closed`. -/
theorem seeds_always_residual (wellFormed : Payload → Bool) (labelOf : Payload → Label)
    (closureOk : Payload → Bool) (P : Policy Signer) (σ : EvidenceRecord Signer Label)
    (a m : Node Payload) (hmem : m ∈ depclosure a) (hseed : m.seed? = true) :
    m ∈ openSurface wellFormed labelOf closureOk P σ a := by
  simp only [openSurface, List.mem_filter]
  refine ⟨hmem, ?_⟩
  have : classify wellFormed labelOf closureOk P σ m = .given :=
    seeds_are_given wellFormed labelOf closureOk P σ m hseed
  simp [this]

/-- **`total_iff_every_nonseed_closed`**: `Total a` holds iff every non-seed
    member of `a`'s closure classifies `closed` — the direct unfolding of
    "the open surface contains nothing but seeds," bypassing the
    `openSurface` filter at call sites. -/
theorem total_iff_every_nonseed_closed (wellFormed : Payload → Bool) (labelOf : Payload → Label)
    (closureOk : Payload → Bool) (P : Policy Signer) (σ : EvidenceRecord Signer Label)
    (a : Node Payload) :
    Total wellFormed labelOf closureOk P σ a ↔
      ∀ m ∈ depclosure a, m.seed? = false → classify wellFormed labelOf closureOk P σ m = .closed := by
  constructor
  · intro hTotal m hmem hnotseed
    by_cases hnc : classify wellFormed labelOf closureOk P σ m = .closed
    · exact hnc
    · exact absurd (hTotal m (by simp only [openSurface, List.mem_filter]; exact ⟨hmem, by simp [hnc]⟩))
        (by simp [hnotseed])
  · intro h m hmemSurface
    simp only [openSurface, List.mem_filter] at hmemSurface
    obtain ⟨hmem, hnc⟩ := hmemSurface
    by_cases hnotseed : m.seed? = true
    · exact hnotseed
    · exact absurd (h m hmem (by simpa using hnotseed)) (by simpa using hnc)

/-- One unclosed non-seed member anywhere in the closure defeats `Total` —
    the safety display (the reference's `laundered_never_total`,
    neutralized): a node whose verification did not close cannot be hidden
    by any policy or evidence record; it sits in the open surface and `Total`
    fails. The contrapositive of `total_iff_every_nonseed_closed`'s forward
    direction, named because it is the sentence instances quote against
    their defeated-`Total` witnesses. -/
theorem unclosed_member_defeats_total (wellFormed : Payload → Bool) (labelOf : Payload → Label)
    (closureOk : Payload → Bool) (P : Policy Signer) (σ : EvidenceRecord Signer Label)
    (a m : Node Payload) (hmem : m ∈ depclosure a) (hnotSeed : m.seed? = false)
    (hnc : classify wellFormed labelOf closureOk P σ m ≠ .closed) :
    ¬ Total wellFormed labelOf closureOk P σ a :=
  fun hTotal =>
    hnc ((total_iff_every_nonseed_closed wellFormed labelOf closureOk P σ a).mp hTotal m hmem hnotSeed)

/-- Every `closed` member of `a`'s closure carries a policy-admitted
    corroboration **targeting that member** enumerated in `basis a` — the
    derived-species half of the two-species story (surety's reference proved
    only the vouch half). The conclusion is pinned to `m` through `m.id`,
    which is what `Evidence` targets (`Evidence.Node.id`): an unrelated
    corroboration sitting elsewhere in the basis does not discharge it. -/
theorem closed_carries_corroboration_in_basis (wellFormed : Payload → Bool) (labelOf : Payload → Label)
    (closureOk : Payload → Bool) (P : Policy Signer) (σ : EvidenceRecord Signer Label)
    (a m : Node Payload) (hmem : m ∈ depclosure a)
    (hclosed : classify wellFormed labelOf closureOk P σ m = .closed) :
    ∃ s, Evidence.corroboration (Label := Label) s m.id ∈ basis wellFormed labelOf closureOk P σ a := by
  have hcorr : corroborated P σ m = true := by
    cases m with
    | ground i isSeed => exact absurd hclosed (ground_never_closed wellFormed labelOf closureOk P σ i isSeed)
    | derived i payload inputs =>
        exact (declaration_alone_never_closes wellFormed labelOf closureOk P σ i payload inputs hclosed).2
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
  | vouch s t label => simp at hematch

/-- Every `closed` member of `a`'s closure carries a policy-admitted vouch
    **for that member's own `id` at that member's own label** enumerated in
    `basis a` — the asserted-species half. Stated on the `derived`
    constructor, like `declaration_alone_never_closes`, because the vouched
    label is `labelOf` the member's OWN payload and only that constructor has
    one; `ground` nodes never classify `closed` (`ground_never_closed`), so
    nothing is lost. -/
theorem closed_carries_vouch_in_basis (wellFormed : Payload → Bool) (labelOf : Payload → Label)
    (closureOk : Payload → Bool) (P : Policy Signer) (σ : EvidenceRecord Signer Label)
    (a : Node Payload) (i : Nat) (payload : Payload) (inputs : List (Node Payload))
    (hmem : Node.derived i payload inputs ∈ depclosure a)
    (hclosed : classify wellFormed labelOf closureOk P σ (Node.derived i payload inputs) = .closed) :
    ∃ s, Evidence.vouch s i (labelOf payload) ∈ basis wellFormed labelOf closureOk P σ a := by
  have hest :=
    (declaration_alone_never_closes wellFormed labelOf closureOk P σ i payload inputs hclosed).1
  have hunfold := hest
  simp only [established] at hunfold
  obtain ⟨_, hv⟩ := Bool.and_eq_true_iff.mp hunfold
  simp only [List.any_eq_true] at hv
  obtain ⟨e, heσ, hematch⟩ := hv
  cases e with
  | vouch s t label =>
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
    a vouch for its own `id` at `labelOf` its own payload. `Total` forces each
    non-seed member `closed` (`total_iff_every_nonseed_closed`) and a
    `closed` member is never `ground` (`ground_never_closed`), from which
    both per-member halves above apply. This is the "nothing is silently
    trusted at the ceiling" display: the enumeration ranges over the whole
    closure, not just the root, and a counted item can stand in for another
    member only where the two share an `id` — i.e. are the same principal
    under the model's identity notion, which is exactly what `Evidence`
    targets (`Evidence.Node.id`), and on an `Identified` artifact are the
    same part; the vouch half pins the member's `labelOf`
    payload besides. It needs `Total` nontrivially (an unclosed member has
    no counted evidence to enumerate). The root-only reading follows at
    `m := a` via `self_mem_depclosure`. -/
theorem total_carries_both_species (wellFormed : Payload → Bool) (labelOf : Payload → Label)
    (closureOk : Payload → Bool) (P : Policy Signer) (σ : EvidenceRecord Signer Label)
    (a : Node Payload) (hTotal : Total wellFormed labelOf closureOk P σ a)
    (m : Node Payload) (hmem : m ∈ depclosure a) (hnotSeed : m.seed? = false) :
    ∃ i payload inputs, m = .derived i payload inputs ∧
      (∃ s, Evidence.corroboration (Label := Label) s i ∈ basis wellFormed labelOf closureOk P σ a) ∧
      (∃ s, Evidence.vouch s i (labelOf payload) ∈ basis wellFormed labelOf closureOk P σ a) := by
  have hclosed : classify wellFormed labelOf closureOk P σ m = .closed :=
    (total_iff_every_nonseed_closed wellFormed labelOf closureOk P σ a).mp hTotal m hmem hnotSeed
  cases m with
  | ground i isSeed =>
      exact absurd hclosed (ground_never_closed wellFormed labelOf closureOk P σ i isSeed)
  | derived i payload inputs =>
      refine ⟨i, payload, inputs, rfl, ?_,
        closed_carries_vouch_in_basis wellFormed labelOf closureOk P σ a i payload inputs hmem hclosed⟩
      simpa [Node.id] using
        closed_carries_corroboration_in_basis wellFormed labelOf closureOk P σ a _ hmem hclosed

/-- **`total_subset_provenance_threshold`**: `Total a → ProvenanceThreshold a` —
    the total ceiling sits inside the provenance threshold, so the two
    bound an interval. Direct from
    `total_iff_every_nonseed_closed` and `declaration_alone_never_closes`:
    under `Total`, every non-seed member classifies `closed`, and a `closed`
    member is never `ground` (`ground_never_closed`) and is established at
    its OWN `(id, payload)` — exactly what the node-wise `ProvenanceThreshold`
    asks for, with no detour through `basis`. -/
theorem total_subset_provenance_threshold (wellFormed : Payload → Bool) (labelOf : Payload → Label)
    (closureOk : Payload → Bool) (P : Policy Signer) (σ : EvidenceRecord Signer Label)
    (a : Node Payload) (hTotal : Total wellFormed labelOf closureOk P σ a) :
    ProvenanceThreshold wellFormed labelOf P σ a := by
  intro m hmem hnotSeed
  have hclosed : classify wellFormed labelOf closureOk P σ m = .closed :=
    (total_iff_every_nonseed_closed wellFormed labelOf closureOk P σ a).mp hTotal m hmem hnotSeed
  cases m with
  | ground i isSeed =>
      exact absurd hclosed (ground_never_closed wellFormed labelOf closureOk P σ i isSeed)
  | derived i payload inputs =>
      exact ⟨i, payload, inputs, rfl,
        (declaration_alone_never_closes wellFormed labelOf closureOk P σ i payload inputs hclosed).1⟩

-- ===========================================================================
-- Non-vacuity (the generic satisfiability-sense pattern)
-- ===========================================================================

/-- A policy admitting no vouchers at all forbids every non-seed `Total`:
    establishment always requires an admitted vouch, so no non-seed node can
    classify `closed`, and `total_iff_every_nonseed_closed` then forces every
    non-seed `a` out of `Total`. -/
theorem no_vouchers_no_total (wellFormed : Payload → Bool) (labelOf : Payload → Label)
    (closureOk : Payload → Bool) (P : Policy Signer) (σ : EvidenceRecord Signer Label)
    (hempty : ∀ s, P.admittedVoucher s = false)
    (a : Node Payload) (hnotSeed : a.seed? = false) :
    ¬ Total wellFormed labelOf closureOk P σ a := by
  intro hTotal
  have hclosed : classify wellFormed labelOf closureOk P σ a = .closed :=
    (total_iff_every_nonseed_closed wellFormed labelOf closureOk P σ a).mp hTotal a
      (self_mem_depclosure a) hnotSeed
  cases a with
  | ground i isSeed =>
      exact absurd hclosed (ground_never_closed wellFormed labelOf closureOk P σ i isSeed)
  | derived i payload inputs =>
      have hest :=
        (declaration_alone_never_closes wellFormed labelOf closureOk P σ i payload inputs hclosed).1
      simp only [established, Bool.and_eq_true_iff] at hest
      obtain ⟨_, hv⟩ := hest
      simp only [List.any_eq_true] at hv
      obtain ⟨e, _heσ, hematch⟩ := hv
      cases e with
      | vouch s t label =>
          simp only [Bool.and_eq_true_iff] at hematch
          exact absurd hematch.1.1 (by simp [hempty s])
      | corroboration s t => simp at hematch

/-- **`provenance_threshold_not_total`**: a concrete node genuinely inside
    `ProvenanceThreshold` but outside `Total` — `total_subset_provenance_threshold`
    is a proper containment, not an accidental equality; the interval between
    the threshold and the ceiling has interior.

    The witness `a := .derived 1 () []` is the SOLE member of its own
    closure (`inputs = []`) and is non-seed unconditionally
    (`Node.seed?` on `.derived` is always `false`) — this is **not** the
    degenerate all-seed configuration the vacuity trap hides behind: with no
    non-seed member at all, `total_iff_every_nonseed_closed`'s universal
    would hold vacuously and `Total` would already be true, making any
    separation from `ProvenanceThreshold` impossible to witness. Here the
    universal is instantiated non-vacuously, at `a` itself, and the
    separation is carried entirely by that one `.derived` node: it genuinely
    holds an admitted vouch (`established` is `wellFormed ∧ admitted vouch`, and
    both hold, so `established = true`) while genuinely failing to close
    (`closureOk` is forced `false`, so `classify` lands `.vouched`, never
    `.closed`). `established` is asked directly at this node's own `(id,
    payload)` — exactly the fact this witness demonstrates, without the
    `basis` indirection `ProvenanceThresholdByBasis` goes through. -/
theorem provenance_threshold_not_total :
    ∃ (P : Policy Unit) (σ : EvidenceRecord Unit Unit) (a : Node Unit),
      ProvenanceThreshold (fun _ : Unit => true) (fun _ : Unit => ()) P σ a ∧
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

/-- **`provenance_threshold_interior_climbing`**: a witness genuinely PARTWAY UP
    the interval from `ProvenanceThreshold` to `Total`, strictly stronger than
    `provenance_threshold_not_total` along both axes that witness left minimal.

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
    its own `id` and `labelOf`) AND **corroborated** (each carries an admitted
    corroboration targeting its own `id`), so `ProvenanceThreshold` holds at
    BOTH and neither is disqualified on the record-and-testimony axes —
    `closureOk` is isolated as the ONE conjunct that tells `root` and `child`
    apart: `child` passes it and reaches `.closed`; `root` fails it alone
    (established ✓, corroborated ✓, recClosed ✓ — trivially, `child` already
    closed) and lands `.vouched` on `closureOk` by itself, not on some
    other unmet condition riding along with it. Genuinely partway, with one
    real success and one real, precisely-attributable shortfall in the same
    closure, under the same policy and evidence record.

    **The gap is a reported count, not an aspiration**: `openSurface` at this
    witness is exactly `[root]` — `child` is filtered out because it closed,
    `root` remains because it did not, and nothing else is in the closure to
    pad or hide the count. `root` is precisely the enumerable member that
    meets the threshold (`ProvenanceThreshold`'s vouch) while failing to close —
    the reportable gap, demonstrated at size 1 rather than merely shown
    non-empty.

    `provenance_threshold_not_total`'s singleton witness remains the minimal
    case — no composition, `closureOk` constantly `false` — useful precisely
    because it isolates non-vacuity from every other moving part. This
    theorem is the case built on top of it: the same shape of claim, with
    composition, and with one member closed and the other not, which
    is what climbing the interval means. -/
theorem provenance_threshold_interior_climbing :
    ∃ (P : Policy Unit) (σ : EvidenceRecord Unit Unit) (a : Node Bool),
      ProvenanceThreshold (fun _ : Bool => true) (fun _ : Bool => ()) P σ a ∧
      ¬ Total (fun _ : Bool => true) (fun _ : Bool => ()) id P σ a ∧
      openSurface (fun _ : Bool => true) (fun _ : Bool => ()) id P σ a =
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
  · simp only [openSurface, hlist]
    simp [classify, established, corroborated, Node.id]

/-- **`distance_interior_climbing`**: at `provenance_threshold_interior_climbing`'s
    two-node witness — threshold met (`ProvenanceThreshold`), ceiling missed
    (`¬ Total`) — the distance remaining is exactly **one**. `openSurface`
    there is `[root]` (that theorem's third conjunct); `root` is `vouched`
    (established via its own vouch and corroboration, recursively closed
    through `child`, failing only `closureOk`), so `distance`'s filter keeps
    it alone: a two-node artifact past the threshold and short of the ceiling,
    at distance exactly one. -/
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
      openSurface (fun _ : Bool => true) (fun _ : Bool => ()) id
        ⟨fun _ => true, fun _ => true⟩
        [Evidence.vouch () 1 (), Evidence.corroboration () 1, Evidence.vouch () 2 (), Evidence.corroboration () 2]
        (Node.derived 2 false [Node.derived 1 true []]) =
        [Node.derived 2 false [Node.derived 1 true []]] := by
    simp only [openSurface, hlist]
    simp [classify, established, corroborated, Node.id]
  simp only [distance, hsurf]
  simp [classify, established, corroborated, Node.id, card, nub]

/-- **`distance_diamond_shared`**: a shared part counts once — two DISTINCT
    derived nodes (`id = 1`, `id = 2`) each wrap the
    same shared part (`id = 3`, over a seed), so `depclosure` lists that
    part twice by two different intermediate build paths, not by one input
    listed twice as its parent's own two entries. The shared part carries an
    admitted vouch and no corroboration, so it is established and not
    closed; the two distinct wrappers and the root carry no evidence at all,
    so they are `anonymous`, not `vouched`. One part is vouched and
    open, and the distance is one. -/
theorem distance_diamond_shared :
    distance (fun _ : Unit => true) (fun _ : Unit => ()) (fun _ : Unit => true)
      ⟨fun _ => true, fun _ => true⟩ [Evidence.vouch () 3 ()]
      (Node.derived 0 ()
        [Node.derived 1 () [Node.derived 3 () [Node.ground 4 true]],
         Node.derived 2 () [Node.derived 3 () [Node.ground 4 true]]]) = 1 := by
  decide +kernel

-- ===========================================================================
-- Growing evidence — closure's monotonicity, read over a closure
-- ===========================================================================

/-! As the evidence record grows, closure only spreads (`closedClaim_monotone`),
and every fact below is that one monotonicity read over an artifact's
closure. `Total`, once reached, persists. The basis, the evidence the
verdicts rest on, only grows. The open surface, the parts not closed, only
contracts, and so its size only falls. The distance alone can rise, and the
reason is exhibited: it counts a bucket a part can enter as evidence grows.
Growth is the evidence record's own, inclusion (`Factoring.Incl`). -/

/-- **`Total` persists** as the evidence record grows: under it every
    non-seed part of the closure is closed (`total_iff_every_nonseed_closed`),
    and closure is monotone (`closedClaim_monotone`). -/
theorem total_mono_evidence (wellFormed : Payload → Bool) (labelOf : Payload → Label)
    (closureOk : Payload → Bool) (P : Policy Signer) :
    Monotone (inclGrowth (Evidence Signer Label))
      (fun σ a => Total wellFormed labelOf closureOk P σ a) :=
  fun σ σ' a hTotal hg => (total_iff_every_nonseed_closed wellFormed labelOf closureOk P σ' a).mpr
    fun m hmem hnotseed => closedClaim_monotone wellFormed labelOf closureOk P σ σ' m
      ((total_iff_every_nonseed_closed wellFormed labelOf closureOk P σ a).mp hTotal m hmem hnotseed) hg

/-- **The basis grows** as the evidence record grows: an item counted in an
    artifact's basis stays counted. A counted corroboration witnesses a part's
    closure, which persists (`closedClaim_monotone`); a counted vouch witnesses
    a part's establishment, a test for an admitted entry on record, which
    persists too (`any_persists`). -/
theorem basis_mono_evidence (wellFormed : Payload → Bool) (labelOf : Payload → Label)
    (closureOk : Payload → Bool) (P : Policy Signer) (e : Evidence Signer Label) :
    Monotone (inclGrowth (Evidence Signer Label))
      (fun σ a => e ∈ basis wellFormed labelOf closureOk P σ a) := by
  intro σ σ' a he hg
  simp only [basis, List.mem_filter] at he ⊢
  obtain ⟨heσ, hpred⟩ := he
  refine ⟨hg e heσ, ?_⟩
  cases e with
  | corroboration s t =>
      simp only [Bool.and_eq_true_iff, List.any_eq_true] at hpred ⊢
      obtain ⟨hadm, m, hmem, hmatch⟩ := hpred
      refine ⟨hadm, m, hmem, ?_⟩
      simp only [decide_eq_true_eq] at hmatch ⊢
      obtain ⟨hid, hclosed⟩ := hmatch
      exact ⟨hid, closedClaim_monotone wellFormed labelOf closureOk P σ σ' m hclosed hg⟩
  | vouch s t label =>
      simp only [Bool.and_eq_true_iff, List.any_eq_true] at hpred ⊢
      obtain ⟨hadm, m, hmem, hmatch⟩ := hpred
      refine ⟨hadm, m, hmem, ?_⟩
      cases m with
      | ground i isSeed => simp at hmatch
      | derived i payload inputs =>
          simp only [Bool.and_eq_true_iff, decide_eq_true_eq, established] at hmatch ⊢
          obtain ⟨hid, htag, hwf, hv⟩ := hmatch
          exact ⟨hid, htag, hwf, any_persists hg hv⟩

/-- **The open surface contracts** as the evidence record grows: a part off
    the surface at `σ` is closed there and stays closed
    (`closedClaim_monotone`), so every part on the surface at `σ'` was on it
    at `σ`. -/
theorem openSurface_anti_evidence (wellFormed : Payload → Bool) (labelOf : Payload → Label)
    (closureOk : Payload → Bool) (P : Policy Signer) {σ σ' : EvidenceRecord Signer Label}
    (hg : Incl σ σ') (a : Node Payload) :
    ∀ m ∈ openSurface wellFormed labelOf closureOk P σ' a, m ∈ openSurface wellFormed labelOf closureOk P σ a := by
  intro m hmem
  simp only [openSurface, List.mem_filter] at hmem ⊢
  obtain ⟨hmemDC, hnc'⟩ := hmem
  refine ⟨hmemDC, ?_⟩
  by_cases hnc : classify wellFormed labelOf closureOk P σ m = .closed
  · have hc' : classify wellFormed labelOf closureOk P σ' m = .closed :=
      closedClaim_monotone wellFormed labelOf closureOk P σ σ' m hnc hg
    exact absurd hc' (by simpa using hnc')
  · simp [hnc]

/-- Step lemma for the cardinality corollary below: filtering the SAME list
    by two Bool predicates related by a pointwise implication yields a
    `Sublist`, not just a `Subset`. A sublist is stronger than a subset: it
    also bounds the list's length, counted with multiplicity.
    `Sublist` tracks POSITION, not just membership, and filtering the one
    list by two related predicates preserves relative order on both sides
    by construction. -/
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

/-- **`card_openSurface_anti_evidence`**: the surface's size — its number
    of distinct parts, `card` — only falls as the evidence record grows.
    Every part of the later surface is a part of the earlier one
    (`openSurface_anti_evidence`), so the later surface has no more distinct
    parts (`card_le_of_subset`). -/
theorem card_openSurface_anti_evidence [DecidableEq Payload] (wellFormed : Payload → Bool)
    (labelOf : Payload → Label) (closureOk : Payload → Bool) (P : Policy Signer)
    {σ σ' : EvidenceRecord Signer Label} (hg : Incl σ σ') (a : Node Payload) :
    card (openSurface wellFormed labelOf closureOk P σ' a) ≤
      card (openSurface wellFormed labelOf closureOk P σ a) :=
  card_le_of_subset (openSurface_anti_evidence wellFormed labelOf closureOk P hg a)

/-- **`distance_not_anti_evidence`**: `distance` is **NOT** antitone in the
    evidence record — the natural guess, by analogy with `openSurface`
    and `Total` (both of which only shrink as `σ` grows,
    `openSurface_anti_evidence`/`card_openSurface_anti_evidence`), is
    FALSE for `distance`, and this is the refutation. `vouched` is not a
    monotone filter of `σ` the way `¬ .closed` is: a member can gain an
    admitted vouch as `σ` grows and move OUT of `anonymous` (uncounted)
    INTO `vouched` (counted), so `distance` can strictly INCREASE even
    though the surface it is drawn from never grows. Witness: a single
    non-seed node whose `wellFormed` always passes and whose `closureOk` always
    fails. At `σ = []` it has no vouch — `established = false`, so it
    classifies `anonymous` and `distance = 0`. Growing to `σ' = [vouch
    1]` (`Incl [] σ'` holds vacuously) establishes it while
    `closureOk` still fails, so it classifies `vouched` and `distance =
    1`. `distance σ' a ≤ distance σ a` fails: `1 ≤ 0` is false. -/
theorem distance_not_anti_evidence :
    ∃ (P : Policy Unit) (σ σ' : EvidenceRecord Unit Unit) (a : Node Unit),
      Incl σ σ' ∧
      distance (fun _ : Unit => true) (fun _ : Unit => ()) (fun _ : Unit => false) P σ a <
        distance (fun _ : Unit => true) (fun _ : Unit => ()) (fun _ : Unit => false) P σ' a := by
  have hdc : depclosure (Node.derived (Payload := Unit) 1 () []) = [Node.derived 1 () []] := by
    rw [depclosure]; simp
  refine ⟨⟨fun _ => true, fun _ => true⟩, [], [Evidence.vouch () 1 ()],
    Node.derived 1 () [], ?_, ?_⟩
  · intro e he; simp at he
  · have h0 :
        distance (fun _ : Unit => true) (fun _ : Unit => ()) (fun _ : Unit => false)
          ⟨fun _ => true, fun _ => true⟩ ([] : EvidenceRecord Unit Unit) (Node.derived 1 () []) = 0 := by
      simp [distance, openSurface, hdc, classify, established, card, nub]
    have h1 :
        distance (fun _ : Unit => true) (fun _ : Unit => ()) (fun _ : Unit => false)
          ⟨fun _ => true, fun _ => true⟩ [Evidence.vouch () 1 ()] (Node.derived 1 () []) = 1 := by
      simp [distance, openSurface, hdc, classify, established, card, nub]
    rw [h0, h1]
    decide

/-- **`distance_le_card_openSurface_anti_evidence`**: what IS true in place
    of the false antitone claim above — `distance` at the grown record is
    still bounded by the open surface's size (its distinct parts) at the
    OLD one. `distance σ' a` counts the distinct parts of a filter of
    `openSurface σ' a`, so no more than that surface's own distinct parts
    (`card_le_of_subset`), and those are no more than `openSurface σ a`'s
    (`card_openSurface_anti_evidence` — the genuinely antitone quantity,
    which `distance_not_anti_evidence` shows `distance` itself is not). -/
theorem distance_le_card_openSurface_anti_evidence [DecidableEq Payload]
    (wellFormed : Payload → Bool) (labelOf : Payload → Label) (closureOk : Payload → Bool)
    (P : Policy Signer) {σ σ' : EvidenceRecord Signer Label} (hg : Incl σ σ') (a : Node Payload) :
    distance wellFormed labelOf closureOk P σ' a ≤ card (openSurface wellFormed labelOf closureOk P σ a) :=
  Nat.le_trans (card_le_of_subset fun _ hx => (List.mem_filter.mp hx).1)
    (card_openSurface_anti_evidence wellFormed labelOf closureOk P hg a)

-- ===========================================================================
-- Distance at the threshold — the node-wise `ProvenanceThreshold` pins `distance`
-- to a plain count, and makes it antitone where it is not antitone in
-- general
-- ===========================================================================

/-- Step lemma: a non-seed `derived` node that is established and does not
    close is `vouched` — the direct reading of `classify`'s cascade with
    `est` fixed `true`, so the only remaining branch-point is
    `closureOk ∧ corroborated ∧ recClosed`, which `hnc` rules out of the
    `.closed` side. Mirrors `Evidence.Classify.declaration_alone_never_closes`'s
    unfolding, homed here (not in `Classify`) beside the threshold theorems that
    consume it. -/
private theorem vouched_of_established_not_closed (wellFormed : Payload → Bool) (labelOf : Payload → Label)
    (closureOk : Payload → Bool) (P : Policy Signer) (σ : EvidenceRecord Signer Label)
    (i : Nat) (payload : Payload) (inputs : List (Node Payload))
    (hest : established wellFormed labelOf P σ i payload = true)
    (hnc : classify wellFormed labelOf closureOk P σ (Node.derived i payload inputs) ≠ .closed) :
    classify wellFormed labelOf closureOk P σ (Node.derived i payload inputs) = .vouched := by
  simp only [classify, hest, Bool.not_true, if_neg (by simp : ¬ ((false : Bool) = true))] at hnc ⊢
  by_cases hcascade :
      (closureOk payload && corroborated P σ (Node.derived i payload inputs) &&
        inputs.attach.all fun p => p.1.seed? ||
          decide (classify wellFormed labelOf closureOk P σ p.1 = .closed)) = true
  · exact absurd (by simp [hcascade]) hnc
  · simp [hcascade]

/-- **`distance_eq_nonseed_surface_of_provenance_threshold`**: at the threshold,
    `distance` is exactly the number of distinct non-seed parts of the
    open surface — the plain reading of "the number of parts that carry a
    vouch and have not yet closed", made true by `ProvenanceThreshold` rather
    than assumed. Every surface member is either
    a seed (`given`, never `vouched`, `seeds_are_given`) or, under the
    threshold, established at its own `(id, payload)` and — being in the
    surface — not closed, hence `vouched` by
    `vouched_of_established_not_closed`. The two predicates `= .vouched`
    and `= ¬seed` agree pointwise over the surface, so `List.filter_congr`
    gives the same list, and hence the same distinct count. -/
theorem distance_eq_nonseed_surface_of_provenance_threshold [DecidableEq Payload] (wellFormed : Payload → Bool) (labelOf : Payload → Label)
    (closureOk : Payload → Bool) (P : Policy Signer) (σ : EvidenceRecord Signer Label) (a : Node Payload)
    (hCeil : ProvenanceThreshold wellFormed labelOf P σ a) :
    distance wellFormed labelOf closureOk P σ a =
      card ((openSurface wellFormed labelOf closureOk P σ a).filter fun m => !m.seed?) := by
  simp only [distance]
  congr 1
  apply List.filter_congr
  intro m hmem
  simp only [openSurface, List.mem_filter] at hmem
  obtain ⟨hmemDC, hnc⟩ := hmem
  by_cases hseed : m.seed? = true
  · have hgiven := seeds_are_given wellFormed labelOf closureOk P σ m hseed
    simp [hgiven, hseed]
  · have hnotSeed : m.seed? = false := by simpa using hseed
    obtain ⟨i, payload, inputs, heq, hest⟩ := hCeil m hmemDC hnotSeed
    subst heq
    have hnc' : classify wellFormed labelOf closureOk P σ (Node.derived i payload inputs) ≠ .closed := by
      simpa using hnc
    have hatt := vouched_of_established_not_closed wellFormed labelOf closureOk P σ i payload inputs hest hnc'
    simp [hatt, hnotSeed]

/-- Step lemma: `distance` is the distinct count of `depclosure a` filtered by
    `= .vouched` directly, bypassing `openSurface`'s own `≠ .closed`
    filter — sound because `vouched` and `closed` are two distinct
    `Bucket` constructors, so `vouched` already implies `≠ closed`
    unconditionally (`classify_exhaustive`'s case split), independent of any
    threshold hypothesis. `List.filter_filter` collapses the two filters into
    one over the same source list, which is what the growth argument below
    needs a single `Sublist` step over. -/
private theorem distance_eq_depclosure_filter_vouched [DecidableEq Payload] (wellFormed : Payload → Bool) (labelOf : Payload → Label)
    (closureOk : Payload → Bool) (P : Policy Signer) (σ : EvidenceRecord Signer Label) (a : Node Payload) :
    distance wellFormed labelOf closureOk P σ a =
      card ((depclosure a).filter fun m => decide (classify wellFormed labelOf closureOk P σ m = .vouched)) := by
  have hstep : ∀ m : Node Payload,
      (decide (classify wellFormed labelOf closureOk P σ m = .vouched) &&
        !decide (classify wellFormed labelOf closureOk P σ m = .closed)) =
        decide (classify wellFormed labelOf closureOk P σ m = .vouched) := by
    intro m
    rcases classify_exhaustive wellFormed labelOf closureOk P σ m with h | h | h | h <;> simp [h]
  simp only [distance, openSurface, List.filter_filter, hstep]

/-- **`distance_anti_evidence_of_provenance_threshold`**: from the threshold,
    growth only ever DECREASES `distance` — the antitone claim that fails
    in general (`distance_not_anti_evidence`) becomes true once
    `ProvenanceThreshold` holds at the starting record `σ`.

    Route: `ProvenanceThreshold` already puts every non-seed closure member's
    establishment in place at `σ`, so no member can newly cross from
    `anonymous` into `vouched` between `σ` and `σ'` — the mechanism
    `distance_not_anti_evidence`'s counterexample exploits is unavailable
    once the threshold is met. A member counted `vouched` at `σ'` is a non-seed,
    so established already at `σ` (from the threshold); it is not closed at `σ'`,
    and closure persists (`closedClaim_monotone`), so it was not closed at
    `σ` either — so it was `vouched` at `σ` as well
    (`vouched_of_established_not_closed`). Every member the later count
    holds, the earlier count already held: a pointwise implication over the
    fixed list `depclosure a`, which `filter_sublist_of_pointwise_imp` turns
    into a `Sublist`, hence an inclusion and a bound on distinct counts
    (`card_le_of_subset`; `distance_eq_depclosure_filter_vouched` reduces both sides to that
    same shape first). This is a different proof route than
    `openSurface_anti_evidence`'s (which tracks the surface, not the
    count), though both rest on closure's monotonicity. -/
theorem distance_anti_evidence_of_provenance_threshold [DecidableEq Payload] (wellFormed : Payload → Bool) (labelOf : Payload → Label)
    (closureOk : Payload → Bool) (P : Policy Signer) {σ σ' : EvidenceRecord Signer Label}
    (hg : Incl σ σ') (a : Node Payload)
    (hCeil : ProvenanceThreshold wellFormed labelOf P σ a) :
    distance wellFormed labelOf closureOk P σ' a ≤ distance wellFormed labelOf closureOk P σ a := by
  rw [distance_eq_depclosure_filter_vouched, distance_eq_depclosure_filter_vouched]
  apply card_le_of_subset
  apply List.Sublist.subset
  apply filter_sublist_of_pointwise_imp
  intro m hmem hp
  have hattσ' : classify wellFormed labelOf closureOk P σ' m = .vouched := by simpa using hp
  have hnotSeed : m.seed? = false := by
    by_cases hseed : m.seed? = true
    · exfalso
      have hgiven := seeds_are_given wellFormed labelOf closureOk P σ' m hseed
      rw [hgiven] at hattσ'
      exact absurd hattσ' (by decide)
    · simpa using hseed
  obtain ⟨i, payload, inputs, heq, hest⟩ := hCeil m hmem hnotSeed
  subst heq
  have hnc' : classify wellFormed labelOf closureOk P σ' (Node.derived i payload inputs) ≠ .closed := by
    rw [hattσ']; decide
  have hnc : classify wellFormed labelOf closureOk P σ (Node.derived i payload inputs) ≠ .closed :=
    fun hclosed => hnc' (closedClaim_monotone wellFormed labelOf closureOk P σ σ' _ hclosed hg)
  have hatt := vouched_of_established_not_closed wellFormed labelOf closureOk P σ i payload inputs hest hnc
  simp [hatt]

-- ===========================================================================
-- A witness closure
-- ===========================================================================

section Nonvacuity

/-- The witness closure: a single derived node closing directly onto the
    genesis seed — the neutral core's own instance of the base-bounded
    `Total` shape `Evidence.SuretyLite` also exhibits, so the core's
    witnesses here and in `Evidence.Realization` do not depend on that
    instance package. -/
def wNode : Node Unit := .derived 1 () [Node.ground 0 true]

def wPolicy : Policy Unit := ⟨fun _ => true, fun _ => true⟩
def wEvidence : EvidenceRecord Unit Unit := [.vouch () 1 (), .corroboration () 1]
def wWellFormed : Unit → Bool := fun _ => true
def wLabelOf : Unit → Unit := fun _ => ()
def wClosureOk : Unit → Bool := fun _ => true

theorem wNode_total : Total wWellFormed wLabelOf wClosureOk wPolicy wEvidence wNode := by
  apply (total_iff_every_nonseed_closed wWellFormed wLabelOf wClosureOk wPolicy wEvidence wNode).mpr
  intro m hmem hnotseed
  have hlist : depclosure wNode = [Node.derived 1 () [Node.ground 0 true], Node.ground 0 true] := by
    show depclosure (Node.derived 1 () [Node.ground 0 true]) = _
    rw [depclosure]; simp [depclosure]
  rw [hlist] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · simp [Evidence.classify, established, corroborated, wWellFormed, wLabelOf, wClosureOk,
      wPolicy, wEvidence, Node.id, Node.seed?]
  · simp [Node.seed?] at hnotseed

end Nonvacuity

-- ===========================================================================
-- Strictness of the per-member accounting conclusions
-- ===========================================================================

/-! **A different question from non-vacuity.** Non-vacuity asks whether a
statement's hypotheses are inhabited. **Strictness** asks whether its
CONCLUSION says more than the degenerate reading it replaced — this module's
completeness theorems once concluded with an
unconstrained `∃ e ∈ basis a, ∃ s t, e = .corroboration s t`, a sentence in
which the member being spoken about does not occur, hence identical for
every member and satisfiable, for a closure of any size, by a single counted
item. A referee who reads the two sections as one learns nothing from
either.

The pair below fixes the per-member reading in place. `total_pins_to_its_member`
extracts the pin from real data — it has no proof against the anonymous
conclusion, so relaxing the statement breaks the build.
`anonymous_basis_claim_is_degenerate` exhibits the gap directly: a legitimate
non-seed closure member at which the anonymous conclusion holds and the
pinned one is refuted. -/

section Strictness

/-- The pin, extracted at real data: over `wNode`'s `Total` closure the
    counted corroboration names `wNode`'s OWN id: `total_carries_both_species`
    firing on a real instance. -/
theorem total_pins_to_its_member :
    ∃ s, Evidence.corroboration (Label := Unit) s wNode.id ∈
      basis wWellFormed wLabelOf wClosureOk wPolicy wEvidence wNode := by
  obtain ⟨i, _payload, _inputs, hm, hcorr, _⟩ :=
    total_carries_both_species wWellFormed wLabelOf wClosureOk wPolicy wEvidence wNode wNode_total
      wNode (self_mem_depclosure wNode) (by simp [wNode, Node.seed?])
  have hid : wNode.id = i := by rw [hm]; rfl
  rw [hid]
  exact hcorr

/-- `wNode` with an UNCOUNTED node above it: `wEvidence` names id 1 only, so id 2
    carries no evidence of its own. -/
def wUncounted : Node Unit := .derived 2 () [wNode]

/-- **The anonymous conclusion is degenerate, and the pinned one is not.** At
    `wUncounted` — a genuine non-seed member of its own closure — the
    anonymous conclusion is satisfied outright by the items `wEvidence` supplies
    for the DIFFERENT member below it, while the pinned conclusion is
    refuted. `Total` necessarily fails here (last conjunct): were it to hold,
    `total_carries_both_species` would supply the pin. That is the point —
    the two conclusions are compared at a fixed member, which is where the
    anonymous form's member-independence lived, and the theorem's own
    hypotheses are untouched. -/
theorem anonymous_basis_claim_is_degenerate :
    wUncounted ∈ depclosure wUncounted ∧ wUncounted.seed? = false ∧
      ((∃ e ∈ basis wWellFormed wLabelOf wClosureOk wPolicy wEvidence wUncounted,
          ∃ s t, e = Evidence.corroboration s t) ∧
        (∃ e ∈ basis wWellFormed wLabelOf wClosureOk wPolicy wEvidence wUncounted,
          ∃ s t label, e = Evidence.vouch s t label)) ∧
      ¬ (∃ s, Evidence.corroboration (Label := Unit) s wUncounted.id ∈
          basis wWellFormed wLabelOf wClosureOk wPolicy wEvidence wUncounted) ∧
      ¬ Total wWellFormed wLabelOf wClosureOk wPolicy wEvidence wUncounted := by
  refine ⟨self_mem_depclosure wUncounted, by simp [wUncounted, Node.seed?], ⟨?_, ?_⟩, ?_, ?_⟩
  · refine ⟨Evidence.corroboration () 1, ?_, (), 1, rfl⟩
    simp [basis, wUncounted, wNode, wEvidence, wPolicy, wWellFormed, wLabelOf, wClosureOk, depclosure,
      classify, established, corroborated, Node.id, Node.seed?]
  · refine ⟨Evidence.vouch () 1 (), ?_, (), 1, (), rfl⟩
    simp [basis, wUncounted, wNode, wEvidence, wPolicy, wWellFormed, wLabelOf, wClosureOk, depclosure,
      classify, established, corroborated, Node.id, Node.seed?]
  · rintro ⟨s, hs⟩
    simp [basis, wUncounted, wNode, wEvidence, wPolicy, wWellFormed, wLabelOf, wClosureOk, depclosure,
      classify, established, corroborated, Node.id, Node.seed?] at hs
  · refine unclosed_member_defeats_total wWellFormed wLabelOf wClosureOk wPolicy wEvidence wUncounted
      wUncounted (self_mem_depclosure wUncounted) (by simp [wUncounted, Node.seed?]) ?_
    simp [wUncounted, wNode, classify, established, wWellFormed, wLabelOf, wPolicy, wEvidence]

end Strictness

end Evidence
