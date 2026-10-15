import Evidence.Accounting

/-!
# Evidence — Partition: the surface partition, and its marks as biconditionals

**Rank: structures (3), the evidence record.** It reads the grades
(`Evidence.Classify`) and the landmarks (`Evidence.Accounting`), and
contributes the arithmetic of the open surface: the grades cut it into the
seeds, the stages of the witness that are named but unchecked, and the
parts whose witness is unnamed, and both thresholds are equations on those
cuts. It adds no condition of the model; it is the bookkeeping of the
evidence trace (`Evidence.Trace`).

The open surface splits three ways by `classify`'s own cascade, giving its
three named parts and its two boundary marks as
equations over them: seeds (`.given`), vouched-not-yet-closed
(`.vouched`), and anonymous (`.anonymous`). The provenance threshold is the
statement that the anonymous part is empty; standing on the seeds is the
statement that the surface holds nothing but seeds; the distance to
standing on them is the size of the vouched part.

Sizes here are numbers of distinct parts (`Evidence.card`), a part being a
`Node` value: the surface is filtered from `parts`, the roots' tree
unfoldings, which list a shared part once per build path and once per root,
and the partition's counts count it once. Cover and disjointness are membership facts and need no such
care; the size identity (`openSurface_partition_card`) holds for distinct
counts because the three parts are cut from one list by one function,
`classify`, so deduplicating commutes with each cut (`nub_filter`).

Homed in its own file because the partition depends only on
`openSurface`, `classify`, `distance`, `ProvenanceThreshold`, and `StandsOnSeeds`, all
imported rather than re-derived.

All three marks below are stated as `Iff`s. They are biconditionals because
`classify`'s ground case splits on `isSeed` (`Evidence.classify`): a
declared seed is `.given`; an undeclared leaf (no build record and no
declaration — the purest anonymous part) is `.anonymous`, anonymous,
because nothing can be gated or vouched for a node with no payload. Were
every `ground` node filed `.given`, the witness `Node.ground 1 false` would
pass for a seed, and each mark would hold in one direction only.
-/

namespace Evidence

variable {Payload Label Signer : Type} [DecidableEq Label]

/-- The surface's seed part: every open-surface member `classify` puts in
    `.given`, the declared seeds only (`Evidence.given_iff_seed`). -/
def surfaceSeeds (wellFormed : Payload → Bool) (labelOf : Payload → Label) (closureOk : Payload → Bool)
    (P : Policy Signer) (σ : EvidenceRecord Signer Label) (as : List (Node Payload)) : List (Node Payload) :=
  (openSurface wellFormed labelOf closureOk P σ as).filter fun m =>
    decide (classify wellFormed labelOf closureOk P σ m = .given)

/-- The surface's vouched-not-yet-closed part: every open-surface member
    `classify` puts in `.vouched` — established but the closure-mode
    conjunction still fails. On the open surface, where nothing is closed,
    these are exactly the established members (`vouched_iff`). This is
    `distance`'s own filter (`distance_eq_card_vouched`). -/
def surfaceVouched (wellFormed : Payload → Bool) (labelOf : Payload → Label) (closureOk : Payload → Bool)
    (P : Policy Signer) (σ : EvidenceRecord Signer Label) (as : List (Node Payload)) : List (Node Payload) :=
  (openSurface wellFormed labelOf closureOk P σ as).filter fun m =>
    decide (classify wellFormed labelOf closureOk P σ m = .vouched)

/-- The surface's anonymous part: every open-surface member `classify` puts
    in `.anonymous`, not established at all: an undeclared `ground` leaf
    (`Evidence.nonseed_ground_anonymous`) or an unestablished
    `derived` node.
    Empty exactly when the provenance threshold holds
    (`provenanceThreshold_iff_no_anonymous`). -/
def surfaceAnonymous (wellFormed : Payload → Bool) (labelOf : Payload → Label) (closureOk : Payload → Bool)
    (P : Policy Signer) (σ : EvidenceRecord Signer Label) (as : List (Node Payload)) : List (Node Payload) :=
  (openSurface wellFormed labelOf closureOk P σ as).filter fun m =>
    decide (classify wellFormed labelOf closureOk P σ m = .anonymous)

/-- Step lemma: a list none of whose members classify `.closed` splits by
    length into its given/vouched/anonymous parts — `classify`'s own
    exhaustiveness (`classify_exhaustive`) rules out any fourth part once
    `.closed` is excluded, so the three filters are exhaustive and pairwise
    exclusive over `l` by construction (`Bucket`'s constructors are
    pairwise distinct). Proved by induction on `l`, tracking which of the
    three filters the leading element falls into at each step. -/
private theorem length_eq_split_three (wellFormed : Payload → Bool) (labelOf : Payload → Label)
    (closureOk : Payload → Bool) (P : Policy Signer) (σ : EvidenceRecord Signer Label) :
    ∀ (l : List (Node Payload)), (∀ m ∈ l, classify wellFormed labelOf closureOk P σ m ≠ .closed) →
      l.length =
        (l.filter fun m => decide (classify wellFormed labelOf closureOk P σ m = .given)).length +
        (l.filter fun m => decide (classify wellFormed labelOf closureOk P σ m = .vouched)).length +
        (l.filter fun m => decide (classify wellFormed labelOf closureOk P σ m = .anonymous)).length
  | [], _ => by simp
  | m :: l, hnc => by
      have hncl : ∀ x ∈ l, classify wellFormed labelOf closureOk P σ x ≠ .closed :=
        fun x hx => hnc x (List.mem_cons_of_mem m hx)
      have ihh := length_eq_split_three wellFormed labelOf closureOk P σ l hncl
      have hncm := hnc m List.mem_cons_self
      rcases classify_exhaustive wellFormed labelOf closureOk P σ m with h | h | h | h
      · simp only [List.filter_cons, List.length_cons, h]; simp; omega
      · simp only [List.filter_cons, List.length_cons, h]; simp; omega
      · simp only [List.filter_cons, List.length_cons, h]; simp; omega
      · exact absurd h hncm

/-- The surface's cover half: every open-surface member falls into one of
    the three named parts — the case split `classify_exhaustive` gives once
    `.closed` is excluded by `openSurface`'s own filter. -/
theorem openSurface_partition_cover (wellFormed : Payload → Bool) (labelOf : Payload → Label)
    (closureOk : Payload → Bool) (P : Policy Signer) (σ : EvidenceRecord Signer Label) (as : List (Node Payload))
    (m : Node Payload) (hmem : m ∈ openSurface wellFormed labelOf closureOk P σ as) :
    m ∈ surfaceSeeds wellFormed labelOf closureOk P σ as ∨
    m ∈ surfaceVouched wellFormed labelOf closureOk P σ as ∨
    m ∈ surfaceAnonymous wellFormed labelOf closureOk P σ as := by
  simp only [openSurface, List.mem_filter] at hmem
  obtain ⟨hmemDC, hnc⟩ := hmem
  rcases classify_exhaustive wellFormed labelOf closureOk P σ m with h | h | h | h
  · left; simp [surfaceSeeds, openSurface, List.mem_filter, hmemDC, h]
  · right; right; simp [surfaceAnonymous, openSurface, List.mem_filter, hmemDC, h]
  · right; left; simp [surfaceVouched, openSurface, List.mem_filter, hmemDC, h]
  · exact absurd h (by simpa using hnc)

/-- The surface's disjointness half, pairwise over the three named parts —
    `Bucket`'s constructors are pairwise distinct, so no member's `classify`
    can match two of the three filters at once. -/
theorem openSurface_partition_disjoint_seeds_vouched (wellFormed : Payload → Bool) (labelOf : Payload → Label)
    (closureOk : Payload → Bool) (P : Policy Signer) (σ : EvidenceRecord Signer Label) (as : List (Node Payload))
    (m : Node Payload) (h1 : m ∈ surfaceSeeds wellFormed labelOf closureOk P σ as)
    (h2 : m ∈ surfaceVouched wellFormed labelOf closureOk P σ as) : False := by
  simp only [surfaceSeeds, surfaceVouched, List.mem_filter, decide_eq_true_eq] at h1 h2
  rw [h1.2] at h2
  exact absurd h2.2 (by decide)

theorem openSurface_partition_disjoint_seeds_anonymous (wellFormed : Payload → Bool) (labelOf : Payload → Label)
    (closureOk : Payload → Bool) (P : Policy Signer) (σ : EvidenceRecord Signer Label) (as : List (Node Payload))
    (m : Node Payload) (h1 : m ∈ surfaceSeeds wellFormed labelOf closureOk P σ as)
    (h2 : m ∈ surfaceAnonymous wellFormed labelOf closureOk P σ as) : False := by
  simp only [surfaceSeeds, surfaceAnonymous, List.mem_filter, decide_eq_true_eq] at h1 h2
  rw [h1.2] at h2
  exact absurd h2.2 (by decide)

theorem openSurface_partition_disjoint_vouched_anonymous (wellFormed : Payload → Bool) (labelOf : Payload → Label)
    (closureOk : Payload → Bool) (P : Policy Signer) (σ : EvidenceRecord Signer Label) (as : List (Node Payload))
    (m : Node Payload) (h1 : m ∈ surfaceVouched wellFormed labelOf closureOk P σ as)
    (h2 : m ∈ surfaceAnonymous wellFormed labelOf closureOk P σ as) : False := by
  simp only [surfaceVouched, surfaceAnonymous, List.mem_filter, decide_eq_true_eq] at h1 h2
  rw [h1.2] at h2
  exact absurd h2.2 (by decide)

/-- The size identity of the partition: the surface's number of distinct
    parts is the sum of its three named parts' numbers of distinct parts,
    `|Σ| = |G| + |V| + |A|`. Deduplication commutes with each part's filter
    (`nub_filter`), so the three parts of the deduplicated surface are the
    deduplicated parts, and `length_eq_split_three` splits that list. -/
theorem openSurface_partition_card [DecidableEq Payload] (wellFormed : Payload → Bool)
    (labelOf : Payload → Label) (closureOk : Payload → Bool) (P : Policy Signer)
    (σ : EvidenceRecord Signer Label) (as : List (Node Payload)) :
    card (openSurface wellFormed labelOf closureOk P σ as) =
      card (surfaceSeeds wellFormed labelOf closureOk P σ as) +
      card (surfaceVouched wellFormed labelOf closureOk P σ as) +
      card (surfaceAnonymous wellFormed labelOf closureOk P σ as) := by
  unfold surfaceSeeds surfaceVouched surfaceAnonymous card
  rw [nub_filter, nub_filter, nub_filter]
  apply length_eq_split_three
  intro m hmem
  have hmem := mem_nub.mp hmem
  simp only [openSurface, List.mem_filter] at hmem
  simpa using hmem.2

/-- **`openSurface_partition`**: the surface is partitioned by its three
    named parts — every member falls into exactly one (cover and pairwise
    disjointness) and the sizes, as distinct counts, add up (the identity
    of the partition). The cuts are the declared seeds, then establishment:
    of the members that are not seeds, the vouched part is the established
    one and the anonymous part the rest (`vouched_iff`). Bundles
    `openSurface_partition_cover`, the three `openSurface_partition_disjoint_*`
    lemmas, and `openSurface_partition_card`. -/
theorem openSurface_partition [DecidableEq Payload]
    (wellFormed : Payload → Bool) (labelOf : Payload → Label)
    (closureOk : Payload → Bool) (P : Policy Signer)
    (σ : EvidenceRecord Signer Label) (as : List (Node Payload)) :
    (∀ m ∈ openSurface wellFormed labelOf closureOk P σ as,
        m ∈ surfaceSeeds wellFormed labelOf closureOk P σ as ∨
        m ∈ surfaceVouched wellFormed labelOf closureOk P σ as ∨
        m ∈ surfaceAnonymous wellFormed labelOf closureOk P σ as) ∧
    ((∀ m, m ∈ surfaceSeeds wellFormed labelOf closureOk P σ as →
        m ∉ surfaceVouched wellFormed labelOf closureOk P σ as) ∧
     (∀ m, m ∈ surfaceSeeds wellFormed labelOf closureOk P σ as →
        m ∉ surfaceAnonymous wellFormed labelOf closureOk P σ as) ∧
     (∀ m, m ∈ surfaceVouched wellFormed labelOf closureOk P σ as →
        m ∉ surfaceAnonymous wellFormed labelOf closureOk P σ as)) ∧
    card (openSurface wellFormed labelOf closureOk P σ as) =
      card (surfaceSeeds wellFormed labelOf closureOk P σ as) +
      card (surfaceVouched wellFormed labelOf closureOk P σ as) +
      card (surfaceAnonymous wellFormed labelOf closureOk P σ as) :=
  ⟨fun m hmem =>
      openSurface_partition_cover wellFormed labelOf closureOk P σ as m hmem,
    ⟨fun m h1 h2 => openSurface_partition_disjoint_seeds_vouched wellFormed
        labelOf closureOk P σ as m h1 h2,
     fun m h1 h2 => openSurface_partition_disjoint_seeds_anonymous wellFormed
        labelOf closureOk P σ as m h1 h2,
     fun m h1 h2 => openSurface_partition_disjoint_vouched_anonymous wellFormed
        labelOf closureOk P σ as m h1 h2⟩,
    openSurface_partition_card wellFormed labelOf closureOk P σ as⟩

/-- **`distance_eq_card_vouched`**: the distance to standing on the seeds is exactly
    the size of the vouched-not-yet-closed part, its number of distinct
    parts — `distance` and `surfaceVouched` filter the same predicate over
    the same list, so this holds by definition. Lets the paper cite `|V|`
    directly. -/
theorem distance_eq_card_vouched [DecidableEq Payload] (wellFormed : Payload → Bool)
    (labelOf : Payload → Label) (closureOk : Payload → Bool) (P : Policy Signer)
    (σ : EvidenceRecord Signer Label) (as : List (Node Payload)) :
    distance wellFormed labelOf closureOk P σ as = card (surfaceVouched wellFormed labelOf closureOk P σ as) := rfl

/-- Step lemma: a `derived` node's `classify` verdict `.anonymous` forces
    its own establishment false — the cascade only reaches `.anonymous`
    through the `!est` branch. Mirrors `vouched_of_established_not_closed`'s
    unfolding, on the opposite branch of the same `if`. -/
private theorem anonymous_forces_unestablished (wellFormed : Payload → Bool) (labelOf : Payload → Label)
    (closureOk : Payload → Bool) (P : Policy Signer) (σ : EvidenceRecord Signer Label)
    (i : Nat) (payload : Payload) (inputs : List (Node Payload))
    (h : classify wellFormed labelOf closureOk P σ (Node.derived i payload inputs) = .anonymous) :
    established wellFormed labelOf P σ i payload = false := by
  by_cases hest : established wellFormed labelOf P σ i payload = true
  · simp only [classify, hest, Bool.not_true, if_neg (by simp : ¬ ((false : Bool) = true))] at h
    by_cases hcascade :
        (closureOk payload && corroborated P σ (Node.derived i payload inputs) &&
          inputs.attach.all fun p => p.1.seed? ||
            decide (classify wellFormed labelOf closureOk P σ p.1 = .closed)) = true
    · simp [hcascade] at h
    · simp [hcascade] at h
  · simpa using hest

/-- **`provenanceThreshold_iff_no_anonymous`**: the provenance threshold holds
    exactly when the surface's anonymous part is empty. A non-seed `ground`
    member, such as `Node.ground 1 false`, defeats `ProvenanceThreshold` (its
    existential demands a `.derived` node, which no `ground` value can be),
    and it classifies `.anonymous`
    (`Evidence.nonseed_ground_anonymous`), so it is counted
    anonymous: the two sides agree on it, and the converse closes. In the
    forward direction, a non-seed `ground` member either classifies
    `.given` (impossible, since it is not a seed) or is ruled out directly
    by `ProvenanceThreshold`'s `.derived`-shaped existential. -/
theorem provenanceThreshold_iff_no_anonymous (wellFormed : Payload → Bool) (labelOf : Payload → Label)
    (closureOk : Payload → Bool) (P : Policy Signer) (σ : EvidenceRecord Signer Label) (as : List (Node Payload)) :
    ProvenanceThreshold wellFormed labelOf P σ as ↔
      surfaceAnonymous wellFormed labelOf closureOk P σ as = [] := by
  constructor
  · intro hpf
    simp only [surfaceAnonymous, List.filter_eq_nil_iff]
    intro m hmem
    simp only [decide_eq_true_eq]
    intro heg
    have hmemDC : m ∈ parts as := by
      simp only [openSurface, List.mem_filter] at hmem; exact hmem.1
    cases m with
    | ground i s =>
        cases s with
        | true =>
            rw [seed_ground_given] at heg
            exact absurd heg (by decide)
        | false =>
            have hnotseed : (Node.ground i false : Node Payload).seed? = false := rfl
            obtain ⟨i', payload', inputs', heq, _⟩ := hpf _ hmemDC hnotseed
            injection heq
    | derived i payload inputs =>
        have hnotseed : (Node.derived i payload inputs : Node Payload).seed? = false := rfl
        obtain ⟨i', payload', inputs', heq, hest⟩ := hpf _ hmemDC hnotseed
        injection heq with hi hp hinp
        subst hi
        subst hp
        have hestf := anonymous_forces_unestablished wellFormed labelOf closureOk P σ i payload inputs heg
        rw [hestf] at hest
        exact absurd hest (by decide)
  · intro hAnon m hmem hnotseed
    simp only [surfaceAnonymous, List.filter_eq_nil_iff, decide_eq_true_eq] at hAnon
    cases m with
    | ground i s =>
        have hs : s = false := hnotseed
        subst hs
        refine absurd (nonseed_ground_anonymous wellFormed labelOf closureOk P σ i) (hAnon _ ?_)
        simp only [openSurface, List.mem_filter]
        exact ⟨hmem, by simp [nonseed_ground_anonymous]⟩
    | derived i payload inputs =>
        refine ⟨i, payload, inputs, rfl, ?_⟩
        by_cases hest : established wellFormed labelOf P σ i payload = true
        · exact hest
        · exfalso
          simp only [Bool.not_eq_true] at hest
          have heg : classify wellFormed labelOf closureOk P σ (Node.derived i payload inputs) = .anonymous := by
            simp [classify, hest]
          exact hAnon _ (by simp only [openSurface, List.mem_filter]; exact ⟨hmem, by simp [heg]⟩) heg

/-- **`standsOnSeeds_iff_surface_eq_seeds`**: `StandsOnSeeds as` holds exactly when the
    surface equals its own seed part. The converse holds because `.given`
    is reached only by a declared seed (`Evidence.given_iff_seed`),
    so `openSurface = surfaceSeeds` forces every surface member to be
    one. -/
theorem standsOnSeeds_iff_surface_eq_seeds (wellFormed : Payload → Bool) (labelOf : Payload → Label)
    (closureOk : Payload → Bool) (P : Policy Signer) (σ : EvidenceRecord Signer Label) (as : List (Node Payload)) :
    StandsOnSeeds wellFormed labelOf closureOk P σ as ↔
      openSurface wellFormed labelOf closureOk P σ as = surfaceSeeds wellFormed labelOf closureOk P σ as := by
  constructor
  · intro hstands
    unfold surfaceSeeds
    refine (List.filter_eq_self.mpr ?_).symm
    intro m hmem
    have hseed := hstands m hmem
    have hgiven := seeds_are_given wellFormed labelOf closureOk P σ m hseed
    simpa using hgiven
  · intro heq m hmem
    rw [heq] at hmem
    simp only [surfaceSeeds, List.mem_filter, decide_eq_true_eq] at hmem
    exact (given_iff_seed wellFormed labelOf closureOk P σ m).mp hmem.2

/-- **`standsOnSeeds_iff_no_vouched_no_anonymous`**: `StandsOnSeeds as` holds exactly when
    both the vouched and the anonymous parts are empty. For the converse,
    `V = [] ∧ A = []` rules out every surface member being `.vouched` or `.anonymous`;
    `classify_exhaustive` then forces `.given` (the surface already
    excludes `.closed`), and `given_iff_seed` turns that into `StandsOnSeeds`. -/
theorem standsOnSeeds_iff_no_vouched_no_anonymous (wellFormed : Payload → Bool) (labelOf : Payload → Label)
    (closureOk : Payload → Bool) (P : Policy Signer) (σ : EvidenceRecord Signer Label) (as : List (Node Payload)) :
    StandsOnSeeds wellFormed labelOf closureOk P σ as ↔
      surfaceVouched wellFormed labelOf closureOk P σ as = [] ∧ surfaceAnonymous wellFormed labelOf closureOk P σ as = [] := by
  constructor
  · intro hstands
    constructor
    · simp only [surfaceVouched, List.filter_eq_nil_iff]
      intro m hmem
      have hseed := hstands m hmem
      have hgiven := seeds_are_given wellFormed labelOf closureOk P σ m hseed
      simp [hgiven]
    · simp only [surfaceAnonymous, List.filter_eq_nil_iff]
      intro m hmem
      have hseed := hstands m hmem
      have hgiven := seeds_are_given wellFormed labelOf closureOk P σ m hseed
      simp [hgiven]
  · rintro ⟨hV, hA⟩ m hmem
    have hnc : classify wellFormed labelOf closureOk P σ m ≠ .closed := by
      simp only [openSurface, List.mem_filter] at hmem
      simpa using hmem.2
    have hnAtt : classify wellFormed labelOf closureOk P σ m ≠ .vouched := by
      intro hatt
      have hmemV : m ∈ surfaceVouched wellFormed labelOf closureOk P σ as := by
        simp only [surfaceVouched, List.mem_filter]
        exact ⟨hmem, by simp [hatt]⟩
      rw [hV] at hmemV
      simp at hmemV
    have hnEst : classify wellFormed labelOf closureOk P σ m ≠ .anonymous := by
      intro heg
      have hmemA : m ∈ surfaceAnonymous wellFormed labelOf closureOk P σ as := by
        simp only [surfaceAnonymous, List.mem_filter]
        exact ⟨hmem, by simp [heg]⟩
      rw [hA] at hmemA
      simp at hmemA
    have hgiven : classify wellFormed labelOf closureOk P σ m = .given := by
      rcases classify_exhaustive wellFormed labelOf closureOk P σ m with h | h | h | h
      · exact h
      · exact absurd h hnEst
      · exact absurd h hnAtt
      · exact absurd h hnc
    exact (given_iff_seed wellFormed labelOf closureOk P σ m).mp hgiven

end Evidence
