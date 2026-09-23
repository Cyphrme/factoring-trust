import Ceiling.Accounting

/-!
# Ceiling — Partition: the surface partition, and its marks as biconditionals

The trust surface splits three ways by `classify`'s own cascade, giving the
paper's three named parts of the residue and its two boundary marks as
equations over them: seeds (`.import`), vouched-not-yet-closed
(`.attestGap`), and anonymous (`.establishGap`). The provenance floor is the
statement that the anonymous part is empty; the total ceiling is the
statement that the surface holds nothing but seeds; the distance to the
ceiling is the size of the vouched part.

Sizes here are numbers of distinct parts (`Ceiling.card`), a part being a
`Node` value: the surface is filtered from the tree unfolding `depclosure`,
which lists a shared part once per build path, and the partition's counts
count it once. Cover and disjointness are membership facts and need no such
care; the size identity (`trustSurface_partition_card`) holds for distinct
counts because the three parts are cut from one list by one function,
`classify`, so deduplicating commutes with each cut (`nub_filter`).

Homed in its own file — previously the tail of `Ceiling.Accounting` —
because the partition depends only on `trustSurface`, `classify`,
`distance`, `ProvenanceFloor`, and `Total`, all imported rather than
re-derived.

All three marks below are stated as `Iff`s. Formerly, `Ceiling.Classify`'s
`classify` filed every `ground` node `.import` regardless of whether the
domain had declared it a seed, so a non-seed `ground` node (no build record
and no declaration — the purest anonymous part) was misclassified as a named
import, and each mark held in only one direction (the three refutation
theorems proved, over the witness `Node.ground 1 false`). `classify`'s
ground case now splits on `isSeed` (`Ceiling.Classify.classify`): a declared
seed is still `.import`; an undeclared leaf is `.establishGap` — anonymous,
because nothing can be gated or vouched for a node with no payload. Under the
corrected classification the same witness now sits in the anonymous part
rather than passing for a seed, and all three marks close as genuine
biconditionals.
-/

namespace Ceiling

variable {Payload Tag Signer : Type} [DecidableEq Tag]

/-- The surface's seed part: every trust-surface member `classify` puts in
    `.import` — declared seeds only, now that a non-seed `ground` member no
    longer classifies `.import` (`Ceiling.Classify.import_iff_seed`). -/
def surfaceSeeds (gate : Payload → Bool) (tagOf : Payload → Tag) (closureOk : Payload → Bool)
    (P : Policy Signer) (σ : Snapshot Signer Tag) (a : Node Payload) : List (Node Payload) :=
  (trustSurface gate tagOf closureOk P σ a).filter fun m =>
    decide (classify gate tagOf closureOk P σ m = .import)

/-- The surface's vouched-not-yet-closed part: every trust-surface member
    `classify` puts in `.attestGap` — established but the closure-mode
    conjunction still fails. This is exactly `distance`'s own filter
    (`distance_eq_card_vouched`). -/
def surfaceVouched (gate : Payload → Bool) (tagOf : Payload → Tag) (closureOk : Payload → Bool)
    (P : Policy Signer) (σ : Snapshot Signer Tag) (a : Node Payload) : List (Node Payload) :=
  (trustSurface gate tagOf closureOk P σ a).filter fun m =>
    decide (classify gate tagOf closureOk P σ m = .attestGap)

/-- The surface's anonymous part: every trust-surface member `classify` puts
    in `.establishGap` — not established at all, and this now
    includes an undeclared `ground` leaf (`Ceiling.Classify.
    nonseed_ground_anonymous`), not only an unestablished `derived` node.
    Empty exactly when the provenance floor holds
    (`provenance_floor_iff_no_anonymous`). -/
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

/-- The size identity the figure draws: the surface's number of distinct
    parts is the sum of its three named parts' numbers of distinct parts,
    `|Σ| = |G| + |V| + |A|`. Deduplication commutes with each part's filter
    (`nub_filter`), so the three parts of the deduplicated surface are the
    deduplicated parts, and `length_eq_split_three` splits that list. -/
theorem trustSurface_partition_card [DecidableEq Payload] (gate : Payload → Bool)
    (tagOf : Payload → Tag) (closureOk : Payload → Bool) (P : Policy Signer)
    (σ : Snapshot Signer Tag) (a : Node Payload) :
    card (trustSurface gate tagOf closureOk P σ a) =
      card (surfaceSeeds gate tagOf closureOk P σ a) +
      card (surfaceVouched gate tagOf closureOk P σ a) +
      card (surfaceAnonymous gate tagOf closureOk P σ a) := by
  unfold surfaceSeeds surfaceVouched surfaceAnonymous card
  rw [nub_filter, nub_filter, nub_filter]
  apply length_eq_split_three
  intro m hmem
  have hmem := mem_nub.mp hmem
  simp only [trustSurface, List.mem_filter] at hmem
  simpa using hmem.2

/-- The same partition as a `Perm` of the underlying lists — the surface is
    a rearrangement of its three named parts concatenated; the partition's
    size conjunct (`trustSurface_partition_card` above) is stated with the
    distinct count, not a length. -/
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
    disjointness) and the sizes, as distinct counts, add up (the identity
    the figure draws), bundling `trustSurface_partition_cover`, the three
    `trustSurface_partition_disjoint_*` lemmas, and
    `trustSurface_partition_card`. -/
theorem trustSurface_partition [DecidableEq Payload] (gate : Payload → Bool) (tagOf : Payload → Tag)
    (closureOk : Payload → Bool) (P : Policy Signer) (σ : Snapshot Signer Tag) (a : Node Payload) :
    (∀ m ∈ trustSurface gate tagOf closureOk P σ a,
        m ∈ surfaceSeeds gate tagOf closureOk P σ a ∨
        m ∈ surfaceVouched gate tagOf closureOk P σ a ∨
        m ∈ surfaceAnonymous gate tagOf closureOk P σ a) ∧
    ((∀ m, m ∈ surfaceSeeds gate tagOf closureOk P σ a → m ∉ surfaceVouched gate tagOf closureOk P σ a) ∧
     (∀ m, m ∈ surfaceSeeds gate tagOf closureOk P σ a → m ∉ surfaceAnonymous gate tagOf closureOk P σ a) ∧
     (∀ m, m ∈ surfaceVouched gate tagOf closureOk P σ a → m ∉ surfaceAnonymous gate tagOf closureOk P σ a)) ∧
    card (trustSurface gate tagOf closureOk P σ a) =
      card (surfaceSeeds gate tagOf closureOk P σ a) +
      card (surfaceVouched gate tagOf closureOk P σ a) +
      card (surfaceAnonymous gate tagOf closureOk P σ a) :=
  ⟨fun m hmem => trustSurface_partition_cover gate tagOf closureOk P σ a m hmem,
    ⟨fun m h1 h2 => trustSurface_partition_disjoint_seeds_vouched gate tagOf closureOk P σ a m h1 h2,
     fun m h1 h2 => trustSurface_partition_disjoint_seeds_anonymous gate tagOf closureOk P σ a m h1 h2,
     fun m h1 h2 => trustSurface_partition_disjoint_vouched_anonymous gate tagOf closureOk P σ a m h1 h2⟩,
    trustSurface_partition_card gate tagOf closureOk P σ a⟩

/-- **`distance_eq_card_vouched`**: the distance to the ceiling is exactly
    the size of the vouched-not-yet-closed part, its number of distinct
    parts — `distance` and `surfaceVouched` filter the same predicate over
    the same list, so this holds by definition. Lets the paper cite `|V|`
    directly. -/
theorem distance_eq_card_vouched [DecidableEq Payload] (gate : Payload → Bool)
    (tagOf : Payload → Tag) (closureOk : Payload → Bool) (P : Policy Signer)
    (σ : Snapshot Signer Tag) (a : Node Payload) :
    distance gate tagOf closureOk P σ a = card (surfaceVouched gate tagOf closureOk P σ a) := rfl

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

/-- **`provenance_floor_iff_no_anonymous`**: the provenance floor holds
    exactly when the surface's anonymous part is empty. Formerly, only the
    floor-to-empty direction (`provenanceFloor_implies_no_anonymous`) was
    proved, and the converse was refuted over the witness `Node.ground 1
    false` — a non-seed `ground` member that classified `.import` under the
    old cascade, so it was never counted anonymous yet still defeated
    `ProvenanceFloor` (its existential demands a `.derived` node, which no
    `ground` value can ever be). Under the split that same witness
    classifies `.establishGap` (`Ceiling.Classify.nonseed_ground_anonymous`):
    it now IS counted anonymous, so the refutation's antecedent no longer
    holds, and the converse closes. Forward direction unchanged in
    substance from before, except the `ground` branch: it no longer needs
    "ground always imports" (gone with `ground_forced_import`) — instead, a
    non-seed `ground` member either classifies `.import` (impossible, since
    it isn't a seed) or is ruled out directly by `ProvenanceFloor`'s own
    `.derived`-shaped existential. -/
theorem provenance_floor_iff_no_anonymous (gate : Payload → Bool) (tagOf : Payload → Tag)
    (closureOk : Payload → Bool) (P : Policy Signer) (σ : Snapshot Signer Tag) (a : Node Payload) :
    ProvenanceFloor gate tagOf P σ a ↔
      surfaceAnonymous gate tagOf closureOk P σ a = [] := by
  constructor
  · intro hpf
    simp only [surfaceAnonymous, List.filter_eq_nil_iff]
    intro m hmem
    simp only [decide_eq_true_eq]
    intro heg
    have hmemDC : m ∈ depclosure a := by
      simp only [trustSurface, List.mem_filter] at hmem; exact hmem.1
    cases m with
    | ground i s =>
        cases s with
        | true =>
            rw [seed_ground_import] at heg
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
        have hestf := establishGap_forces_unestablished gate tagOf closureOk P σ i payload inputs heg
        rw [hestf] at hest
        exact absurd hest (by decide)
  · intro hAnon m hmem hnotseed
    simp only [surfaceAnonymous, List.filter_eq_nil_iff, decide_eq_true_eq] at hAnon
    cases m with
    | ground i s =>
        have hs : s = false := hnotseed
        subst hs
        refine absurd (nonseed_ground_anonymous gate tagOf closureOk P σ i) (hAnon _ ?_)
        simp only [trustSurface, List.mem_filter]
        exact ⟨hmem, by simp [nonseed_ground_anonymous]⟩
    | derived i payload inputs =>
        refine ⟨i, payload, inputs, rfl, ?_⟩
        by_cases hest : established gate tagOf P σ i payload = true
        · exact hest
        · exfalso
          simp only [Bool.not_eq_true] at hest
          have heg : classify gate tagOf closureOk P σ (Node.derived i payload inputs) = .establishGap := by
            simp [classify, hest]
          exact hAnon _ (by simp only [trustSurface, List.mem_filter]; exact ⟨hmem, by simp [heg]⟩) heg

/-- **`total_iff_surface_eq_seeds`**: `Total a` holds exactly when the
    surface equals its own seed part. Formerly, only the total-to-seeds
    direction was proved, and the converse was refuted over the same
    `Node.ground 1 false` witness — under the old cascade it made the
    surface equal its own `.import` filter without ever being a declared
    seed. Under the split, `.import` is reached only by a declared seed
    (`Ceiling.Classify.import_iff_seed`), so `trustSurface = surfaceSeeds`
    now forces every surface member to be one, closing the converse. -/
theorem total_iff_surface_eq_seeds (gate : Payload → Bool) (tagOf : Payload → Tag)
    (closureOk : Payload → Bool) (P : Policy Signer) (σ : Snapshot Signer Tag) (a : Node Payload) :
    Total gate tagOf closureOk P σ a ↔
      trustSurface gate tagOf closureOk P σ a = surfaceSeeds gate tagOf closureOk P σ a := by
  constructor
  · intro hTotal
    unfold surfaceSeeds
    refine (List.filter_eq_self.mpr ?_).symm
    intro m hmem
    have hseed := hTotal m hmem
    have himp := seeds_are_imports gate tagOf closureOk P σ m hseed
    simpa using himp
  · intro heq m hmem
    rw [heq] at hmem
    simp only [surfaceSeeds, List.mem_filter, decide_eq_true_eq] at hmem
    exact (import_iff_seed gate tagOf closureOk P σ m).mp hmem.2

/-- **`total_iff_no_vouched_no_anonymous`**: `Total a` holds exactly when
    both the vouched and the anonymous parts are empty. Formerly, only the
    total-to-empty direction was proved, and the converse was refuted over
    the same witness, same root cause. Under the split, `V = [] ∧ A = []`
    rules out every surface member being `.attestGap` or `.establishGap`;
    `classify_exhaustive` then forces `.import` (the surface already
    excludes `.closed`), and `import_iff_seed` turns that into `Total`. -/
theorem total_iff_no_vouched_no_anonymous (gate : Payload → Bool) (tagOf : Payload → Tag)
    (closureOk : Payload → Bool) (P : Policy Signer) (σ : Snapshot Signer Tag) (a : Node Payload) :
    Total gate tagOf closureOk P σ a ↔
      surfaceVouched gate tagOf closureOk P σ a = [] ∧ surfaceAnonymous gate tagOf closureOk P σ a = [] := by
  constructor
  · intro hTotal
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
  · rintro ⟨hV, hA⟩ m hmem
    have hnc : classify gate tagOf closureOk P σ m ≠ .closed := by
      simp only [trustSurface, List.mem_filter] at hmem
      simpa using hmem.2
    have hnAtt : classify gate tagOf closureOk P σ m ≠ .attestGap := by
      intro hatt
      have hmemV : m ∈ surfaceVouched gate tagOf closureOk P σ a := by
        simp only [surfaceVouched, List.mem_filter]
        exact ⟨hmem, by simp [hatt]⟩
      rw [hV] at hmemV
      simp at hmemV
    have hnEst : classify gate tagOf closureOk P σ m ≠ .establishGap := by
      intro heg
      have hmemA : m ∈ surfaceAnonymous gate tagOf closureOk P σ a := by
        simp only [surfaceAnonymous, List.mem_filter]
        exact ⟨hmem, by simp [heg]⟩
      rw [hA] at hmemA
      simp at hmemA
    have himp : classify gate tagOf closureOk P σ m = .import := by
      rcases classify_exhaustive gate tagOf closureOk P σ m with h | h | h | h
      · exact h
      · exact absurd h hnEst
      · exact absurd h hnAtt
      · exact absurd h hnc
    exact (import_iff_seed gate tagOf closureOk P σ m).mp himp

end Ceiling
