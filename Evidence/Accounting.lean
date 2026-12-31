import Evidence.Claim
import Evidence.Distinct

/-!
# Evidence — Accounting: the open surface, the assumption basis, and `StandsOnSeeds`

**Rank: structures (3), the evidence record.** It reads closure as a claim
of the model (`Evidence.Claim`, `closedClaim_monotone`) and the grades
(`Evidence.Classify`), and contributes the landmarks the grades generate,
read over a list of roots: the open surface, the basis, standing on the
seeds, the provenance threshold and the distance. The threshold is
determination at *who*: it holds exactly where the party relied on for each
part is fixed by the record (`provenanceThreshold_iff_reliedOn_determined`).
Standing endures along the evidence record (`standsOnSeeds_enduring`), a
corollary of the oracle line along growth,
`Factoring.non_crossing_hidden_oracle_G`, at the evidence record's inclusion
growth; the rest is the instance's own accounting.

`classify` judges one part. What is judged here is a finite list of roots,
on everything it stands on: `parts as`, the union of the roots' dependency
closures, with one artifact as the one-root case `[a]`. This module reads the
per-part verdicts over that list, stated over the abstract
`Payload`/`wellFormed`/`labelOf`/`closureOk` parametrization rather than any
domain's own field list. Counts are over distinct parts (`card`), so a part
two roots share counts once.

* `openSurface`, the parts not closed, and `basis`, the admitted evidence the
  closed and established parts rest on;
* `StandsOnSeeds`, the open surface holding nothing but seeds, which is every
  non-seed part closed (`standsOnSeeds_iff_every_nonseed_closed`);
* `ProvenanceThreshold`, every non-seed part established, which `StandsOnSeeds`
  implies and does not follow from (`standsOnSeeds_subset_provenanceThreshold`,
  `provenanceThreshold_not_standsOnSeeds`);
* `distance`, the number of distinct parts established and not yet closed.

When a list of roots stands on its seeds, every non-seed part carries both
evidence species in the basis, each naming that part
(`standsOnSeeds_carries_both_species`; at real data,
`standsOnSeeds_pins_to_its_member`). Evidence names a part by id and label,
so these statements are exact relative to that identity; they read part-wise
exactly when ids are unique across everything the list stands on
(`Identified as`), which per-root `Identified` does not give. As the evidence
record grows, each of these moves the one way closure's monotonicity
(`closedClaim_monotone`) sends it, except `distance` (not the paper's
distance, which is `owedCount`, in Grounding), which can rise until the
threshold is met: both landmarks persist (`standsOnSeeds_mono_evidence`,
`provenanceThreshold_mono_evidence`). Standing on the seeds is antitone in the
roots (`standsOnSeeds_of_subset`) and not monotone in them: a root added later
leaves its parts open until its own evidence arrives.

The provenance threshold is characterized in the core's own terms: given two
distinct parties, it holds exactly when every derived part is well formed and,
for every non-seed part, the party relied on is fixed by the record
(`provenanceThreshold_iff_reliedOn_determined`). Below it a part owes a
witness for its own witness; at it, every part's witness is named and stays
named (`reliedOnClaim_monotone_of_provenanceThreshold`).
-/

namespace Evidence

open Factoring (Claim Determined Growth Incl incl_refl inclGrowth Monotone)

variable {Payload Label Signer : Type} [DecidableEq Label]

/-- **The open surface of `as`**: everything the roots stand on
    (`parts as`) minus its `closed` members — every part that classifies into
    one of the three buckets other than `closed`. -/
def openSurface (wellFormed : Payload → Bool) (labelOf : Payload → Label) (closureOk : Payload → Bool)
    (P : Policy Signer) (σ : EvidenceRecord Signer Label) (as : List (Node Payload)) :
    List (Node Payload) :=
  (parts as).filter fun m => !decide (classify wellFormed labelOf closureOk P σ m = .closed)

/-- **The assumption basis `B(as)`**: the policy-admitted evidence the walk's
    closed and established verdicts rest on — a counted corroboration for each
    `closed` member of `parts as`, and a counted vouch for each
    established member of `parts as`. (The genesis-seed identities
    themselves are a set of *nodes*, not evidence — read directly off
    `parts as` filtered by `Node.seed?`, not folded into this list.) -/
def basis (wellFormed : Payload → Bool) (labelOf : Payload → Label) (closureOk : Payload → Bool)
    (P : Policy Signer) (σ : EvidenceRecord Signer Label) (as : List (Node Payload)) :
    EvidenceRecord Signer Label :=
  σ.filter fun e => match e with
    | .corroboration s t =>
        P.admittedCorroborator s &&
          (parts as).any fun m =>
            decide (m.id = t) && decide (classify wellFormed labelOf closureOk P σ m = .closed)
    | .vouch s t label =>
        P.admittedVoucher s &&
          (parts as).any fun m =>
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
    `d`'s too. Consumed by `depclosure_subset_parts` below, and through
    it by `basis_mono_closure`, "an artifact's basis contains its inputs'
    bases": every downstream node's closure content is already accounted
    for in the node depending on it.
    Proved by induction on `d`, mirroring `depclosure`'s own well-founded recursion
    (`depclosure.induct`): at `d`'s own root the containment is reflexivity;
    through an input `q`, `c`'s membership in `depclosure d` places it inside
    `depclosure q.1` (the induction hypothesis at that strictly smaller input),
    and `depclosure q.1` is itself one summand of `depclosure d`'s `flatMap`.
    Homed here rather than in `Node.lean`, next to the lemmas that
    consume it — the same homing choice `vouched_of_established_not_closed`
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

/-- Everything beneath a part the roots stand on, they stand on too
    (`depclosure_mono`, through the root the part sits beneath). -/
theorem depclosure_subset_parts {as : List (Node Payload)} {m : Node Payload}
    (hm : m ∈ parts as) : depclosure m ⊆ parts as := fun _ hn =>
  let ⟨a, ha, hma⟩ := mem_parts.mp hm
  mem_parts.mpr ⟨a, ha, depclosure_mono a m hma hn⟩

/-- **`basis_mono_closure`**: the assumption basis is monotone in closure
    membership — the basis of a list of roots contains the basis of any list
    of parts they stand on, so an artifact's basis contains its inputs'
    bases. For `cs` whose every member sits among what `ds` stands on, every
    evidence `basis … cs` counts is also counted in `basis … ds`.
    `basis`'s two clauses only ever ask whether some member of
    `(parts as).any …` matches, never which roots `as` are, so widening the
    search list along `depclosure_subset_parts` (`parts cs ⊆ parts ds`) is
    the entire argument, the same for each evidence species. -/
theorem basis_mono_closure (wellFormed : Payload → Bool) (labelOf : Payload → Label)
    (closureOk : Payload → Bool) (P : Policy Signer) (σ : EvidenceRecord Signer Label)
    {cs ds : List (Node Payload)} (hc : ∀ c ∈ cs, c ∈ parts ds) :
    ∀ e ∈ basis wellFormed labelOf closureOk P σ cs, e ∈ basis wellFormed labelOf closureOk P σ ds := by
  have hsub : parts cs ⊆ parts ds := fun m hm =>
    let ⟨c, hcs, hmc⟩ := mem_parts.mp hm
    depclosure_subset_parts (hc c hcs) hmc
  intro e he
  simp only [basis, List.mem_filter] at he ⊢
  obtain ⟨heσ, hpred⟩ := he
  refine ⟨heσ, ?_⟩
  cases e with
  | corroboration s t =>
      simp only [Bool.and_eq_true_iff, List.any_eq_true] at hpred ⊢
      obtain ⟨hadm, m, hmem, hmatch⟩ := hpred
      exact ⟨hadm, m, hsub hmem, hmatch⟩
  | vouch s t label =>
      simp only [Bool.and_eq_true_iff, List.any_eq_true] at hpred ⊢
      obtain ⟨hadm, m, hmem, hmatch⟩ := hpred
      exact ⟨hadm, m, hsub hmem, hmatch⟩

/-- **`StandsOnSeeds(as)`**: a list of roots stands on its seeds at an
    evidence record when every part it stands on is closed there or is a
    declared seed, that is, when its open surface is its seeds; equivalently
    every root's own grade is closed or the root is itself a seed
    (`standsOnSeeds_iff_closed_or_seed`); some evidence brings it there
    exactly when `attainable_iff` holds. An artifact is the one-root case. -/
def StandsOnSeeds (wellFormed : Payload → Bool) (labelOf : Payload → Label) (closureOk : Payload → Bool)
    (P : Policy Signer) (σ : EvidenceRecord Signer Label) (as : List (Node Payload)) : Prop :=
  ∀ m ∈ openSurface wellFormed labelOf closureOk P σ as, m.seed? = true

/-- **`ProvenanceThreshold(as)`**: the provenance threshold, the lower end of
    the interval whose upper end is `StandsOnSeeds`, stated member by member:
    every non-seed part the roots stand on is itself `established`, its own
    `wellFormed` passing over its own payload and an admitted vouch naming
    its own `id` at its own `labelOf` payload. "Nothing anonymous": no
    non-seed part stands on testimony that names some other
    part sharing its `id`.

    `Node.id` need not be unique, so a threshold keyed on the `id` a vouch
    names, as `basis`'s vouch clause is, can be met on a different member's
    establishment, not the asked-about member's own. This form cannot:
    `established` is computed at the member's own `(id, payload)` pair.

    It is weaker than `StandsOnSeeds`: a member can satisfy
    `established` while still failing `closureOk`, `corroborated`, or
    recursive closure — everything else `StandsOnSeeds` additionally demands
    (`standsOnSeeds_iff_every_nonseed_closed`). A non-seed `.ground` member has no
    payload to gate or vouch for, so it can never satisfy the existential
    below — the same exclusion `StandsOnSeeds` makes, forced here by `m`'s shape. -/
def ProvenanceThreshold (wellFormed : Payload → Bool) (labelOf : Payload → Label)
    (P : Policy Signer) (σ : EvidenceRecord Signer Label) (as : List (Node Payload)) : Prop :=
  ∀ m ∈ parts as, m.seed? = false →
    ∃ i payload inputs, m = Node.derived i payload inputs ∧
      established wellFormed labelOf P σ i payload = true

/-! ### The threshold, characterized

The provenance threshold read in the core's own terms: it is where the party
relied on for every non-seed part (`reliedOnClaim`) is fixed by the record.
Below it a part owes a witness for its own witness; at it, every part's
witness is named and stays named. This characterizes the threshold; it does
not force it, since `established` is well-formedness together with a named
party (`established_iff`) and determination of the party relied on is that
same naming (`reliedOnClaim_determined_at_iff`). -/

/-- The records grown from `σ₀`, growing by inclusion. -/
def cone (σ₀ : EvidenceRecord Signer Label) : Growth {σ : EvidenceRecord Signer Label // Incl σ₀ σ} :=
  ⟨fun w w' => Incl w.1 w'.1, fun w => incl_refl w.1⟩

/-- A claim read only from `σ₀` on. -/
def from₀ {X : Type} (σ₀ : EvidenceRecord Signer Label) (φ : Claim (Item Signer Label) X) :
    {σ : EvidenceRecord Signer Label // Incl σ₀ σ} → X → Prop :=
  fun w x => φ w.1 x

/-- `established` is well-formedness together with a named party. -/
theorem established_iff (wellFormed : Payload → Bool) (labelOf : Payload → Label)
    (P : Policy Signer) (σ : EvidenceRecord Signer Label) (i : Nat) (payload : Payload)
    (xs : List (Node Payload)) :
    established wellFormed labelOf P σ i payload = true ↔
      wellFormed payload = true ∧ ∃ s, Names labelOf P σ (.derived i payload xs) s := by
  simp only [established, Bool.and_eq_true, List.any_eq_true, Names]
  refine and_congr_right fun _ => ⟨fun ⟨e, he, h⟩ => ?_, fun ⟨s, ha, hv⟩ => ⟨_, hv, ?_⟩⟩
  · cases e with
    | vouch s t l =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨ha, rfl⟩, rfl⟩ := h
        exact ⟨s, ha, he⟩
    | corroboration => simp at h
  · simp [ha]

/-- **The provenance threshold is where the party relied on is fixed.** Read
    the party relied on for a part as the party the record names or, where
    it names none, the party the world holds. Then, given two distinct
    parties, every non-seed part `as` stands on is established at `σ₀` exactly
    when every derived part is well formed and, for every non-seed part, the
    party relied on is determined from `σ₀` on. That is determination read
    at the question *who*: the threshold is where the witness each part owes
    has been named. -/
theorem provenanceThreshold_iff_reliedOn_determined (hnt : ∃ s s' : Signer, s ≠ s')
    (wellFormed : Payload → Bool) (labelOf : Payload → Label) (P : Policy Signer)
    (σ₀ : EvidenceRecord Signer Label) (as : List (Node Payload)) :
    ProvenanceThreshold wellFormed labelOf P σ₀ as ↔
      (∀ m ∈ parts as, ∀ i payload xs, m = Node.derived i payload xs →
          wellFormed payload = true) ∧
        ∀ m ∈ parts as, m.seed? = false →
          ∀ p, Determined (from₀ σ₀ (reliedOnClaim labelOf P m p)) := by
  have det_iff : ∀ m : Node Payload,
      (∀ p, Determined (from₀ σ₀ (reliedOnClaim labelOf P m p))) ↔ ∃ s, Names labelOf P σ₀ m s := by
    intro m
    constructor
    · intro h
      exact (reliedOnClaim_determined_at_iff hnt labelOf P σ₀ m).mp
        fun p x x' => h p ⟨σ₀, incl_refl σ₀⟩ x x'
    · rintro ⟨s, hs⟩ p w x x'
      exact (reliedOnClaim_determined_at_iff hnt labelOf P w.1 m).mpr
        ⟨s, names_mono w.2 hs⟩ p x x'
  constructor
  · intro h
    refine ⟨fun m hm i payload xs he => ?_, fun m hm hns => ?_⟩
    · subst he
      obtain ⟨i', payload', xs', he', hest⟩ := h _ hm rfl
      cases he'
      exact ((established_iff wellFormed labelOf P σ₀ i payload xs).mp hest).1
    · obtain ⟨i, payload, xs, rfl, hest⟩ := h m hm hns
      exact (det_iff _).mpr ((established_iff wellFormed labelOf P σ₀ i payload xs).mp hest).2
  · rintro ⟨hwf, hdet⟩ m hm hns
    obtain ⟨s, hs⟩ := (det_iff m).mp (hdet m hm hns)
    cases m with
    | ground => exact hs.elim
    | derived i payload xs =>
        exact ⟨i, payload, xs, rfl, (established_iff wellFormed labelOf P σ₀ i payload xs).mpr
          ⟨hwf _ hm i payload xs rfl, s, hs⟩⟩

/-- **And it stays fixed.** From a record at the provenance threshold, the
    party relied on for each non-seed part is monotone as evidence grows:
    every part's witness is named and stays named. Below the threshold it is
    not (`reliedOnClaim_not_monotone`). -/
theorem reliedOnClaim_monotone_of_provenanceThreshold (wellFormed : Payload → Bool)
    (labelOf : Payload → Label) (P : Policy Signer) (σ₀ : EvidenceRecord Signer Label)
    (as : List (Node Payload)) (h : ProvenanceThreshold wellFormed labelOf P σ₀ as) :
    ∀ m ∈ parts as, m.seed? = false →
      ∀ p, Monotone (cone σ₀) (from₀ σ₀ (reliedOnClaim labelOf P m p)) := by
  intro m hm hns p w w' x hφ hg
  obtain ⟨i, payload, xs, rfl, hest⟩ := h m hm hns
  obtain ⟨s, hs⟩ := ((established_iff wellFormed labelOf P σ₀ i payload xs).mp hest).2
  have named : ∀ v : {σ : EvidenceRecord Signer Label // Incl σ₀ σ},
      from₀ σ₀ (reliedOnClaim labelOf P (.derived i payload xs) p) v x ↔
        Names labelOf P v.1 (.derived i payload xs) p := fun v =>
    ⟨fun h => h.elim id fun ⟨hn, _⟩ => (hn s (names_mono v.2 hs)).elim, Or.inl⟩
  exact (named w').mpr (names_mono hg ((named w).mp hφ))

-- ===========================================================================
-- Distance to standing on the seeds
-- ===========================================================================

/-- **`distance(as)`**: the number of distinct parts of `openSurface … as`
    that carry an admitted vouch and have not yet closed. A part is a `Node` value (`Evidence.Node`,
    "Node identity"): `openSurface` lists a part shared along two build
    paths once per path, and `card` counts it once, so the distance of a
    diamond whose one shared part is vouched and open is one, not the number
    of paths to it (`Evidence.roots_iff_parts`). Formalized as the
    distinct count of the `vouched` bucket:
    `vouched` is exactly `established` (`established`, `wellFormed ∧`
    admitted vouch) holding while the closure conjunction (`closureOk ∧`
    corroborated `∧` recursive closure) fails — established-but-not-closed,
    read off `classify`'s cascade over its four buckets (`Bucket`).

    "Carries a vouch" admits two readings: a raw reading (some admitted
    vouch event in `σ` targets this member's `id`/`label`, `wellFormed`
    aside) and the `vouched`/`established` reading (`wellFormed` holds too).
    They diverge on a member with an admitted vouch event in `σ` but a
    failing `wellFormed`: it classifies `anonymous`, never `vouched`, so the
    raw reading would count it and this one would not, and the divergence
    occurs in this model (`wellFormed` is an arbitrary `Payload → Bool`, so
    such a member is reachable, e.g. `wellFormed := fun _ => false` over any
    vouched id). The `vouched` reading is the one taken, because it is the
    conjunction the file already uses for that phrase, not a second
    formalization of it: `basis`'s vouch clause and `ProvenanceThreshold`
    (above) both key "carries a vouch" on `established`, never on bare
    σ-membership. Seeds
    are never counted: `seeds_are_given` puts every seed in `.given`,
    never `.vouched`, independent of this filter (`openSurface` itself
    already excludes `.closed`, never seeds).

    `distance` is **not antitone in `σ` in general**
    (`distance_not_anti_evidence`): a member can gain establishment as
    evidence grows and move from `anonymous` into the counted
    `vouched` bucket, so the count can rise. It IS antitone **from the
    provenance threshold** (`distance_anti_evidence_of_provenanceThreshold`):
    once `ProvenanceThreshold` holds at `σ`, every non-seed member is already
    established, so growth can only close members out of the count, never
    newly establish one into it. So the distance is read as progress only
    past the provenance threshold: below it, a rising count can be evidence
    arriving. -/
def distance [DecidableEq Payload] (wellFormed : Payload → Bool) (labelOf : Payload → Label)
    (closureOk : Payload → Bool) (P : Policy Signer) (σ : EvidenceRecord Signer Label)
    (as : List (Node Payload)) : Nat :=
  card ((openSurface wellFormed labelOf closureOk P σ as).filter fun m =>
    decide (classify wellFormed labelOf closureOk P σ m = .vouched))

/-- **The distance counts established parts.** The distance is the number of
    the open surface's parts that are established, so it is stated through
    establishment alone, with no grade split (`vouched_iff`). -/
theorem distance_eq_card_established [DecidableEq Payload] (wellFormed : Payload → Bool)
    (labelOf : Payload → Label) (closureOk : Payload → Bool) (P : Policy Signer)
    (σ : EvidenceRecord Signer Label) (as : List (Node Payload)) :
    distance wellFormed labelOf closureOk P σ as =
      card ((openSurface wellFormed labelOf closureOk P σ as).filter fun m =>
        estOf wellFormed labelOf P σ m) := by
  unfold distance
  congr 1
  apply List.filter_congr
  intro m hm
  have hnc : classify wellFormed labelOf closureOk P σ m ≠ .closed := by
    simp only [openSurface, List.mem_filter] at hm
    simpa using hm.2
  by_cases h : estOf wellFormed labelOf P σ m = true
  · simp [(vouched_iff wellFormed labelOf closureOk P σ m).mpr ⟨h, hnc⟩, h]
  · have : classify wellFormed labelOf closureOk P σ m ≠ .vouched :=
      fun hv => h ((vouched_iff wellFormed labelOf closureOk P σ m).mp hv).1
    simp [this, h]

/-- **`distance_eq_zero_of_standsOnSeeds`**: `StandsOnSeeds` forces `distance` to zero.
    `StandsOnSeeds` puts every open-surface member into `.given` alone
    (`m.seed? = true`, and `seeds_are_given` is the only bucket a seed ever
    reaches — `vouched` is a non-seed bucket by that same lemma's
    contrapositive), so no open-surface member can classify `.vouched`
    and `distance`'s filter keeps nothing: roots standing on their
    seeds have no distance left. -/
theorem distance_eq_zero_of_standsOnSeeds [DecidableEq Payload] (wellFormed : Payload → Bool) (labelOf : Payload → Label)
    (closureOk : Payload → Bool) (P : Policy Signer) (σ : EvidenceRecord Signer Label) (as : List (Node Payload))
    (hstands : StandsOnSeeds wellFormed labelOf closureOk P σ as) :
    distance wellFormed labelOf closureOk P σ as = 0 := by
  simp only [distance, card_eq_zero_iff, List.filter_eq_nil_iff]
  intro m hmem
  simp only [decide_eq_true_eq]
  intro hattest
  have hgiven : classify wellFormed labelOf closureOk P σ m = .given :=
    seeds_are_given wellFormed labelOf closureOk P σ m (hstands m hmem)
  rw [hgiven] at hattest
  exact absurd hattest (by decide)

-- ===========================================================================
-- Completeness
-- ===========================================================================

/-- A seed anywhere the roots stand on sits in their open surface regardless
    of `σ` and `P` — structural: seeds classify `given`, never `closed`. -/
theorem seed_mem_openSurface (wellFormed : Payload → Bool) (labelOf : Payload → Label)
    (closureOk : Payload → Bool) (P : Policy Signer) (σ : EvidenceRecord Signer Label)
    (as : List (Node Payload)) (m : Node Payload) (hmem : m ∈ parts as) (hseed : m.seed? = true) :
    m ∈ openSurface wellFormed labelOf closureOk P σ as := by
  simp only [openSurface, List.mem_filter]
  refine ⟨hmem, ?_⟩
  have : classify wellFormed labelOf closureOk P σ m = .given :=
    seeds_are_given wellFormed labelOf closureOk P σ m hseed
  simp [this]

/-- **`standsOnSeeds_iff_every_nonseed_closed`**: `StandsOnSeeds as` holds iff every non-seed
    part `as` stands on classifies `closed` — the direct unfolding of
    "the open surface contains nothing but seeds," bypassing the
    `openSurface` filter at call sites. -/
theorem standsOnSeeds_iff_every_nonseed_closed (wellFormed : Payload → Bool) (labelOf : Payload → Label)
    (closureOk : Payload → Bool) (P : Policy Signer) (σ : EvidenceRecord Signer Label)
    (as : List (Node Payload)) :
    StandsOnSeeds wellFormed labelOf closureOk P σ as ↔
      ∀ m ∈ parts as, m.seed? = false → classify wellFormed labelOf closureOk P σ m = .closed := by
  constructor
  · intro hstands m hmem hnotseed
    by_cases hnc : classify wellFormed labelOf closureOk P σ m = .closed
    · exact hnc
    · exact absurd (hstands m (by simp only [openSurface, List.mem_filter]; exact ⟨hmem, by simp [hnc]⟩))
        (by simp [hnotseed])
  · intro h m hmemSurface
    simp only [openSurface, List.mem_filter] at hmemSurface
    obtain ⟨hmem, hnc⟩ := hmemSurface
    by_cases hnotseed : m.seed? = true
    · exact hnotseed
    · exact absurd (h m hmem (by simpa using hnotseed)) (by simpa using hnc)

/-- One unclosed non-seed part anywhere the roots stand on defeats `StandsOnSeeds` —
    the safety display: a node whose verification did not close cannot be hidden
    by any policy or evidence record; it sits in the open surface and `StandsOnSeeds`
    fails. The contrapositive of `standsOnSeeds_iff_every_nonseed_closed`'s forward
    direction, named because it is the sentence instances quote against
    their defeated-`StandsOnSeeds` witnesses. -/
theorem unclosed_member_defeats_standsOnSeeds (wellFormed : Payload → Bool) (labelOf : Payload → Label)
    (closureOk : Payload → Bool) (P : Policy Signer) (σ : EvidenceRecord Signer Label)
    (as : List (Node Payload)) (m : Node Payload) (hmem : m ∈ parts as) (hnotSeed : m.seed? = false)
    (hnc : classify wellFormed labelOf closureOk P σ m ≠ .closed) :
    ¬ StandsOnSeeds wellFormed labelOf closureOk P σ as :=
  fun hstands =>
    hnc ((standsOnSeeds_iff_every_nonseed_closed wellFormed labelOf closureOk P σ as).mp hstands m hmem hnotSeed)

/-- Every `closed` part `as` stands on carries a policy-admitted
    corroboration **targeting that member** enumerated in `basis as` — the
    derived-species half of the two-species story. The conclusion is pinned to `m` through `m.id`,
    which is what an `Item` targets (`Evidence.Node.id`): an unrelated
    corroboration sitting elsewhere in the basis does not discharge it. -/
theorem closed_carries_corroboration_in_basis (wellFormed : Payload → Bool) (labelOf : Payload → Label)
    (closureOk : Payload → Bool) (P : Policy Signer) (σ : EvidenceRecord Signer Label)
    (as : List (Node Payload)) (m : Node Payload) (hmem : m ∈ parts as)
    (hclosed : classify wellFormed labelOf closureOk P σ m = .closed) :
    ∃ s, Item.corroboration (Label := Label) s m.id ∈ basis wellFormed labelOf closureOk P σ as := by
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

/-- Every `closed` part `as` stands on carries a policy-admitted vouch
    **for that member's own `id` at that member's own label** enumerated in
    `basis as` — the asserted-species half. Stated on the `derived`
    constructor, like `declaration_alone_never_closes`, because the vouched
    label is `labelOf` the member's own payload and only that constructor has
    one; `ground` nodes never classify `closed` (`ground_never_closed`), so
    nothing is lost. -/
theorem closed_carries_vouch_in_basis (wellFormed : Payload → Bool) (labelOf : Payload → Label)
    (closureOk : Payload → Bool) (P : Policy Signer) (σ : EvidenceRecord Signer Label)
    (as : List (Node Payload)) (i : Nat) (payload : Payload) (inputs : List (Node Payload))
    (hmem : Node.derived i payload inputs ∈ parts as)
    (hclosed : classify wellFormed labelOf closureOk P σ (Node.derived i payload inputs) = .closed) :
    ∃ s, Item.vouch s i (labelOf payload) ∈ basis wellFormed labelOf closureOk P σ as := by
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

/-- Packaged enumeration: under `StandsOnSeeds as`, every non-seed part
    `as` stands on is `derived` and carries both evidence species in
    `basis as`, each naming that member: a corroboration targeting its own
    `id`, and a vouch for its own `id` at `labelOf` its own payload.
    `StandsOnSeeds` forces each non-seed member `closed`
    (`standsOnSeeds_iff_every_nonseed_closed`) and a `closed` member is never
    `ground` (`ground_never_closed`), from which both per-member halves above
    apply. This is the "nothing is silently trusted when the roots stand
    on their seeds" display: the enumeration ranges over everything they
    stand on, not just the roots, and a counted item can stand in for another
    member only where the two share an `id` — i.e. are the same principal
    under the model's identity notion, which is exactly what an `Item`
    targets (`Evidence.Node.id`), and over an `Identified` list of roots
    are the same part; the vouch half pins the member's `labelOf`
    payload besides. It uses `StandsOnSeeds` (an unclosed member has no
    counted evidence to enumerate). The root-only reading follows at
    a root `m := a` via `root_mem_parts`. -/
theorem standsOnSeeds_carries_both_species (wellFormed : Payload → Bool) (labelOf : Payload → Label)
    (closureOk : Payload → Bool) (P : Policy Signer) (σ : EvidenceRecord Signer Label)
    (as : List (Node Payload)) (hstands : StandsOnSeeds wellFormed labelOf closureOk P σ as)
    (m : Node Payload) (hmem : m ∈ parts as) (hnotSeed : m.seed? = false) :
    ∃ i payload inputs, m = .derived i payload inputs ∧
      (∃ s, Item.corroboration (Label := Label) s i ∈ basis wellFormed labelOf closureOk P σ as) ∧
      (∃ s, Item.vouch s i (labelOf payload) ∈ basis wellFormed labelOf closureOk P σ as) := by
  have hclosed : classify wellFormed labelOf closureOk P σ m = .closed :=
    (standsOnSeeds_iff_every_nonseed_closed wellFormed labelOf closureOk P σ as).mp hstands m hmem hnotSeed
  cases m with
  | ground i isSeed =>
      exact absurd hclosed (ground_never_closed wellFormed labelOf closureOk P σ i isSeed)
  | derived i payload inputs =>
      refine ⟨i, payload, inputs, rfl, ?_,
        closed_carries_vouch_in_basis wellFormed labelOf closureOk P σ as i payload inputs hmem hclosed⟩
      simpa [Node.id] using
        closed_carries_corroboration_in_basis wellFormed labelOf closureOk P σ as _ hmem hclosed

/-- **`standsOnSeeds_subset_provenanceThreshold`**: `StandsOnSeeds as → ProvenanceThreshold as` —
    standing on the seeds implies the provenance threshold, so the two
    bound an interval. Direct from
    `standsOnSeeds_iff_every_nonseed_closed` and `declaration_alone_never_closes`:
    under `StandsOnSeeds`, every non-seed member classifies `closed`, and a `closed`
    member is never `ground` (`ground_never_closed`) and is established at
    its own `(id, payload)`, which is what the member-wise
    `ProvenanceThreshold` asks for, with no detour through `basis`. -/
theorem standsOnSeeds_subset_provenanceThreshold (wellFormed : Payload → Bool) (labelOf : Payload → Label)
    (closureOk : Payload → Bool) (P : Policy Signer) (σ : EvidenceRecord Signer Label)
    (as : List (Node Payload)) (hstands : StandsOnSeeds wellFormed labelOf closureOk P σ as) :
    ProvenanceThreshold wellFormed labelOf P σ as := by
  intro m hmem hnotSeed
  have hclosed : classify wellFormed labelOf closureOk P σ m = .closed :=
    (standsOnSeeds_iff_every_nonseed_closed wellFormed labelOf closureOk P σ as).mp hstands m hmem hnotSeed
  cases m with
  | ground i isSeed =>
      exact absurd hclosed (ground_never_closed wellFormed labelOf closureOk P σ i isSeed)
  | derived i payload inputs =>
      exact ⟨i, payload, inputs, rfl,
        (declaration_alone_never_closes wellFormed labelOf closureOk P σ i payload inputs hclosed).1⟩

-- ===========================================================================
-- Non-vacuity (the generic satisfiability-sense pattern)
-- ===========================================================================

/-- A policy admitting no vouchers at all forbids every non-seed `StandsOnSeeds`:
    establishment always requires an admitted vouch, so no non-seed node can
    classify `closed`, and `standsOnSeeds_iff_every_nonseed_closed` then forces
    every list of roots standing on a non-seed part out of `StandsOnSeeds`. -/
theorem no_vouchers_no_standsOnSeeds (wellFormed : Payload → Bool) (labelOf : Payload → Label)
    (closureOk : Payload → Bool) (P : Policy Signer) (σ : EvidenceRecord Signer Label)
    (hempty : ∀ s, P.admittedVoucher s = false)
    (as : List (Node Payload)) (m : Node Payload) (hmem : m ∈ parts as)
    (hnotSeed : m.seed? = false) :
    ¬ StandsOnSeeds wellFormed labelOf closureOk P σ as := by
  intro hstands
  have hclosed : classify wellFormed labelOf closureOk P σ m = .closed :=
    (standsOnSeeds_iff_every_nonseed_closed wellFormed labelOf closureOk P σ as).mp hstands m
      hmem hnotSeed
  cases m with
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

/-- **`provenanceThreshold_not_standsOnSeeds`**: a concrete node inside
    `ProvenanceThreshold` but outside `StandsOnSeeds`, so
    `standsOnSeeds_subset_provenanceThreshold` is a proper containment, and
    the interval between the threshold and standing on the seeds has
    interior.

    The witness `a := .derived 1 () []` is the only member of its own
    closure (`inputs = []`) and is not a seed (`Node.seed?` on `.derived` is
    always `false`). So it is not the all-seed configuration, where
    `standsOnSeeds_iff_every_nonseed_closed`'s universal holds vacuously and
    `StandsOnSeeds` is already true: the universal is instantiated at `a`
    itself, and the one `.derived` node carries the separation. It holds an
    admitted vouch (`established` is `wellFormed ∧ admitted vouch`, and both
    hold) and fails to close (`closureOk` is `false`, so `classify` lands
    `.vouched`, never `.closed`). `established` is asked at the node's own
    `(id, payload)`. -/
theorem provenanceThreshold_not_standsOnSeeds :
    ∃ (P : Policy Unit) (σ : EvidenceRecord Unit Unit) (a : Node Unit),
      ProvenanceThreshold (fun _ : Unit => true) (fun _ : Unit => ()) P σ [a] ∧
      ¬ StandsOnSeeds (fun _ : Unit => true) (fun _ : Unit => ()) (fun _ : Unit => false) P σ [a] := by
  refine ⟨⟨fun _ => false, fun _ => true⟩, [Item.vouch () 1 ()], Node.derived 1 () [], ?_, ?_⟩
  · intro m hmem hnotSeed
    have hlist : depclosure (Node.derived (Payload := Unit) 1 () []) = [Node.derived 1 () []] := by
      rw [depclosure]; simp
    rw [parts_singleton, hlist, List.mem_singleton] at hmem
    subst hmem
    exact ⟨1, (), [], rfl, by simp [established]⟩
  · refine unclosed_member_defeats_standsOnSeeds (fun _ : Unit => true) (fun _ : Unit => ())
      (fun _ : Unit => false) ⟨fun _ => false, fun _ => true⟩ [Item.vouch () 1 ()]
      [Node.derived 1 () []] (Node.derived 1 () []) (root_mem_parts List.mem_cons_self) rfl ?_
    simp [classify, established, corroborated]

/-- **`provenanceThreshold_interior_climbing`**: a witness partway up the
    interval from `ProvenanceThreshold` to `StandsOnSeeds`, stronger than
    `provenanceThreshold_not_standsOnSeeds` in the two respects that witness
    leaves minimal.

    `closureOk` is not constant: it is `id : Bool → Bool` on a two-node
    payload, `true` for `child` and `false` for `root`. So `child` reaches
    `.closed` and `root` does not, under one `closureOk`, at one `σ` and `P`,
    differing only in which payload is asked, and the interval can be
    climbed.

    `depclosure root` has two members joined by a dependency edge:
    `root := .derived 2 false [child]` names `child` in its own `inputs`, so
    `depclosure root = [root, child]`, and `root`'s own `recClosed` clause is
    discharged by `child`'s classification, the recursive half of `classify`
    that a singleton closure never reaches.

    Both members are established (each carries an admitted vouch keyed to
    its own `id` and `labelOf`) and corroborated (each carries an admitted
    corroboration targeting its own `id`), so `ProvenanceThreshold` holds at
    both, and `closureOk` is the one conjunct that tells `root` and `child`
    apart: `child` passes it and reaches `.closed`; `root` is established,
    corroborated and recursively closed (`child` being closed), fails
    `closureOk` alone, and lands `.vouched`.

    **The gap is a count**: `openSurface` at this witness is exactly
    `[root]`, `child` being filtered out because it closed, and nothing else
    in the closure. `root` is the member that meets the threshold while
    failing to close, the gap at size 1.

    `provenanceThreshold_not_standsOnSeeds`'s singleton witness is the
    minimal case: no composition, `closureOk` constantly `false`. This
    theorem adds composition, with one member closed and the other not,
    which is what climbing the interval means. -/
theorem provenanceThreshold_interior_climbing :
    ∃ (P : Policy Unit) (σ : EvidenceRecord Unit Unit) (a : Node Bool),
      ProvenanceThreshold (fun _ : Bool => true) (fun _ : Bool => ()) P σ [a] ∧
      ¬ StandsOnSeeds (fun _ : Bool => true) (fun _ : Bool => ()) id P σ [a] ∧
      openSurface (fun _ : Bool => true) (fun _ : Bool => ()) id P σ [a] =
        [Node.derived 2 false [Node.derived 1 true []]] := by
  have hlist :
      depclosure (Node.derived (Payload := Bool) 2 false [Node.derived 1 true []]) =
        [Node.derived 2 false [Node.derived 1 true []], Node.derived 1 true []] := by
    rw [depclosure]; simp [depclosure]
  refine ⟨⟨fun _ => true, fun _ => true⟩,
    [Item.vouch () 1 (), Item.corroboration () 1, Item.vouch () 2 (), Item.corroboration () 2],
    Node.derived 2 false [Node.derived 1 true []], ?_, ?_, ?_⟩
  · intro m hmem hnotSeed
    rw [parts_singleton, hlist] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hmem | hmem
    · subst hmem
      exact ⟨2, false, [Node.derived 1 true []], rfl, by simp [established]⟩
    · subst hmem
      exact ⟨1, true, [], rfl, by simp [established]⟩
  · refine unclosed_member_defeats_standsOnSeeds (fun _ : Bool => true) (fun _ : Bool => ()) id
      ⟨fun _ => true, fun _ => true⟩
      [Item.vouch () 1 (), Item.corroboration () 1, Item.vouch () 2 (), Item.corroboration () 2]
      [Node.derived 2 false [Node.derived 1 true []]] (Node.derived 2 false [Node.derived 1 true []])
      (root_mem_parts List.mem_cons_self) rfl ?_
    simp [classify, established, corroborated]
  · simp only [openSurface, parts_singleton, hlist]
    simp [classify, established, corroborated, Node.id]

/-- **`distance_interior_climbing`**: at `provenanceThreshold_interior_climbing`'s
    two-node witness — threshold met (`ProvenanceThreshold`), not standing
    on its seeds (`¬ StandsOnSeeds`) — the distance remaining is exactly **one**. `openSurface`
    there is `[root]` (that theorem's third conjunct); `root` is `vouched`
    (established via its own vouch and corroboration, recursively closed
    through `child`, failing only `closureOk`), so `distance`'s filter keeps
    it alone: a two-node artifact past the threshold and short of standing
    on its seeds, at distance exactly one. -/
theorem distance_interior_climbing :
    distance (fun _ : Bool => true) (fun _ : Bool => ()) id
      ⟨fun _ => true, fun _ => true⟩
      [Item.vouch () 1 (), Item.corroboration () 1, Item.vouch () 2 (), Item.corroboration () 2]
      [Node.derived 2 false [Node.derived 1 true []]] = 1 := by
  have hlist :
      depclosure (Node.derived (Payload := Bool) 2 false [Node.derived 1 true []]) =
        [Node.derived 2 false [Node.derived 1 true []], Node.derived 1 true []] := by
    rw [depclosure]; simp [depclosure]
  have hsurf :
      openSurface (fun _ : Bool => true) (fun _ : Bool => ()) id
        ⟨fun _ => true, fun _ => true⟩
        [Item.vouch () 1 (), Item.corroboration () 1, Item.vouch () 2 (), Item.corroboration () 2]
        [Node.derived 2 false [Node.derived 1 true []]] =
        [Node.derived 2 false [Node.derived 1 true []]] := by
    simp only [openSurface, parts_singleton, hlist]
    simp [classify, established, corroborated, Node.id]
  simp only [distance, hsurf]
  simp [classify, established, corroborated, Node.id, card, nub]

-- ===========================================================================
-- Growing evidence — closure's monotonicity, read over a closure
-- ===========================================================================

/-! As the evidence record grows, closure only spreads (`closedClaim_monotone`),
and every fact below is that one monotonicity read over everything a list
of roots stands on. `StandsOnSeeds`, once reached, persists. The basis, the evidence the
verdicts rest on, only grows. The open surface, the parts not closed, only
contracts, and so its size only falls. The distance alone can rise, and the
reason is exhibited: it counts a bucket a part can enter as evidence grows.
Growth is the evidence record's own, inclusion (`Factoring.Incl`). -/

/-- **`StandsOnSeeds` persists** as the evidence record grows: under it every
    non-seed part the roots stand on is closed (`standsOnSeeds_iff_every_nonseed_closed`),
    and closure is monotone (`closedClaim_monotone`). -/
theorem standsOnSeeds_mono_evidence (wellFormed : Payload → Bool) (labelOf : Payload → Label)
    (closureOk : Payload → Bool) (P : Policy Signer) :
    Monotone (inclGrowth (Item Signer Label))
      (fun σ as => StandsOnSeeds wellFormed labelOf closureOk P σ as) :=
  fun σ σ' as hstands hg => (standsOnSeeds_iff_every_nonseed_closed wellFormed labelOf closureOk P σ' as).mpr
    fun m hmem hnotseed => closedClaim_monotone wellFormed labelOf closureOk P σ σ' m
      ((standsOnSeeds_iff_every_nonseed_closed wellFormed labelOf closureOk P σ as).mp hstands m hmem hnotseed) hg

/-- **Standing endures along the evidence record.** A corollary of the
    oracle line along the growth, `Factoring.non_crossing_hidden_oracle_G`.
    With the roots, checks and policy fixed, the claim that the roots stand
    on their seeds reads the evidence record alone, so it is determined, and
    it persists as the record grows (`standsOnSeeds_mono_evidence`); the line
    then gives it an enduring scheme at the oracle over the evidence
    record's growth, inclusion, read through the identity, which binds and
    so is cohesive (`Factoring.cohesive_of_binding`). -/
theorem standsOnSeeds_enduring {X : Type} (wellFormed : Payload → Bool)
    (labelOf : Payload → Label) (closureOk : Payload → Bool) (P : Policy Signer)
    (as : List (Node Payload)) :
    Factoring.Verifiable Factoring.oracle () id
      (inclGrowth (Item Signer Label)).grow
      (fun σ (_ : X) => StandsOnSeeds wellFormed labelOf closureOk P σ as) :=
  (Factoring.non_crossing_hidden_oracle_G id
    (Factoring.cohesive_of_binding _ fun _ _ h => h) _).mpr
    ⟨fun _ _ _ => Iff.rfl, fun σ σ' _ h hg =>
      standsOnSeeds_mono_evidence wellFormed labelOf closureOk P σ σ' as h hg⟩

/-- **Standing on the seeds passes to fewer roots.** Standing on the seeds is
    antitone in the roots: when a list of roots stands on its seeds, so does
    every list drawn from it. It is not monotone in them: a root added later
    can leave parts open until its own evidence arrives. -/
theorem standsOnSeeds_of_subset (wellFormed : Payload → Bool) (labelOf : Payload → Label)
    (closureOk : Payload → Bool) (P : Policy Signer) (σ : EvidenceRecord Signer Label)
    {as bs : List (Node Payload)} (hsub : bs ⊆ as)
    (h : StandsOnSeeds wellFormed labelOf closureOk P σ as) :
    StandsOnSeeds wellFormed labelOf closureOk P σ bs :=
  (standsOnSeeds_iff_every_nonseed_closed wellFormed labelOf closureOk P σ bs).mpr fun m hm =>
    (standsOnSeeds_iff_every_nonseed_closed wellFormed labelOf closureOk P σ as).mp h m
      (parts_subset_of_subset hsub hm)

/-- **The provenance threshold persists** as the evidence record grows: a
    part established stays established, its well-formedness unchanged and
    its admitted vouch still on record (`established_iff`, `names_mono`). -/
theorem provenanceThreshold_mono_evidence (wellFormed : Payload → Bool)
    (labelOf : Payload → Label) (P : Policy Signer) :
    Monotone (inclGrowth (Item Signer Label))
      (fun σ as => ProvenanceThreshold wellFormed labelOf P σ as) :=
  fun σ σ' _ h hg m hm hns =>
    let ⟨i, p, xs, he, hest⟩ := h m hm hns
    let ⟨hwf, s, hs⟩ := (established_iff wellFormed labelOf P σ i p xs).mp hest
    ⟨i, p, xs, he, (established_iff wellFormed labelOf P σ' i p xs).mpr ⟨hwf, s, names_mono hg hs⟩⟩

/-- **The basis grows** as the evidence record grows: an item counted in the
    basis stays counted. A counted corroboration witnesses a part's
    closure, which persists (`closedClaim_monotone`); a counted vouch witnesses
    a part's establishment, a test for an admitted entry on record, which
    persists too (`any_persists`). -/
theorem basis_mono_evidence (wellFormed : Payload → Bool) (labelOf : Payload → Label)
    (closureOk : Payload → Bool) (P : Policy Signer) (e : Item Signer Label) :
    Monotone (inclGrowth (Item Signer Label))
      (fun σ as => e ∈ basis wellFormed labelOf closureOk P σ as) := by
  intro σ σ' as he hg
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
    (hg : Incl σ σ') (as : List (Node Payload)) :
    ∀ m ∈ openSurface wellFormed labelOf closureOk P σ' as, m ∈ openSurface wellFormed labelOf closureOk P σ as := by
  intro m hmem
  simp only [openSurface, List.mem_filter] at hmem ⊢
  obtain ⟨hmemDC, hnc'⟩ := hmem
  refine ⟨hmemDC, ?_⟩
  by_cases hnc : classify wellFormed labelOf closureOk P σ m = .closed
  · have hc' : classify wellFormed labelOf closureOk P σ' m = .closed :=
      closedClaim_monotone wellFormed labelOf closureOk P σ σ' m hnc hg
    exact absurd hc' (by simpa using hnc')
  · simp [hnc]

/-- Step lemma for the cardinality corollary below: filtering the same list
    by two Bool predicates related by a pointwise implication yields a
    `Sublist`, not just a `Subset`. A sublist is stronger than a subset: it
    also bounds the list's length, counted with multiplicity.
    `Sublist` tracks position, not just membership, and filtering the one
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
    {σ σ' : EvidenceRecord Signer Label} (hg : Incl σ σ') (as : List (Node Payload)) :
    card (openSurface wellFormed labelOf closureOk P σ' as) ≤
      card (openSurface wellFormed labelOf closureOk P σ as) :=
  card_le_of_subset (openSurface_anti_evidence wellFormed labelOf closureOk P hg as)

/-- **`distance_not_anti_evidence`**: `distance` is not antitone in the
    evidence record, unlike the open surface, which only shrinks as `σ`
    grows (`openSurface_anti_evidence`, `card_openSurface_anti_evidence`).
    `vouched` is not a monotone filter of `σ` the way `¬ .closed` is: a
    member can gain an admitted vouch as `σ` grows and move out of
    `anonymous` (uncounted) into `vouched` (counted), so `distance` can
    rise though the surface it is drawn from never grows. Witness: a single
    non-seed node whose `wellFormed` always passes and whose `closureOk` always
    fails. At `σ = []` it has no vouch — `established = false`, so it
    classifies `anonymous` and `distance = 0`. Growing to `σ' = [vouch
    1]` (`Incl [] σ'` holds vacuously) establishes it while
    `closureOk` still fails, so it classifies `vouched` and `distance =
    1`. `distance σ' [a] ≤ distance σ [a]` fails: `1 ≤ 0` is false. -/
theorem distance_not_anti_evidence :
    ∃ (P : Policy Unit) (σ σ' : EvidenceRecord Unit Unit) (a : Node Unit),
      Incl σ σ' ∧
      distance (fun _ : Unit => true) (fun _ : Unit => ()) (fun _ : Unit => false) P σ [a] <
        distance (fun _ : Unit => true) (fun _ : Unit => ()) (fun _ : Unit => false) P σ' [a] := by
  have hdc : depclosure (Node.derived (Payload := Unit) 1 () []) = [Node.derived 1 () []] := by
    rw [depclosure]; simp
  refine ⟨⟨fun _ => true, fun _ => true⟩, [], [Item.vouch () 1 ()],
    Node.derived 1 () [], ?_, ?_⟩
  · intro e he; simp at he
  · have h0 :
        distance (fun _ : Unit => true) (fun _ : Unit => ()) (fun _ : Unit => false)
          ⟨fun _ => true, fun _ => true⟩ ([] : EvidenceRecord Unit Unit) [Node.derived 1 () []] = 0 := by
      simp [distance, openSurface, hdc, classify, established, card, nub]
    have h1 :
        distance (fun _ : Unit => true) (fun _ : Unit => ()) (fun _ : Unit => false)
          ⟨fun _ => true, fun _ => true⟩ [Item.vouch () 1 ()] [Node.derived 1 () []] = 1 := by
      simp [distance, openSurface, hdc, classify, established, card, nub]
    rw [h0, h1]
    decide

/-- **`distance_le_card_openSurface_anti_evidence`**: what holds in place of
    the antitone claim refuted above: `distance` at the grown record is
    bounded by the open surface's size (its distinct parts) at the earlier
    one. `distance σ' a` counts the distinct parts of a filter of
    `openSurface σ' a`, so no more than that surface's own distinct parts
    (`card_le_of_subset`), and those are no more than `openSurface σ as`'s
    (`card_openSurface_anti_evidence`, the antitone quantity, which
    `distance_not_anti_evidence` shows `distance` itself is not). -/
theorem distance_le_card_openSurface_anti_evidence [DecidableEq Payload]
    (wellFormed : Payload → Bool) (labelOf : Payload → Label) (closureOk : Payload → Bool)
    (P : Policy Signer) {σ σ' : EvidenceRecord Signer Label} (hg : Incl σ σ') (as : List (Node Payload)) :
    distance wellFormed labelOf closureOk P σ' as ≤ card (openSurface wellFormed labelOf closureOk P σ as) :=
  Nat.le_trans (card_le_of_subset fun _ hx => (List.mem_filter.mp hx).1)
    (card_openSurface_anti_evidence wellFormed labelOf closureOk P hg as)

-- ===========================================================================
-- Distance at the threshold — the node-wise `ProvenanceThreshold` pins `distance`
-- to a plain count, and makes it antitone where it is not antitone in
-- general
-- ===========================================================================

/-- Step lemma: a non-seed `derived` node that is established and does not
    close is `vouched` — the direct reading of `classify`'s cascade with
    `est` fixed `true`, so the only remaining branch-point is
    `closureOk ∧ corroborated ∧ recClosed`, which `hnc` rules out of the
    `.closed` side. Mirrors `Evidence.declaration_alone_never_closes`'s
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

/-- **`distance_eq_nonseed_surface_of_provenanceThreshold`**: at the threshold,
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
theorem distance_eq_nonseed_surface_of_provenanceThreshold [DecidableEq Payload] (wellFormed : Payload → Bool) (labelOf : Payload → Label)
    (closureOk : Payload → Bool) (P : Policy Signer) (σ : EvidenceRecord Signer Label) (as : List (Node Payload))
    (hThr : ProvenanceThreshold wellFormed labelOf P σ as) :
    distance wellFormed labelOf closureOk P σ as =
      card ((openSurface wellFormed labelOf closureOk P σ as).filter fun m => !m.seed?) := by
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
    obtain ⟨i, payload, inputs, heq, hest⟩ := hThr m hmemDC hnotSeed
    subst heq
    have hnc' : classify wellFormed labelOf closureOk P σ (Node.derived i payload inputs) ≠ .closed := by
      simpa using hnc
    have hatt := vouched_of_established_not_closed wellFormed labelOf closureOk P σ i payload inputs hest hnc'
    simp [hatt, hnotSeed]

/-- Step lemma: `distance` is the distinct count of `parts as` filtered by
    `= .vouched` directly, bypassing `openSurface`'s own `≠ .closed`
    filter — sound because `vouched` and `closed` are two distinct
    `Bucket` constructors, so `vouched` already implies `≠ closed`
    unconditionally (`classify_exhaustive`'s case split), independent of any
    threshold hypothesis. `List.filter_filter` collapses the two filters into
    one over the same source list, which is what the growth argument below
    needs a single `Sublist` step over. -/
private theorem distance_eq_parts_filter_vouched [DecidableEq Payload] (wellFormed : Payload → Bool) (labelOf : Payload → Label)
    (closureOk : Payload → Bool) (P : Policy Signer) (σ : EvidenceRecord Signer Label) (as : List (Node Payload)) :
    distance wellFormed labelOf closureOk P σ as =
      card ((parts as).filter fun m => decide (classify wellFormed labelOf closureOk P σ m = .vouched)) := by
  have hstep : ∀ m : Node Payload,
      (decide (classify wellFormed labelOf closureOk P σ m = .vouched) &&
        !decide (classify wellFormed labelOf closureOk P σ m = .closed)) =
        decide (classify wellFormed labelOf closureOk P σ m = .vouched) := by
    intro m
    rcases classify_exhaustive wellFormed labelOf closureOk P σ m with h | h | h | h <;> simp [h]
  simp only [distance, openSurface, List.filter_filter, hstep]

/-- **`distance_anti_evidence_of_provenanceThreshold`**: from the threshold,
    growth only ever decreases `distance`: the antitone claim that fails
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
    fixed list `parts as`, which `filter_sublist_of_pointwise_imp` turns
    into a `Sublist`, hence an inclusion and a bound on distinct counts
    (`card_le_of_subset`; `distance_eq_parts_filter_vouched` reduces both sides to that
    same shape first). This is a different proof route than
    `openSurface_anti_evidence`'s (which tracks the surface, not the
    count), though both rest on closure's monotonicity. -/
theorem distance_anti_evidence_of_provenanceThreshold [DecidableEq Payload] (wellFormed : Payload → Bool) (labelOf : Payload → Label)
    (closureOk : Payload → Bool) (P : Policy Signer) {σ σ' : EvidenceRecord Signer Label}
    (hg : Incl σ σ') (as : List (Node Payload))
    (hThr : ProvenanceThreshold wellFormed labelOf P σ as) :
    distance wellFormed labelOf closureOk P σ' as ≤ distance wellFormed labelOf closureOk P σ as := by
  rw [distance_eq_parts_filter_vouched, distance_eq_parts_filter_vouched]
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
  obtain ⟨i, payload, inputs, heq, hest⟩ := hThr m hmem hnotSeed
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
    `StandsOnSeeds` shape `Evidence.SuretyLite` also exhibits, so the core's
    witnesses here and in `Evidence.Realization` do not depend on that
    instance package. -/
def wNode : Node Unit := .derived 1 () [Node.ground 0 true]

def wPolicy : Policy Unit := ⟨fun _ => true, fun _ => true⟩
def wEvidence : EvidenceRecord Unit Unit := [.vouch () 1 (), .corroboration () 1]
def wWellFormed : Unit → Bool := fun _ => true
def wLabelOf : Unit → Unit := fun _ => ()
def wClosureOk : Unit → Bool := fun _ => true

theorem wNode_standsOnSeeds : StandsOnSeeds wWellFormed wLabelOf wClosureOk wPolicy wEvidence [wNode] := by
  apply (standsOnSeeds_iff_every_nonseed_closed wWellFormed wLabelOf wClosureOk wPolicy wEvidence [wNode]).mpr
  intro m hmem hnotseed
  have hlist : depclosure wNode = [Node.derived 1 () [Node.ground 0 true], Node.ground 0 true] := by
    show depclosure (Node.derived 1 () [Node.ground 0 true]) = _
    rw [depclosure]; simp [depclosure]
  rw [parts_singleton, hlist] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · simp [Evidence.classify, established, corroborated, wWellFormed, wLabelOf, wClosureOk,
      wPolicy, wEvidence, Node.id, Node.seed?]
  · simp [Node.seed?] at hnotseed

end Nonvacuity

-- ===========================================================================
-- Strictness of the per-member accounting conclusions
-- ===========================================================================

/-! The completeness theorems above name the member they speak about: the
counted corroboration targets that member's own id. At real data the pin is
extracted below, so a statement that stopped naming its member would no
longer prove it. -/

section Strictness

/-- The pin, extracted at real data: over `wNode`'s `StandsOnSeeds` closure the
    counted corroboration names `wNode`'s own id:
    `standsOnSeeds_carries_both_species` firing on a real instance. -/
theorem standsOnSeeds_pins_to_its_member :
    ∃ s, Item.corroboration (Label := Unit) s wNode.id ∈
      basis wWellFormed wLabelOf wClosureOk wPolicy wEvidence [wNode] := by
  obtain ⟨i, _payload, _inputs, hm, hcorr, _⟩ :=
    standsOnSeeds_carries_both_species wWellFormed wLabelOf wClosureOk wPolicy wEvidence [wNode]
      wNode_standsOnSeeds wNode (root_mem_parts List.mem_cons_self) (by simp [wNode, Node.seed?])
  have hid : wNode.id = i := by rw [hm]; rfl
  rw [hid]
  exact hcorr

end Strictness

-- ===========================================================================
-- Admitted-set invariance of open surface and landmarks
-- ===========================================================================

/-- The open surface depends only on the set of policy-admitted items in `σ`. -/
theorem openSurface_eq_of_admitted_iff (wellFormed : Payload → Bool) (labelOf : Payload → Label)
    (closureOk : Payload → Bool) (P : Policy Signer) {σ₁ σ₂ : EvidenceRecord Signer Label}
    (h : ∀ e, e.admitted P = true → (e ∈ σ₁ ↔ e ∈ σ₂)) (as : List (Node Payload)) :
    openSurface wellFormed labelOf closureOk P σ₁ as =
      openSurface wellFormed labelOf closureOk P σ₂ as := by
  unfold openSurface
  congr 1
  funext m
  rw [classify_eq_of_admitted_iff wellFormed labelOf closureOk P h m]

/-- Standing on seeds depends only on the set of policy-admitted items in `σ`. -/
theorem standsOnSeeds_iff_of_admitted_iff (wellFormed : Payload → Bool) (labelOf : Payload → Label)
    (closureOk : Payload → Bool) (P : Policy Signer) {σ₁ σ₂ : EvidenceRecord Signer Label}
    (h : ∀ e, e.admitted P = true → (e ∈ σ₁ ↔ e ∈ σ₂)) (as : List (Node Payload)) :
    StandsOnSeeds wellFormed labelOf closureOk P σ₁ as ↔
      StandsOnSeeds wellFormed labelOf closureOk P σ₂ as := by
  rw [StandsOnSeeds, StandsOnSeeds, openSurface_eq_of_admitted_iff wellFormed labelOf closureOk P h]

/-- The provenance threshold depends only on the set of policy-admitted items in `σ`. -/
theorem provenanceThreshold_iff_of_admitted_iff (wellFormed : Payload → Bool)
    (labelOf : Payload → Label) (P : Policy Signer) {σ₁ σ₂ : EvidenceRecord Signer Label}
    (h : ∀ e, e.admitted P = true → (e ∈ σ₁ ↔ e ∈ σ₂)) (as : List (Node Payload)) :
    ProvenanceThreshold wellFormed labelOf P σ₁ as ↔
      ProvenanceThreshold wellFormed labelOf P σ₂ as := by
  unfold ProvenanceThreshold
  constructor <;> intro hp m hm hs
  · obtain ⟨i, p, xs, heq, hest⟩ := hp m hm hs
    exact ⟨i, p, xs, heq, by rwa [← established_eq_of_admitted_iff wellFormed labelOf P h i p]⟩
  · obtain ⟨i, p, xs, heq, hest⟩ := hp m hm hs
    exact ⟨i, p, xs, heq, by rwa [established_eq_of_admitted_iff wellFormed labelOf P h i p]⟩

end Evidence

/-! ## The witness closure is identified -/

example : Evidence.Identified [Evidence.wNode] := by decide +kernel
