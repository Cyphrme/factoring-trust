import Evidence.Accounting

/-!
# Evidence.Grounding — the seeds are the least the open surface can be

**Rank: structures (3), the evidence record.** Grounding is this
structure's own theorem, the floor under the grades: it reads the
determination face of the foundation (`Factoring.determination_face`, a
seed's binding claim is undetermined, so it owes a witness no scheme
discharges) and the grades and landmarks of `Evidence.Accounting`, and it
contributes what no lower rank gives, an order theory over the evidence
record: the seeds are the least the open surface can be, evidence reaches
exactly the seeds, and the parts still owed fall to zero when it does.
Its results are theorems of this structure; the grade link names the maps'
calculus only to say which closing check the domain uses
(`Effective.Language.owesNothing_forced`).

Grounding in its stronger form. Its necessity half: no evidence record
removes a seed from the open surface (`seed_mem_openSurface`, in
`Evidence.Accounting`), and no snapshot scheme verifies a seed's binding
claim when it is undetermined (`determination_face`). This module
proves the other half: the seeds are
also attainable. Some evidence record brings a list of roots to stand on its
seeds exactly when every leaf it stands on is a declared seed, every
derived part passes the domain's admission and closing checks, and, if it
has a derived part at all, the policy admits a voucher and a corroborator
(`attainable_iff`). So the seeds are the least the open surface can be,
when some evidence brings the roots there (`seeds_least`).

## The weakest link

A part passes its own checks when it is derived, established, passes the
domain's closing check and is corroborated (`localOk`); nothing about its
inputs. A part is closed exactly when it is not a seed and everything
beneath it is a seed or passes its own checks
(`closed_iff_weakest_link`): being closed fails at the weakest member. So a list of roots stands on its seeds
exactly when every root's own grade is closed or the root is itself a seed
(`standsOnSeeds_iff_closed_or_seed`). Establishment has no weakest link: a
root can be established over an input that is not, so the provenance
threshold is not read off the roots (`provenanceThreshold_not_hereditary`).

## The grade link

A domain whose closing check reads a **calculated type**, computed from
the payload rather than declared, gives the weakest link a second reading:
the closing check `owesNothing ty` asks that the payload owe nothing,
`ty p = Factoring.Profile.full`. `closed_iff_owes_nothing` is
`closed_iff_weakest_link` read at that check alone, not a proposition of its
own: `classify` closes a part exactly when every non-seed part beneath it
**owes nothing** by its calculated type and has its **evidence on record**,
an admitted vouch (`established`) and an admitted corroboration
(`corroborated`). Evidence cannot stand in for the type: a part whose
calculated type still owes a watcher is never closed, whatever evidence is
recorded on it, because no evidence changes the type the closing check
reads. The real content is that owing nothing is not merely this domain's
choice of check: among closing checks read off the calculated type alone,
it is the only one sound for enduring verification
(`Effective.Language.owesNothing_forced`) — any other would close a part
whose claim can still fail a condition the type already shows failing.

## Attainability

The evidence record that vouches for and corroborates every derived part
(`fullEvidence`) brings the roots to stand on their seeds whenever their
leaves are seeds and its derived parts pass their checks
(`standsOnSeeds_attainable`). Conversely, when it stands on its seeds every
leaf is a seed, every derived part passes
its checks, and the policy admits whom the evidence needs
(`standsOnSeeds_necessary`). The five conditions `attainable_iff` sets are
independent: every pattern of them is realized, by an artifact, its checks
and a policy (`attainable_conditions_independent`). The provenance threshold
is attainable under the same conditions less the closing check and the
corroborator, by one admitted vouch per derived part (`vouchAll`,
`provenanceThreshold_attainable_iff`).

## Grounding's variant

The number of distinct non-seed parts still open (`owedCount`) never rises
as evidence arrives, at every evidence record (`owedCount_anti`), and it is
zero exactly when the roots stand on their seeds
(`owedCount_eq_zero_iff`). Coming to stand on the seeds is driving it to
zero, which some evidence record does exactly when `attainable_iff`'s
conditions hold.
-/

namespace Evidence

variable {Payload Label Signer : Type} [DecidableEq Label]
variable (wellFormed : Payload → Bool) (labelOf : Payload → Label) (closureOk : Payload → Bool)
  (P : Policy Signer)

/-- A part passes its own checks: it is derived, established, passes the
    domain's closing check, and is corroborated. Nothing about its
    inputs. -/
def localOk (σ : EvidenceRecord Signer Label) : Node Payload → Bool
  | .ground _ _ => false
  | m@(.derived i p _) =>
      established wellFormed labelOf P σ i p && closureOk p && corroborated P σ m

/-- Beneath a seed is the seed alone. -/
theorem seed_depclosure {m : Node Payload} (h : m.seed? = true) : depclosure m = [m] := by
  cases m with
  | ground i s => simp [depclosure]
  | derived i p xs => simp [Node.seed?] at h

/-- **The weakest link.** A part is closed exactly when it is not a seed
    and everything beneath it is a seed or passes its own checks. -/
theorem closed_iff_weakest_link (σ : EvidenceRecord Signer Label) :
    ∀ m : Node Payload, classify wellFormed labelOf closureOk P σ m = .closed ↔
      m.seed? = false ∧
        ∀ n ∈ depclosure m, n.seed? = true ∨ localOk wellFormed labelOf closureOk P σ n = true
  | .ground i s => by
      cases s
      · simp [classify, depclosure, Node.seed?, localOk]
      · simp [classify, Node.seed?]
  | .derived i p inputs => by
      have ih : ∀ q ∈ inputs, (q.seed? = true ∨ classify wellFormed labelOf closureOk P σ q = .closed) ↔
          ∀ n ∈ depclosure q, n.seed? = true ∨ localOk wellFormed labelOf closureOk P σ n = true := by
        intro q hq
        have := closed_iff_weakest_link σ q
        by_cases hs : q.seed? = true
        · simp [hs, seed_depclosure hs]
        · have hs' : q.seed? = false := by simpa using hs
          simp [hs', this]
      have hcl : classify wellFormed labelOf closureOk P σ (.derived i p inputs) = .closed ↔
          (established wellFormed labelOf P σ i p = true ∧ closureOk p = true ∧
            corroborated P σ (.derived i p inputs) = true) ∧
          ∀ q ∈ inputs, q.seed? = true ∨ classify wellFormed labelOf closureOk P σ q = .closed := by
        by_cases he : established wellFormed labelOf P σ i p = true
        · by_cases hc : (closureOk p && corroborated P σ (Node.derived i p inputs) &&
              inputs.attach.all fun q => q.1.seed? ||
                decide (classify wellFormed labelOf closureOk P σ q.1 = .closed)) = true
          · have hc' := hc
            simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
              decide_eq_true_eq] at hc'
            constructor
            · intro _
              exact ⟨⟨he, hc'.1.1, hc'.1.2⟩, fun q hq => hc'.2 ⟨q, hq⟩ (List.mem_attach _ _)⟩
            · intro _
              rw [classify]; simp only [he, hc]; simp
          · constructor
            · intro h; rw [classify] at h; simp only [he, hc] at h; simp at h
            · rintro ⟨⟨_, h2, h3⟩, h4⟩
              exfalso; apply hc
              simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq]
              exact ⟨⟨h2, h3⟩, fun q _ => h4 q.1 q.2⟩
        · have he' : established wellFormed labelOf P σ i p = false := by simpa using he
          constructor
          · intro h; rw [classify] at h; simp [he'] at h
          · rintro ⟨⟨h1, _⟩, _⟩; exact absurd h1 he
      have hdc : ∀ n, n ∈ depclosure (Node.derived i p inputs) ↔
          n = Node.derived i p inputs ∨ ∃ q ∈ inputs, n ∈ depclosure q := by
        intro n
        rw [depclosure, List.mem_cons, List.mem_flatMap]
        constructor
        · rintro (h | ⟨⟨q, hq⟩, _, hn⟩)
          · exact Or.inl h
          · exact Or.inr ⟨q, hq, hn⟩
        · rintro (h | ⟨q, hq, hn⟩)
          · exact Or.inl h
          · exact Or.inr ⟨⟨q, hq⟩, List.mem_attach _ _, hn⟩
      have hself : localOk wellFormed labelOf closureOk P σ (Node.derived i p inputs) = true ↔
          (established wellFormed labelOf P σ i p = true ∧ closureOk p = true ∧
            corroborated P σ (.derived i p inputs) = true) := by
        simp [localOk, Bool.and_eq_true, and_assoc]
      rw [hcl]
      constructor
      · rintro ⟨hloc, hin⟩
        refine ⟨rfl, fun n hn => ?_⟩
        rcases (hdc n).mp hn with rfl | ⟨q, hq, hn'⟩
        · exact Or.inr (hself.mpr hloc)
        · exact (ih q hq).mp (hin q hq) n hn'
      · rintro ⟨_, hall⟩
        have h0 := hall _ ((hdc _).mpr (Or.inl rfl))
        have hloc : localOk wellFormed labelOf closureOk P σ (Node.derived i p inputs) = true := by
          rcases h0 with h0 | h0
          · simp [Node.seed?] at h0
          · exact h0
        exact ⟨hself.mp hloc, fun q hq =>
          (ih q hq).mpr fun n hn => hall n ((hdc n).mpr (Or.inr ⟨q, hq, hn⟩))⟩
termination_by m => sizeOf m
decreasing_by
  all_goals simp_wf
  all_goals have := List.sizeOf_lt_of_mem hq
  all_goals omega

/-- The closing check read off a calculated type: the payload owes
    nothing. -/
def owesNothing (ty : Payload → Factoring.Profile) (p : Payload) : Bool :=
  decide (ty p = Factoring.Profile.full)

/-- **The grade link.** `classify` closes a part exactly when every
    non-seed part beneath it owes nothing by its calculated type (`ty`
    reads `Factoring.Profile.full`) and has its evidence on record: an
    admitted vouch (`established`) and an admitted corroboration
    (`corroborated`). It restates `closed_iff_weakest_link` for the closing
    check `owesNothing ty`, reading `localOk`'s conjunction apart into the
    type and the evidence. -/
theorem closed_iff_owes_nothing (ty : Payload → Factoring.Profile) (P : Policy Signer)
    (σ : EvidenceRecord Signer Label) (m : Node Payload) :
    classify wellFormed labelOf (owesNothing ty) P σ m = .closed ↔
      m.seed? = false ∧ ∀ n ∈ depclosure m, n.seed? = true ∨
        ∃ i p xs, n = .derived i p xs ∧ ty p = Factoring.Profile.full ∧
          established wellFormed labelOf P σ i p = true ∧ corroborated P σ n = true := by
  rw [closed_iff_weakest_link]
  apply and_congr Iff.rfl
  apply forall_congr'; intro n; apply forall_congr'; intro _
  apply or_congr Iff.rfl
  cases n with
  | ground i s => simp [localOk]
  | derived i p xs =>
      simp only [localOk, owesNothing, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨⟨he, hb⟩, hc⟩; exact ⟨i, p, xs, rfl, hb, he, hc⟩
      · rintro ⟨i', p', xs', h, hb, he, hc⟩
        cases h; exact ⟨⟨he, hb⟩, hc⟩

/-- **Standing on the seeds is read off the roots' own grades.** A list of
    roots stands on its seeds exactly when every root is itself closed or a
    declared seed: being closed is a weakest-link grade, so a root's own
    verdict already reads every part beneath it. -/
theorem standsOnSeeds_iff_closed_or_seed (σ : EvidenceRecord Signer Label)
    (as : List (Node Payload)) :
    StandsOnSeeds wellFormed labelOf closureOk P σ as ↔
      ∀ a ∈ as, classify wellFormed labelOf closureOk P σ a = .closed ∨ a.seed? = true := by
  rw [standsOnSeeds_iff_every_nonseed_closed]
  constructor
  · intro h a ha
    by_cases hs : a.seed? = true
    · exact Or.inr hs
    · exact Or.inl (h a (root_mem_parts ha) (by simpa using hs))
  · intro h m hm hns
    obtain ⟨a, ha, hma⟩ := mem_parts.mp hm
    rcases h a ha with hc | hs
    · obtain ⟨_, hall⟩ := (closed_iff_weakest_link wellFormed labelOf closureOk P σ a).mp hc
      refine (closed_iff_weakest_link wellFormed labelOf closureOk P σ m).mpr ⟨hns, fun n hn => ?_⟩
      exact hall n (depclosure_mono a m hma hn)
    · rw [seed_depclosure hs] at hma
      simp at hma; subst hma; simp [hs] at hns

/-- **The threshold is not read off the roots.** Standing on the seeds is
    (`standsOnSeeds_iff_closed_or_seed`), because being closed is a
    weakest-link grade; establishment is a part's own, so a root can be
    established while a part it stands on is not, and the provenance
    threshold must range over everything the roots stand on. The example is one
    established root over one unestablished input. -/
theorem provenanceThreshold_not_hereditary :
    ∃ (P : Policy Unit) (σ : EvidenceRecord Unit Unit) (i : Nat) (xs : List (Node Unit)),
      established (fun _ : Unit => true) (fun _ : Unit => ()) P σ i () = true ∧
        ¬ ProvenanceThreshold (fun _ : Unit => true) (fun _ : Unit => ()) P σ
          [.derived i () xs] := by
  refine ⟨⟨fun _ => true, fun _ => true⟩, [.vouch () 1 ()], 1, [.derived 2 () []],
    by decide, fun h => ?_⟩
  obtain ⟨_, _, _, he, hest⟩ := h (.derived 2 () []) (by simp [depclosure]) rfl
  cases he
  revert hest
  decide

/-- **Grades only rise as evidence arrives.** Along the evidence record's
    growth by inclusion, a part's grade never falls in the order
    `anonymous ≤ vouched ≤ closed`, and a seed's grade, `given`, never
    changes. Each test `classify` makes only becomes true with more
    evidence: establishment and corroboration test for an admitted entry on
    record, and closure is monotone (`closedClaim_monotone`). -/
theorem classify_rank_monotone {σ σ' : EvidenceRecord Signer Label} (hg : Factoring.Incl σ σ')
    (m : Node Payload) :
    classify wellFormed labelOf closureOk P σ m ≤ classify wellFormed labelOf closureOk P σ' m := by
  cases m with
  | ground i s => cases s <;> simp [classify, LE.le, Bucket.Le]
  | derived i payload inputs =>
      have hest : established wellFormed labelOf P σ i payload = true →
          established wellFormed labelOf P σ' i payload = true := by
        simp only [established, Bool.and_eq_true_iff]
        exact fun h => ⟨h.1, any_persists hg h.2⟩
      have hng : ∀ τ, classify wellFormed labelOf closureOk P τ (.derived i payload inputs) ≠ .given :=
        fun τ h => by
          have := (given_iff_seed wellFormed labelOf closureOk P τ _).mp h
          simp [Node.seed?] at this
      show Bucket.Le _ _
      rcases classify_exhaustive wellFormed labelOf closureOk P σ (.derived i payload inputs)
        with h | h | h | h
      · exact absurd h (hng σ)
      · rw [h]; exact hng σ'
      · rw [h]
        have he' := hest ((vouched_iff wellFormed labelOf closureOk P σ _).mp h).1
        rcases classify_exhaustive wellFormed labelOf closureOk P σ' (.derived i payload inputs)
          with h' | h' | h' | h'
        · exact absurd h' (hng σ')
        · have hv := (vouched_iff wellFormed labelOf closureOk P σ' (.derived i payload inputs)).mpr
            ⟨he', by rw [h']; decide⟩
          rw [h'] at hv; cases hv
        · exact Or.inl h'
        · exact Or.inr h'
      · rw [h]; exact closedClaim_monotone wellFormed labelOf closureOk P σ σ' _ h hg

/-- The evidence record that vouches for and corroborates every derived
    part `as` stands on, by the signers `s₀` and `s₁`. -/
def fullEvidence (s₀ s₁ : Signer) (as : List (Node Payload)) : EvidenceRecord Signer Label :=
  (parts as).flatMap fun m => match m with
    | .derived i p _ => [.vouch s₀ i (labelOf p), .corroboration s₁ i]
    | .ground _ _ => []

/-- **Standing on the seeds is attainable** when every leaf is a declared seed and
    every derived part passes its checks, by the evidence record that
    vouches for and corroborates every derived part, under a policy
    admitting its voucher and its corroborator. -/
theorem standsOnSeeds_attainable (s₀ s₁ : Signer) (hv : P.admittedVoucher s₀ = true)
    (hc : P.admittedCorroborator s₁ = true) (as : List (Node Payload))
    (hleaf : ∀ m ∈ parts as, ∀ i, m ≠ .ground i false)
    (hchk : ∀ m ∈ parts as, ∀ i p xs, m = .derived i p xs →
      wellFormed p = true ∧ closureOk p = true) :
    StandsOnSeeds wellFormed labelOf closureOk P (fullEvidence labelOf s₀ s₁ as) as := by
  rw [standsOnSeeds_iff_every_nonseed_closed]
  intro m hm hns
  refine (closed_iff_weakest_link wellFormed labelOf closureOk P _ m).2 ⟨hns, fun n hn => ?_⟩
  have hna : n ∈ parts as := depclosure_subset_parts hm hn
  cases n with
  | ground i s =>
      cases s
      · exact absurd rfl (hleaf _ hna i)
      · exact Or.inl rfl
  | derived i p xs =>
      right
      obtain ⟨hwf, hco⟩ := hchk _ hna i p xs rfl
      have hvmem : (Item.vouch s₀ i (labelOf p) : Item Signer Label) ∈
          fullEvidence labelOf s₀ s₁ as :=
        List.mem_flatMap.2 ⟨_, hna, by simp⟩
      have hcmem : (Item.corroboration s₁ i : Item Signer Label) ∈
          fullEvidence labelOf s₀ s₁ as :=
        List.mem_flatMap.2 ⟨_, hna, by simp⟩
      simp only [localOk, established, corroborated, hwf, hco, Bool.true_and, Bool.and_true,
        Bool.and_eq_true, List.any_eq_true]
      exact ⟨⟨_, hvmem, by simp [hv]⟩, ⟨_, hcmem, by simp [hc, Node.id]⟩⟩

/-- **What standing on the seeds needs.** Then every leaf is a
    declared seed, every derived part passes its checks, and, if any derived
    part exists, the policy admits a voucher and a corroborator. -/
theorem standsOnSeeds_necessary (σ : EvidenceRecord Signer Label) (as : List (Node Payload))
    (h : StandsOnSeeds wellFormed labelOf closureOk P σ as) :
    (∀ m ∈ parts as, ∀ i, m ≠ .ground i false) ∧
      (∀ m ∈ parts as, ∀ i p xs, m = .derived i p xs →
        wellFormed p = true ∧ closureOk p = true) ∧
      ((∃ m ∈ parts as, ∃ i p xs, m = Node.derived i p xs) →
        (∃ s, P.admittedVoucher s = true) ∧ (∃ s, P.admittedCorroborator s = true)) := by
  have hT := (standsOnSeeds_iff_every_nonseed_closed wellFormed labelOf closureOk P σ as).1 h
  have hloc : ∀ m ∈ parts as, ∀ i p xs, m = .derived i p xs →
      localOk wellFormed labelOf closureOk P σ (.derived i p xs) = true := by
    rintro m hm i p xs rfl
    have hc := hT _ hm rfl
    have := ((closed_iff_weakest_link wellFormed labelOf closureOk P σ _).1 hc).2 _ (self_mem_depclosure _)
    rcases this with h | h
    · simp [Node.seed?] at h
    · exact h
  refine ⟨?_, ?_, ?_⟩
  · rintro m hm i rfl
    exact ground_never_closed wellFormed labelOf closureOk P σ i false (hT _ hm rfl)
  · intro m hm i p xs he
    have := hloc m hm i p xs he
    simp only [localOk, established, Bool.and_eq_true] at this
    exact ⟨this.1.1.1, this.1.2⟩
  · rintro ⟨m, hm, i, p, xs, he⟩
    have := hloc m hm i p xs he
    simp only [localOk, established, corroborated, Bool.and_eq_true, List.any_eq_true] at this
    obtain ⟨⟨⟨_, ⟨e, -, he1⟩⟩, _⟩, ⟨e', -, he2⟩⟩ := this
    refine ⟨?_, ?_⟩
    · cases e with
      | vouch s t l => simp only [Bool.and_eq_true] at he1; exact ⟨s, he1.1.1⟩
      | corroboration s t => simp at he1
    · cases e' with
      | corroboration s t => simp only [Bool.and_eq_true] at he2; exact ⟨s, he2.1⟩
      | vouch s t l => simp at he2

/-- **Attainability, whole.** Some evidence record brings `as` to stand on
    its seeds exactly when the leaves it stands on are seeds, its derived parts pass their checks,
    and the policy admits whom the evidence needs. -/
theorem attainable_iff (as : List (Node Payload)) :
    (∃ σ : EvidenceRecord Signer Label, StandsOnSeeds wellFormed labelOf closureOk P σ as) ↔
      (∀ m ∈ parts as, ∀ i, m ≠ .ground i false) ∧
        (∀ m ∈ parts as, ∀ i p xs, m = .derived i p xs →
          wellFormed p = true ∧ closureOk p = true) ∧
        ((∃ m ∈ parts as, ∃ i p xs, m = Node.derived i p xs) →
          (∃ s, P.admittedVoucher s = true) ∧ (∃ s, P.admittedCorroborator s = true)) := by
  constructor
  · rintro ⟨σ, h⟩; exact standsOnSeeds_necessary wellFormed labelOf closureOk P σ as h
  · rintro ⟨hleaf, hchk, hpol⟩
    by_cases hd : ∃ m ∈ parts as, ∃ i p xs, m = Node.derived i p xs
    · obtain ⟨⟨s₀, hv⟩, ⟨s₁, hc⟩⟩ := hpol hd
      exact ⟨_, standsOnSeeds_attainable wellFormed labelOf closureOk P s₀ s₁ hv hc as hleaf hchk⟩
    · refine ⟨[], (standsOnSeeds_iff_every_nonseed_closed wellFormed labelOf closureOk P [] as).2 ?_⟩
      intro m hm hns
      cases m with
      | derived i p xs => exact absurd ⟨_, hm, i, p, xs, rfl⟩ hd
      | ground i s =>
          cases s
          · exact absurd rfl (hleaf _ hm i)
          · simp [Node.seed?] at hns

/-- The evidence record that vouches, by `s₀`, for every derived part `as`
    stands on. -/
def vouchAll (s₀ : Signer) (as : List (Node Payload)) : EvidenceRecord Signer Label :=
  (parts as).flatMap fun m => match m with
    | .derived i p _ => [.vouch s₀ i (labelOf p)]
    | .ground _ _ => []

/-- **The provenance threshold, attainable.** Some evidence record brings
    `as` to the provenance threshold exactly when no leaf it stands on is
    anonymous, every derived part is well formed, and, where a part is
    derived, the policy admits a voucher: `attainable_iff` without the
    closing check and the corroborator. The example is `vouchAll`, one
    admitted vouch per derived part. -/
theorem provenanceThreshold_attainable_iff (as : List (Node Payload)) :
    (∃ σ : EvidenceRecord Signer Label, ProvenanceThreshold wellFormed labelOf P σ as) ↔
      (∀ m ∈ parts as, ∀ i, m ≠ .ground i false) ∧
        (∀ m ∈ parts as, ∀ i p xs, m = .derived i p xs → wellFormed p = true) ∧
        ((∃ m ∈ parts as, ∃ i p xs, m = Node.derived i p xs) →
          ∃ s, P.admittedVoucher s = true) := by
  constructor
  · rintro ⟨σ, h⟩
    refine ⟨?_, ?_, ?_⟩
    · rintro m hm i rfl
      obtain ⟨_, _, _, he, _⟩ := h _ hm rfl
      cases he
    · rintro m hm i p xs rfl
      obtain ⟨_, _, _, he, hest⟩ := h _ hm rfl
      cases he
      exact ((established_iff wellFormed labelOf P σ _ _ xs).mp hest).1
    · rintro ⟨m, hm, i, p, xs, rfl⟩
      obtain ⟨_, _, _, he, hest⟩ := h _ hm rfl
      cases he
      obtain ⟨_, s, hs, -⟩ := (established_iff wellFormed labelOf P σ _ _ xs).mp hest
      exact ⟨s, hs⟩
  · rintro ⟨hleaf, hwf, hpol⟩
    by_cases hd : ∃ m ∈ parts as, ∃ i p xs, m = Node.derived i p xs
    · obtain ⟨s₀, hs₀⟩ := hpol hd
      refine ⟨vouchAll labelOf s₀ as, fun m hm hns => ?_⟩
      cases m with
      | ground i s =>
          cases s
          · exact absurd rfl (hleaf _ hm i)
          · simp [Node.seed?] at hns
      | derived i p xs =>
          refine ⟨i, p, xs, rfl, (established_iff wellFormed labelOf P _ i p xs).mpr
            ⟨hwf _ hm i p xs rfl, s₀, hs₀, ?_⟩⟩
          exact List.mem_flatMap.mpr ⟨_, hm, by simp⟩
    · refine ⟨[], fun m hm hns => ?_⟩
      cases m with
      | derived i p xs => exact absurd ⟨_, hm, i, p, xs, rfl⟩ hd
      | ground i s =>
          cases s
          · exact absurd rfl (hleaf _ hm i)
          · simp [Node.seed?] at hns

private theorem dc_leaf :
    depclosure (Node.derived 1 () [Node.ground 0 false] : Node Unit) =
      [Node.derived 1 () [Node.ground 0 false], Node.ground 0 false] := by
  simp [depclosure]

private theorem dc_nil :
    depclosure (Node.derived 1 () [] : Node Unit) = [Node.derived 1 () []] := by
  simp [depclosure]

/-- **The conditions of attainability are independent.** Every pattern of the
    five conditions `attainable_iff` sets is realized, by an artifact, its
    checks and a policy: no anonymous leaf; every derived part well formed;
    every derived part passing its closing check; a voucher admitted, and a
    corroborator admitted, where some part is derived. -/
theorem attainable_conditions_independent (b₁ b₂ b₃ b₄ b₅ : Bool) :
    ∃ (a : Node Unit) (wellFormed closureOk : Unit → Bool) (P : Policy Unit),
      ((∀ m ∈ parts [a], ∀ i : Nat, m ≠ Node.ground i false) ↔ b₁ = true) ∧
      ((∀ m ∈ parts [a], ∀ (i : Nat) (p : Unit) (xs : List (Node Unit)),
          m = Node.derived i p xs → wellFormed p = true) ↔ b₂ = true) ∧
      ((∀ m ∈ parts [a], ∀ (i : Nat) (p : Unit) (xs : List (Node Unit)),
          m = Node.derived i p xs → closureOk p = true) ↔ b₃ = true) ∧
      (((∃ m ∈ parts [a], ∃ i p xs, m = Node.derived i p xs) →
          ∃ s, P.admittedVoucher s = true) ↔ b₄ = true) ∧
      (((∃ m ∈ parts [a], ∃ i p xs, m = Node.derived i p xs) →
          ∃ s, P.admittedCorroborator s = true) ↔ b₅ = true) := by
  refine ⟨if b₁ then .derived 1 () [] else .derived 1 () [.ground 0 false],
    fun _ => b₂, fun _ => b₃, ⟨fun _ => b₅, fun _ => b₄⟩, ?_⟩
  cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;> cases b₅ <;> simp [dc_leaf, dc_nil]

/-- **The seeds are the least the open surface can be, when the roots
    can stand on them.** No evidence record removes a seed, and when some
    record brings the roots to stand on their seeds, some record leaves exactly the
    seeds: the seed set
    is the least open surface, under inclusion, over all evidence records. -/
theorem seeds_least (as : List (Node Payload))
    (hatt : ∃ σ : EvidenceRecord Signer Label, StandsOnSeeds wellFormed labelOf closureOk P σ as) :
    (∀ σ : EvidenceRecord Signer Label, ∀ m ∈ parts as, m.seed? = true →
      m ∈ openSurface wellFormed labelOf closureOk P σ as) ∧
      ∃ σ : EvidenceRecord Signer Label, ∀ m,
        m ∈ openSurface wellFormed labelOf closureOk P σ as ↔ m ∈ parts as ∧ m.seed? = true := by
  refine ⟨fun σ m hm hs => seed_mem_openSurface wellFormed labelOf closureOk P σ as m hm hs, ?_⟩
  obtain ⟨σ, hT⟩ := hatt
  refine ⟨σ, fun m => ⟨fun h => ⟨?_, hT m h⟩, fun ⟨hm, hs⟩ =>
    seed_mem_openSurface wellFormed labelOf closureOk P σ as m hm hs⟩⟩
  simp only [openSurface, List.mem_filter] at h
  exact h.1

/-! ## Grounding's variant -/

/-- **The parts still owed**: the number of distinct non-seed parts on the
    open surface, the open surface less its seeds. -/
def owedCount [DecidableEq Payload] (σ : EvidenceRecord Signer Label) (as : List (Node Payload)) : Nat :=
  card ((openSurface wellFormed labelOf closureOk P σ as).filter fun m => !m.seed?)

/-- **The parts still owed never rise as evidence arrives**, at every
    evidence record. -/
theorem owedCount_anti [DecidableEq Payload] {σ σ' : EvidenceRecord Signer Label}
    (hg : Factoring.Incl σ σ') (as : List (Node Payload)) :
    owedCount wellFormed labelOf closureOk P σ' as ≤ owedCount wellFormed labelOf closureOk P σ as := by
  apply card_le_of_subset
  intro m hm
  simp only [List.mem_filter] at hm ⊢
  exact ⟨openSurface_anti_evidence wellFormed labelOf closureOk P hg as m hm.1, hm.2⟩

/-- **No part is still owed exactly when the roots stand on their
    seeds.** -/
theorem owedCount_eq_zero_iff [DecidableEq Payload] (σ : EvidenceRecord Signer Label)
    (as : List (Node Payload)) :
    owedCount wellFormed labelOf closureOk P σ as = 0 ↔ StandsOnSeeds wellFormed labelOf closureOk P σ as := by
  rw [owedCount, card_eq_zero_iff, List.filter_eq_nil_iff]
  exact ⟨fun h m hm => by simpa using h m hm, fun h m hm => by simp [h m hm]⟩

/-- The count of parts still owed depends only on the set of policy-admitted
    items in `σ`. -/
theorem owedCount_eq_of_admitted_iff [DecidableEq Payload] {σ₁ σ₂ : EvidenceRecord Signer Label}
    (h : ∀ e, e.admitted P = true → (e ∈ σ₁ ↔ e ∈ σ₂)) (as : List (Node Payload)) :
    owedCount wellFormed labelOf closureOk P σ₁ as =
      owedCount wellFormed labelOf closureOk P σ₂ as := by
  rw [owedCount, owedCount, openSurface_eq_of_admitted_iff wellFormed labelOf closureOk P h]

end Evidence
