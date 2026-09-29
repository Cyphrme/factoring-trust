import Core
import Ceiling
import Transport

/-!
# Instance.Identity — the identity ceiling: a hash chain, genesis-bound

The generality witness: a cryptographic identity system whose record is a
hash chain of key events and whose genesis is a single binding commitment.
Instantiates `Ceiling`'s neutral verification ceiling at this domain and
exercises the verifiable case, the determination failure (through the gate),
and the monotonicity failure (split view and freshness); its companion
`Instance.SuretyLite` exercises the verifiable case and the determination
failure.

No Mathlib, no `Effective` — a TCB line the paper states: neither of the
generality witnesses needs a computability library.
-/

namespace Instance.Identity

open EonEalm
open Ceiling

variable {Entry Context : Type}

/-! ## Domain plug-in (the payload predicates `Ceiling` takes) -/

variable (PrincipalId : Type) [DecidableEq PrincipalId]

/-- The chain's domain payload: a key event naming the principal it concerns
    and whether its own record is well-formed. Mirrors `Ceiling.Node`'s
    `Payload` slot at this domain — no other field is needed. -/
structure KeyEvent where
  principal : PrincipalId
  wellformed : Bool

variable {PrincipalId}

/-- Evidence reading (docstring, not code): a **corroboration** is an
    admitted party's re-verification of a chain link — a re-runnable check
    against the event's own committed content; a **vouch** is an
    introduction or attestation binding the event to the principal it
    names — keyed judgment, not re-runnable. `gate` is the mechanical half
    (record well-formedness); `established`'s vouch conjunct (`Ceiling.
    Classify`) is the testimony half. -/
def gate (ev : KeyEvent PrincipalId) : Bool := ev.wellformed

/-- The event's own named principal — the `Tag` every vouch for it must
    match. -/
def tagOf (ev : KeyEvent PrincipalId) : PrincipalId := ev.principal

/-- Identity has no domain-level closure-mode obligation beyond the neutral
    core's own (corroboration + recursive closure); the plug-in is the
    constant `true`. -/
def closureOk (_ : KeyEvent PrincipalId) : Bool := true

variable {Signer : Type}

/-! Instance-local abbreviations — collapsing the three fixed domain
    functions at every call site; `Signer`, the policy, the snapshot, and the node all thread
    normally. -/

abbrev classifyI (P : Policy Signer) (σ : Snapshot Signer PrincipalId)
    (m : Node (KeyEvent PrincipalId)) : Bucket :=
  Ceiling.classify gate tagOf closureOk P σ m

abbrev trustSurfaceI (P : Policy Signer) (σ : Snapshot Signer PrincipalId)
    (a : Node (KeyEvent PrincipalId)) : List (Node (KeyEvent PrincipalId)) :=
  Ceiling.trustSurface gate tagOf closureOk P σ a

abbrev basisI (P : Policy Signer) (σ : Snapshot Signer PrincipalId)
    (a : Node (KeyEvent PrincipalId)) : Snapshot Signer PrincipalId :=
  Ceiling.basis gate tagOf closureOk P σ a

abbrev TotalI (P : Policy Signer) (σ : Snapshot Signer PrincipalId)
    (a : Node (KeyEvent PrincipalId)) : Prop :=
  Ceiling.Total gate tagOf closureOk P σ a

/-! ## The binding claim -/

variable (BindsTo : Record Entry → Context → Prop)

/-- The genesis binding claim as an `EonEalm.Claim` — no new structure, the
    same direct identification `Instance.SuretyLite.bindingClaim` uses for
    genuineness, read here for binding: `w` is the committed chain bytes, `ξ` is the
    unrecorded key-custody/provenance context they were actually produced
    under. -/
def bindingClaim : Claim Entry Context := fun w ξ => BindsTo w ξ

/-! `hfiber` — a **modeling hypothesis, never a theorem**: the fiber
witness that the same committed chain can arise under two distinct ambient
contexts with different binding verdicts (byte-identical chains under
honest custody vs. impersonation). Carried explicitly on every theorem
that needs it, per `Ceiling.Gate`'s own discipline — never proved here,
never a fresh axiom. -/

/-! ## Seeds -/

/-- The genesis binding event: the chain's own seed, flagged. -/
abbrev genesisSeed : Node (KeyEvent PrincipalId) := Node.ground 0 true

/-! ## The chain -/

/-- A chain of key events, newest-first: each event derives from (has as
    its sole build input) the chain of everything before it, bottoming out
    at the genesis seed. -/
def chain : List (Nat × KeyEvent PrincipalId) → Node (KeyEvent PrincipalId)
  | [] => genesisSeed
  | (i, ev) :: tl => .derived i ev [chain tl]

/-- The chain's own `derived` nodes, in order — the non-seed part of
    `depclosure (chain evs)` (`depclosure_chain` below). -/
def chainNodes : List (Nat × KeyEvent PrincipalId) → List (Node (KeyEvent PrincipalId))
  | [] => []
  | (i, ev) :: tl => .derived i ev [chain tl] :: chainNodes tl

omit [DecidableEq PrincipalId] in
/-- A `.derived` node with a single build input's dependency closure is
    that node itself, followed by the input's own closure — the
    `[p].attach.flatMap` collapse `Ceiling.depclosure`'s definition leaves
    implicit for a singleton `inputs` list. -/
private theorem depclosure_derived_singleton (i : Nat) (payload : KeyEvent PrincipalId)
    (p : Node (KeyEvent PrincipalId)) :
    depclosure (Node.derived i payload [p]) = Node.derived i payload [p] :: depclosure p := by
  rw [depclosure]
  simp

omit [DecidableEq PrincipalId] in
/-- **`depclosure_chain`**: the chain's dependency closure is exactly its
    own `derived` nodes, in order, followed by the single genesis seed —
    by induction on the event list, the singleton-input collapse above
    handling the one nontrivial step at each layer. -/
theorem depclosure_chain (evs : List (Nat × KeyEvent PrincipalId)) :
    depclosure (chain evs) = chainNodes evs ++ [genesisSeed] := by
  induction evs with
  | nil => simp [chain, chainNodes, depclosure, genesisSeed]
  | cons hd tl ih =>
      obtain ⟨i, ev⟩ := hd
      show depclosure (Node.derived i ev [chain tl]) = chainNodes ((i, ev) :: tl) ++ [genesisSeed]
      rw [depclosure_derived_singleton, ih]
      simp [chainNodes]

omit [DecidableEq PrincipalId] in
/-- Every `chainNodes` member is a `.derived` node — never a seed. Factored
    out of `principal_trust_bounded` so the induction on `evs` there doesn't
    generalize that theorem's own `P`/`σ`/`hTotal` hypotheses along with it. -/
private theorem chainNodes_not_seed (evs : List (Nat × KeyEvent PrincipalId))
    (m : Node (KeyEvent PrincipalId)) (hm : m ∈ chainNodes evs) : m.seed? = false := by
  induction evs with
  | nil => simp [chainNodes] at hm
  | cons hd tl ih =>
      obtain ⟨i, ev⟩ := hd
      simp only [chainNodes, List.mem_cons] at hm
      rcases hm with rfl | hm
      · rfl
      · exact ih hm

/-- **`principal_trust_bounded`** — the identity display: under `Total (chain
    evs)`, the trust surface is exactly the genesis binding, nothing more.
    `Total` forces every non-seed closure member `closed`
    (`total_iff_every_nonseed_closed`); `depclosure_chain` splits the
    closure into `chainNodes evs` (all non-seed, all forced `closed`) and
    the seed (`seeds_are_imports` — never `closed`, always residual). The
    trust surface — the closure filtered to non-`closed` — is therefore
    exactly the singleton seed list. -/
theorem principal_trust_bounded (P : Policy Signer) (σ : Snapshot Signer PrincipalId)
    (evs : List (Nat × KeyEvent PrincipalId)) (hTotal : TotalI P σ (chain evs)) :
    trustSurfaceI P σ (chain evs) = [genesisSeed] := by
  have hnonseed := (total_iff_every_nonseed_closed gate tagOf closureOk P σ (chain evs)).mp hTotal
  show (depclosure (chain evs)).filter
      (fun m => !decide (Ceiling.classify gate tagOf closureOk P σ m = .closed)) = [genesisSeed]
  rw [depclosure_chain]
  rw [List.filter_append]
  have hchainNodes :
      (chainNodes evs).filter
        (fun m => !decide (Ceiling.classify gate tagOf closureOk P σ m = .closed)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro m hm
    have hmem : m ∈ depclosure (chain evs) := by rw [depclosure_chain]; exact List.mem_append_left _ hm
    have hnotseed : m.seed? = false := chainNodes_not_seed evs m hm
    have := hnonseed m hmem hnotseed
    simp [this]
  have hseed : ([genesisSeed] : List (Node (KeyEvent PrincipalId))).filter
      (fun m => !decide (Ceiling.classify gate tagOf closureOk P σ m = .closed)) = [genesisSeed] := by
    have : Ceiling.classify gate tagOf closureOk P σ genesisSeed = .import :=
      seeds_are_imports gate tagOf closureOk P σ genesisSeed rfl
    simp [this]
  rw [hchainNodes, hseed]
  rfl

omit [DecidableEq PrincipalId] in
/-- **The chain-specific check.** `recCount` on a `chain` is exactly the
    event count — verified against `depclosure_chain`'s own
    characterization of the closure (`chainNodes evs`, all non-seed,
    `chainNodes_not_seed`, plus the one genesis seed) rather than trusted
    from `Ceiling.recCount_mono`'s generic bound alone. Kept as a real,
    independently useful fact about `chain`, although `identityRealization`
    below is built from `logRealization`, not `countRealization`. -/
theorem identity_recCount_chain (evs : List (Nat × KeyEvent PrincipalId)) :
    Ceiling.recCount (chain evs) = evs.length := by
  induction evs with
  | nil => simp [chain, genesisSeed, Ceiling.recCount]
  | cons hd tl ih =>
      obtain ⟨i, ev⟩ := hd
      show Ceiling.recCount (Node.derived i ev [chain tl]) = tl.length + 1
      simp only [Ceiling.recCount, List.attach_cons, List.map_cons, List.sum_cons,
        List.attach_nil, List.map_nil, List.sum_nil, ih]
      omega

/-! ## Discharging `logRealization`'s obligations from `chain`'s own structure

`chain` takes ids as arbitrary caller-supplied `Nat`s; nothing in its
definition forces monotonicity. The two obligations `logRealization`
needs are named here as explicit hypotheses on `evs` — not on the whole
`Node` type, and not smuggled into `chain`'s own signature (which stays
untouched): **(hSorted)** ids are non-increasing as `evs` is read
front-to-back — since `chain` nests newest-first, this is exactly
"dependencies have lower-or-equal ids than dependents." **(hPos)** no
event is assigned id `0` — id `0` is reserved for `genesisSeed`. Both are
properties a real monotonic-counter-backed log genuinely has; neither is
enforced by `chain`'s type, so both are threaded through explicitly,
exactly like `hfiber`. -/

omit [DecidableEq PrincipalId] in
/-- Every member of `chain evs`'s closure has id at most `chain evs`'s own
    — the "member ≤ root" half `identity_id_mono` below assembles into the
    fully general id-monotonicity obligation `Ceiling.logRealization` takes. -/
theorem identity_id_le_root (evs : List (Nat × KeyEvent PrincipalId))
    (hSorted : evs.Pairwise (fun p q => q.1 ≤ p.1)) :
    ∀ m ∈ depclosure (chain evs), m.id ≤ (chain evs).id := by
  induction evs with
  | nil =>
      intro m hmem
      simp only [chain, genesisSeed, depclosure, List.mem_cons, List.not_mem_nil, or_false] at hmem
      subst hmem
      exact Nat.le_refl _
  | cons hd tl ih =>
      obtain ⟨i, ev⟩ := hd
      rw [List.pairwise_cons] at hSorted
      obtain ⟨hHead, hTail⟩ := hSorted
      intro m hmem
      change m ∈ depclosure (Node.derived i ev [chain tl]) at hmem
      rw [depclosure_derived_singleton] at hmem
      show m.id ≤ i
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hmem
      · exact Nat.le_refl _
      · have h1 : m.id ≤ (chain tl).id := ih hTail m hmem
        have h2 : (chain tl).id ≤ i := by
          cases tl with
          | nil => simp [chain, genesisSeed, Node.id]
          | cons hd2 tl2 =>
              obtain ⟨j, ev2⟩ := hd2
              have hmemtl : (j, ev2) ∈ (j, ev2) :: tl2 := List.mem_cons_self
              have hle := hHead (j, ev2) hmemtl
              show (chain ((j, ev2) :: tl2)).id ≤ i
              simpa [chain, Node.id] using hle
        omega

omit [DecidableEq PrincipalId] in
/-- **Id-monotonicity, discharged.** `depclosure (chain evs)`-internal dependency-order
    faithfulness for `id`: every closure member `n`'s own dependencies (also
    in the closure) have `id ≤ n.id` — the exact shape
    `Ceiling.logRealization` needs. Proved by induction on `evs`, applying
    `identity_id_le_root` at the SUFFIX corresponding to whichever closure
    member `n` turns out to be. -/
theorem identity_id_mono (evs : List (Nat × KeyEvent PrincipalId))
    (hSorted : evs.Pairwise (fun p q => q.1 ≤ p.1)) :
    ∀ n ∈ depclosure (chain evs), ∀ m ∈ depclosure n, m.id ≤ n.id := by
  induction evs with
  | nil =>
      intro n hn m hm
      simp only [chain, genesisSeed, depclosure, List.mem_cons, List.not_mem_nil, or_false] at hn
      subst hn
      simp only [depclosure, List.mem_cons, List.not_mem_nil, or_false] at hm
      subst hm
      exact Nat.le_refl _
  | cons hd tl ih =>
      obtain ⟨i, ev⟩ := hd
      rw [List.pairwise_cons] at hSorted
      obtain ⟨hHead, hTail⟩ := hSorted
      intro n hn m hm
      change n ∈ depclosure (Node.derived i ev [chain tl]) at hn
      rw [depclosure_derived_singleton] at hn
      simp only [List.mem_cons] at hn
      rcases hn with rfl | hn
      · exact identity_id_le_root ((i, ev) :: tl) (by rw [List.pairwise_cons]; exact ⟨hHead, hTail⟩) m hm
      · exact ih hTail n hn m hm

omit [DecidableEq PrincipalId] in
/-- **The id seed boundary, discharged.** `depclosure (chain evs)`-internal seed boundary
    for `id`: `genesisSeed` (id `0`) is the only seed; every event (never a
    seed, `Node.seed?`'s `.derived` case) has `id ≠ 0` under `hPos`. -/
theorem identity_id_seedBoundary (evs : List (Nat × KeyEvent PrincipalId))
    (hPos : ∀ p ∈ evs, p.1 ≠ 0) :
    ∀ m ∈ depclosure (chain evs), m.seed? = true ↔ m.id = 0 := by
  induction evs with
  | nil =>
      intro m hm
      simp only [chain, genesisSeed, depclosure, List.mem_cons, List.not_mem_nil, or_false] at hm
      subst hm
      simp [Node.seed?, Node.id]
  | cons hd tl ih =>
      obtain ⟨i, ev⟩ := hd
      intro m hm
      change m ∈ depclosure (Node.derived i ev [chain tl]) at hm
      rw [depclosure_derived_singleton] at hm
      simp only [List.mem_cons] at hm
      rcases hm with rfl | hm
      · have hi0 : i ≠ 0 := hPos (i, ev) (List.mem_cons_self)
        simp [Node.seed?, Node.id, hi0]
      · exact ih (fun p hp => hPos p (List.mem_cons_of_mem _ hp)) m hm

/-- **`identityRealization`** — the identity domain's `RecordRealization`,
    CONSTRUCTED, not assumed, and content-VARYING: `Ceiling.logRealization`,
    discharged for `a := chain evs` from `chain`'s own structure
    (`identity_id_mono`/`identity_id_seedBoundary`) rather than
    `Ceiling.countRealization`'s content-neutral fallback. `globalLog : Nat
    → Entry` supplies one entry per log position — `Entry` is a bare type
    parameter with no assumed structure, so this, like every entry-parametric
    construction in the corpus, takes it as a hypothesis. -/
def identityRealization (globalLog : Nat → Entry) (evs : List (Nat × KeyEvent PrincipalId))
    (hSorted : evs.Pairwise (fun p q => q.1 ≤ p.1)) (hPos : ∀ p ∈ evs, p.1 ≠ 0) :
    Ceiling.RecordRealization (KeyEvent PrincipalId) Entry (chain evs) :=
  Ceiling.logRealization globalLog (chain evs) (identity_id_mono evs hSorted)
    (identity_id_seedBoundary evs hPos)

/-- **`identity_ceiling`** — the paper's "identity is at the ceiling"
    corollary: one application of `Ceiling.ceiling` at this domain, under
    the domain's own `hfiber`, over the CONSTRUCTED, content-varying
    `identityRealization` — scoped to `a := chain evs` (the
    ceiling is always a statement about one specific `a`, and `chain evs`
    is the identity system's own). `hSorted`/`hPos` are the two remaining
    explicit hypotheses, the ones `identity_id_mono` and
    `identity_id_seedBoundary` consume, threaded exactly like `hfiber`, never
    discharged here because they are facts about the CALLER's own `evs`,
    not about `chain`'s shape (which is fixed). The second conjunct is the
    seed junction (`Ceiling.seeds_undischargeable_and_residual`): for every scheme
    `S : Scheme Γ (bindingClaim BindsTo)`, the genesis seed is both
    undischargeable by `S` and resident in the trust surface regardless. -/
theorem identity_ceiling {Comm : Type} (Γ : Commitment Entry Comm)
    (BindsTo : Record Entry → Context → Prop) (hfiber : ¬ Determined (bindingClaim BindsTo))
    (globalLog : Nat → Entry) (evs : List (Nat × KeyEvent PrincipalId))
    (hSorted : evs.Pairwise (fun p q => q.1 ≤ p.1)) (hPos : ∀ p ∈ evs, p.1 ≠ 0)
    (P : Policy Signer) (σ : Snapshot Signer PrincipalId) :
    (¬ ∃ S : Scheme Γ (bindingClaim BindsTo), SnapshotSound S) ∧
    (∀ S : Scheme Γ (bindingClaim BindsTo), ∀ m ∈ depclosure (chain evs), m.seed? = true →
      ¬ Ceiling.Discharges Γ (bindingClaim BindsTo)
        (identityRealization globalLog evs hSorted hPos) S m ∧
        m ∈ trustSurfaceI P σ (chain evs)) ∧
    (TotalI P σ (chain evs) →
      trustSurfaceI P σ (chain evs) = (depclosure (chain evs)).filter (fun m => m.seed?)) ∧
    (TotalI P σ (chain evs) → ∀ m ∈ depclosure (chain evs), m.seed? = false →
      ∃ i payload inputs, m = .derived i payload inputs ∧
        (∃ s, Evidence.corroboration (Tag := PrincipalId) s i ∈ basisI P σ (chain evs)) ∧
        (∃ s, Evidence.vouch s i (tagOf payload) ∈ basisI P σ (chain evs))) :=
  Ceiling.ceiling Γ (bindingClaim BindsTo) hfiber (chain evs)
    (identityRealization globalLog evs hSorted hPos) gate tagOf closureOk P σ

/-! ## The four non-vacuity witnesses (concrete `Unit` types) -/

section Nonvacuity

/-- The single concrete event every witness below reuses. -/
def w0 : KeyEvent Unit := ⟨(), true⟩

/-- The policy admitting the one signer as both corroborator and voucher. -/
def policyAll : Policy Unit := ⟨fun _ => true, fun _ => true⟩

/-- A snapshot carrying one admitted vouch and one admitted corroboration,
    both targeting node id `i`. -/
def snapClosing (i : Nat) : Snapshot Unit Unit :=
  [.vouch () i (), .corroboration () i]

/-- **A closed node**: `σ` supplies one admitted vouch and one admitted
    corroboration targeting it. -/
theorem w1_closed_event :
    classifyI policyAll (snapClosing 1) (Node.derived 1 w0 []) = .closed := by
  simp [classifyI, Ceiling.classify, established, corroborated, gate, tagOf, closureOk,
    policyAll, snapClosing, Node.id, w0]

/-- **Base-bounded `Total`**: a one-link chain, closed by `snapClosing`,
    with `principal_trust_bounded` firing concretely. -/
theorem w2_base_bounded_total :
    TotalI policyAll (snapClosing 1) (chain [(1, w0)]) := by
  apply (total_iff_every_nonseed_closed gate tagOf closureOk policyAll (snapClosing 1)
    (chain [(1, w0)])).mpr
  intro m hmem hnotseed
  have hlist : depclosure (chain [(1, w0)]) = [Node.derived 1 w0 [genesisSeed], genesisSeed] := by
    rw [depclosure_chain]; rfl
  rw [hlist] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · simp [Ceiling.classify, established, corroborated, gate, tagOf, closureOk,
      policyAll, snapClosing, Node.id, w0, genesisSeed, Node.seed?]
  · simp [Node.seed?] at hnotseed

theorem w2_trust_surface_bounded :
    trustSurfaceI policyAll (snapClosing 1) (chain [(1, w0)]) = [genesisSeed] :=
  principal_trust_bounded policyAll (snapClosing 1) [(1, w0)] w2_base_bounded_total

/-- **Defeated `Total`**: the same chain, an empty snapshot —
    `establishGap` — defeats `Total` via `unclosed_member_defeats_total`. -/
theorem w3_defeated_total : ¬ TotalI policyAll ([] : Snapshot Unit Unit) (chain [(1, w0)]) := by
  apply unclosed_member_defeats_total gate tagOf closureOk policyAll ([] : Snapshot Unit Unit)
    (chain [(1, w0)]) (Node.derived 1 w0 [chain []])
  · rw [depclosure_chain]; simp [chainNodes]
  · rfl
  · simp [Ceiling.classify, established, gate, tagOf]

/-- **`no_vouchers_no_total`, instantiated**: a policy admitting no
    vouchers forbids `Total` at a concrete non-seed node. -/
theorem w4_no_vouchers_no_total :
    ¬ TotalI (PrincipalId := Unit) ⟨fun _ => true, fun _ => false⟩
      ([] : Snapshot Unit Unit) (Node.derived 1 w0 []) :=
  no_vouchers_no_total gate tagOf closureOk ⟨fun _ => true, fun _ => false⟩
    ([] : Snapshot Unit Unit) (fun _ => rfl) (Node.derived 1 w0 []) rfl

end Nonvacuity

/-! ## The split-view exhibit

Stated over `EonEalm.Record E` at `E := Bool` (divergence
between two views needs a genuinely two-element alphabet — over the
abstract `Entry` parameter it is unprovable, since a unary alphabet is
totally ordered by prefix). `Record`/`Ext` are Core's own generic
definitions, used directly here since `Core.Model.Record` takes its alphabet
as a genuine parameter. -/

section SplitView

variable {E : Type}

/-- Two views are consistent iff one extends the other — `⊑` (`Ext`), the
    meta-record analogue of a Merkle consistency proof. -/
def viewsConsistent (w₁ w₂ : Record E) : Prop := w₁ ⊑ w₂ ∨ w₂ ⊑ w₁

/-- Shared step for `divergence_permanent`'s two symmetric halves: given
    `w' ++ u' = (w ++ u) ++ u''` for some `u''` (i.e. `(w ++ u) ⊑ (w' ++ u')`
    after re-associating), `w` and `w'` are themselves consistent — whichever
    is the (weakly) shorter is a prefix of the other, via take-of-append-left
    (`List.take_left`) once the shorter side's take ignores the longer
    side's tail (`List.take_append_of_le_length`). -/
private theorem consistent_of_ext_append {w w' : Record E} {u u' u'' : List E}
    (hu : w' ++ u' = (w ++ u) ++ u'') : viewsConsistent w w' := by
  rw [List.append_assoc] at hu
  by_cases hle : w.length ≤ w'.length
  · left
    have h1 : w'.take w.length = w := by
      rw [← List.take_append_of_le_length hle, hu, List.take_left]
    refine ⟨w'.drop w.length, ?_⟩
    calc w' = w'.take w.length ++ w'.drop w.length := (List.take_append_drop _ _).symm
      _ = w ++ w'.drop w.length := by rw [h1]
  · right
    have hle' : w'.length ≤ w.length := Nat.le_of_not_le hle
    have h1 : w.take w'.length = w' := by
      rw [← List.take_append_of_le_length hle', ← hu, List.take_left]
    refine ⟨w.drop w'.length, ?_⟩
    calc w = w.take w'.length ++ w.drop w'.length := (List.take_append_drop _ _).symm
      _ = w' ++ w.drop w'.length := by rw [h1]

/-- **`divergence_permanent`**: once two views disagree, no further
    extension of either can reconcile them — equivocation, once real, is
    permanent. -/
theorem divergence_permanent {w₁ w₂ : Record E} (hdiv : ¬ viewsConsistent w₁ w₂) :
    ∀ u₁ u₂ : List E, ¬ viewsConsistent (w₁ ++ u₁) (w₂ ++ u₂) := by
  intro u₁ u₂ hcons
  apply hdiv
  rcases hcons with ⟨u, hu⟩ | ⟨u, hu⟩
  · exact consistent_of_ext_append hu
  · exact (consistent_of_ext_append hu).symm

/-- **`consistency_flips`** — the non-monotonicity witness: the empty views
    are (trivially) consistent, but extending them by one entry each —
    `[true]` vs. `[false]` — is not; they diverge at index 0. Over `E :=
    Bool`, the two-element alphabet `divergence_permanent` needs. -/
theorem consistency_flips :
    viewsConsistent ([] : Record Bool) [] ∧
      ¬ viewsConsistent (([] : Record Bool) ++ [true]) ([] ++ [false]) := by
  refine ⟨Or.inl ⟨[], rfl⟩, ?_⟩
  rintro (⟨u, hu⟩ | ⟨u, hu⟩) <;> simp at hu

/-! ## The joint-record encoding of view consistency

`viewsConsistent` above is a relation between two separate records; `Monotone` is
never instantiated at it, and `consistency_flips` exhibits a flip in that relation,
not a monotonicity failure for any claim in this model's own `Claim` type. The fix:
interleave both views' entries into one record, each tagged by which view produced
it, so extending the joint record corresponds exactly to extending one view. -/

/-- A joint entry: an original entry from view one (`Sum.inl`) or view two
    (`Sum.inr`). The tag is the whole interface — which view "means" is not
    modeled, exactly as `refutes` is left abstract in `Instance.QueryProof`. -/
abbrev Joint (E : Type) := E ⊕ E

/-- The joint record: the actual chronological interleaving of both views'
    entries. Appending a `Sum.inl`-tagged entry is exactly appending to view one
    (`proj1_ext_of_append_inl`); appending `Sum.inr` is exactly appending to view
    two. -/
abbrev JointRecord (E : Type) := Record (Joint E)

/-- View one's projection: the `Sum.inl`-tagged entries, in order. -/
def proj1 {E : Type} (w' : JointRecord E) : Record E :=
  w'.filterMap fun e => match e with
    | Sum.inl a => some a
    | Sum.inr _ => none

/-- View two's projection: the `Sum.inr`-tagged entries, in order. -/
def proj2 {E : Type} (w' : JointRecord E) : Record E :=
  w'.filterMap fun e => match e with
    | Sum.inl _ => none
    | Sum.inr a => some a

theorem proj1_append {E : Type} (w' u' : JointRecord E) :
    proj1 (w' ++ u') = proj1 w' ++ proj1 u' := by
  simp [proj1, List.filterMap_append]

theorem proj2_append {E : Type} (w' u' : JointRecord E) :
    proj2 (w' ++ u') = proj2 w' ++ proj2 u' := by
  simp [proj2, List.filterMap_append]

/-- **Projection law, view one**: appending a single `Sum.inl`-tagged entry to
    the joint record extends `proj1` by exactly that entry and leaves `proj2`
    untouched — extension of the joint record IS extension of one view. -/
theorem proj1_ext_of_append_inl {E : Type} (w' : JointRecord E) (a : E) :
    proj1 (w' ++ [Sum.inl a]) = proj1 w' ++ [a] ∧ proj2 (w' ++ [Sum.inl a]) = proj2 w' := by
  constructor
  · simp [proj1]
  · simp [proj2]

/-- **Projection law, view two**: the mirror of `proj1_ext_of_append_inl`. -/
theorem proj2_ext_of_append_inr {E : Type} (w' : JointRecord E) (a : E) :
    proj2 (w' ++ [Sum.inr a]) = proj2 w' ++ [a] ∧ proj1 (w' ++ [Sum.inr a]) = proj1 w' := by
  constructor
  · simp [proj2]
  · simp [proj1]

/-- The canonical joint record recovering two given views: every view-one entry
    tagged `Sum.inl`, then every view-two entry tagged `Sum.inr`. -/
def toJoint {E : Type} (w₁ w₂ : Record E) : JointRecord E :=
  w₁.map Sum.inl ++ w₂.map Sum.inr

/-- Folding an all-`none` measure over any list is empty — the shared step both
    `toJoint` recovery proofs need for the tag they discard. -/
private theorem filterMap_const_none {α β : Type} (l : List α) :
    List.filterMap (fun (_ : α) => (none : Option β)) l = [] := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- **Recovery, view one**: `proj1` undoes `toJoint`'s view-one half. Via
    `List.filterMap_map`, `proj1 ∘ (·.map Sum.inl)` collapses to `filterMap some`
    (`List.filterMap_some`), and `proj1 ∘ (·.map Sum.inr)` collapses to
    `filterMap (fun _ => none)` (`filterMap_const_none`). -/
theorem toJoint_proj1 {E : Type} (w₁ w₂ : Record E) : proj1 (toJoint w₁ w₂) = w₁ := by
  show proj1 (w₁.map (Sum.inl : E → Joint E) ++ w₂.map (Sum.inr : E → Joint E)) = w₁
  rw [proj1_append]
  have h1 : proj1 (w₁.map (Sum.inl : E → Joint E)) = w₁ := by
    show List.filterMap (fun e : Joint E => match e with
        | Sum.inl a => some a
        | Sum.inr _ => none) (w₁.map (Sum.inl : E → Joint E)) = w₁
    rw [List.filterMap_map]
    exact List.filterMap_some
  have h2 : proj1 (w₂.map (Sum.inr : E → Joint E)) = [] := by
    show List.filterMap (fun e : Joint E => match e with
        | Sum.inl a => some a
        | Sum.inr _ => none) (w₂.map (Sum.inr : E → Joint E)) = []
    rw [List.filterMap_map]
    exact filterMap_const_none w₂
  rw [h1, h2, List.append_nil]

/-- **Recovery, view two**: the mirror. -/
theorem toJoint_proj2 {E : Type} (w₁ w₂ : Record E) : proj2 (toJoint w₁ w₂) = w₂ := by
  show proj2 (w₁.map (Sum.inl : E → Joint E) ++ w₂.map (Sum.inr : E → Joint E)) = w₂
  rw [proj2_append]
  have h1 : proj2 (w₁.map (Sum.inl : E → Joint E)) = [] := by
    show List.filterMap (fun e : Joint E => match e with
        | Sum.inl _ => none
        | Sum.inr a => some a) (w₁.map (Sum.inl : E → Joint E)) = []
    rw [List.filterMap_map]
    exact filterMap_const_none w₁
  have h2 : proj2 (w₂.map (Sum.inr : E → Joint E)) = w₂ := by
    show List.filterMap (fun e : Joint E => match e with
        | Sum.inl _ => none
        | Sum.inr a => some a) (w₂.map (Sum.inr : E → Joint E)) = w₂
    rw [List.filterMap_map]
    exact List.filterMap_some
  rw [h1, h2, List.nil_append]

/-- **`jointConsistentClaim`** — view consistency as a genuine `Claim` over the
    joint record rather than a relation between two views, so `Monotone` has
    a real term of the model's own `Claim` to be instantiated (or refuted) at. -/
def jointConsistentClaim {E : Type} : Claim (Joint E) Context :=
  fun w' _ => viewsConsistent (proj1 w') (proj2 w')

theorem jointConsistent_determined {E : Type} :
    Determined (jointConsistentClaim (Context := Context) (E := E)) :=
  fun _ _ _ => Iff.rfl

/-- **The flip, at a convenience two-element alphabet.** `jointConsistentClaim`
    is `Claim (Joint E) Context` — Core's own generic `Claim`, since
    `Record`/`Claim`/`Determined`/`Monotone` all take their alphabet as a
    genuine parameter. What this witness IS specific to is which alphabet it
    is instantiated at: `E := Bool`, i.e. `Claim (Bool ⊕ Bool) Context`, chosen
    purely for convenience — `divergence_permanent`/`consistency_flips` need a
    genuinely two-element alphabet (over a unary one, prefix is a total
    order and two views never diverge), and `Bool` is the
    smallest one, not this development's own `Entry` parameter. The
    tag-split witness below (`splitClaim`) reaches the same instability
    directly over `Entry`, without switching alphabets.

    The proof itself: the joint record for two empty views is consistent
    (trivially); appending one `Sum.inl true` and one `Sum.inr false` (the
    same divergent pair `consistency_flips` uses) breaks it. This is
    `¬ Monotone jointConsistentClaim`, not merely a relation flip — the
    defect `consistency_flips` alone could not close. -/
theorem jointConsistent_not_monotone (ξ : Context) :
    ¬ Monotone (jointConsistentClaim (Context := Context) (E := Bool)) := by
  intro hmono
  have htoJoint0 : toJoint ([] : Record Bool) [] = [] := rfl
  have h0 : jointConsistentClaim (toJoint ([] : Record Bool) []) ξ := by
    show viewsConsistent (proj1 (toJoint ([] : Record Bool) []))
      (proj2 (toJoint ([] : Record Bool) []))
    rw [htoJoint0]
    exact consistency_flips.1
  have hext : (toJoint ([] : Record Bool) []) ⊑
      (toJoint ([] : Record Bool) [] ++ [Sum.inl true, Sum.inr false]) :=
    ⟨[Sum.inl true, Sum.inr false], rfl⟩
  have hfail := hmono _ _ ξ h0 hext
  have heq1 : proj1 (toJoint ([] : Record Bool) [] ++ [Sum.inl true, Sum.inr false])
      = [true] := by
    rw [htoJoint0]; rfl
  have heq2 : proj2 (toJoint ([] : Record Bool) [] ++ [Sum.inl true, Sum.inr false])
      = [false] := by
    rw [htoJoint0]; rfl
  have hcontra : viewsConsistent ([true] : Record Bool) [false] := by
    rw [← heq1, ← heq2]; exact hfail
  exact consistency_flips.2 hcontra

/-! ## The tag-split witness — the endurance conclusion, at `Entry`

`jointConsistent_not_monotone` above is non-monotone in `jointConsistentClaim`
instantiated at the convenience alphabet `E := Bool` — already a genuine
`EonEalm.Claim`, per the doc above, just not at `Entry`, this development's
own alphabet parameter. The two constructions coexist rather than compete:
the joint-record encoding above is the general statement of view consistency
as a single claim over any alphabet `E` (its adequacy is exactly what
`toJoint`/`proj1`/`proj2` and their lemmas establish: they are the encoding's
adequacy argument, load-bearing even though `jointConsistent_not_monotone`
itself never calls them, so a reachability sweep should not mistake their
silence for dead code); this construction reaches the *same* kind of
instability directly at `Entry`, by splitting one record by a domain-supplied
tag rather than carrying two separate records — this package's own
established idiom (`RecordRealization` in `Ceiling.Junction`, `refutes` in
`Instance.QueryProof`). The two-element-alphabet need
`jointConsistent_not_monotone` sidesteps by choosing `E := Bool` is stated
here as a HYPOTHESIS on `Entry` instead (`e1 ≠ e2`): `Entry` is a bare type
parameter with no cardinality assumption, so nothing here manufactures such a
pair — the base file already concedes divergence needs a two-element
alphabet (above), and this route states that need rather than escaping it by
changing alphabets. -/

/-- **`splitClaim tag`**: view consistency at the real alphabet, splitting one
    record into its `tag`-true and `tag`-false sub-records rather than
    carrying two separate records the way `jointConsistentClaim` does. -/
def splitClaim (tag : Entry → Bool) : Claim Entry Context :=
  fun w _ => viewsConsistent (w.filter tag) (w.filter (fun e => ! tag e))

/-- `splitClaim` only ever inspects the record, never the context. -/
theorem splitClaim_determined (tag : Entry → Bool) :
    Determined (splitClaim (Context := Context) tag) :=
  fun _ _ _ => Iff.rfl

/-- **The flip, at the real alphabet.** Given two entries the tag actually
    separates (`h1`/`h2`) and which are genuinely distinct (`hne`), `splitClaim
    tag` is not `Monotone`: the empty record trivially splits into two
    (both-empty, hence consistent) halves, but extending it by `[e1, e2]`
    splits it into `[e1]`/`[e2]`, which are inconsistent — `e1 ≠ e2` forces
    neither singleton to prefix the other. -/
theorem splitClaim_not_monotone (tag : Entry → Bool) (e1 e2 : Entry)
    (h1 : tag e1 = true) (h2 : tag e2 = false) (hne : e1 ≠ e2) (ξ : Context) :
    ¬ Monotone (splitClaim (Context := Context) tag) := by
  intro hmono
  have h0 : splitClaim tag [] ξ := by
    show viewsConsistent (([] : Record Entry).filter tag) (([] : Record Entry).filter (fun e => ! tag e))
    exact Or.inl ⟨[], rfl⟩
  have hext : ([] : Record Entry) ⊑ ([] ++ [e1, e2]) := ⟨[e1, e2], rfl⟩
  have hfail : splitClaim tag ([] ++ [e1, e2]) ξ := hmono _ _ ξ h0 hext
  have hfail' : viewsConsistent ((([] : Record Entry) ++ [e1, e2]).filter tag)
      ((([] : Record Entry) ++ [e1, e2]).filter (fun e => ! tag e)) := hfail
  have heq1 : (([] : Record Entry) ++ [e1, e2]).filter tag = [e1] := by
    simp [h1, h2]
  have heq2 : (([] : Record Entry) ++ [e1, e2]).filter (fun e => ! tag e) = [e2] := by
    simp [h1, h2]
  rw [heq1, heq2] at hfail'
  rcases hfail' with ⟨u, hu⟩ | ⟨u, hu⟩
  · simp only [List.singleton_append, List.cons.injEq] at hu
    exact hne hu.1.symm
  · simp only [List.singleton_append, List.cons.injEq] at hu
    exact hne hu.1

/-- **The endurance conclusion, at the real alphabet.** No enduring-sound
    scheme exists for view consistency stated as `splitClaim tag`, for any tag
    that genuinely separates two distinct entries — straight through
    `endurance_iff_monotone` (`splitClaim` is `Determined`, and
    `hasChecker_trivial` supplies the oracle-stratum hypothesis for free) and
    `splitClaim_not_monotone` above. This is the sentence
    `jointConsistent_not_monotone` could not make at `E := Bool`: view
    consistency, in this model's own `Claim` type, admits no enduring-sound
    scheme, under the stated two-distinct-tagged-entries hypothesis. -/
theorem no_enduring_scheme_for_view_consistency {Comm : Type} (Γ : Commitment Entry Comm)
    (tag : Entry → Bool) (e1 e2 : Entry) (h1 : tag e1 = true) (h2 : tag e2 = false)
    (hne : e1 ≠ e2) (ξ : Context) :
    ¬ ∃ S : Scheme Γ (splitClaim (Context := Context) tag), EnduringSound S := by
  haveI : Nonempty Context := ⟨ξ⟩
  intro hex
  have hd : Determined (splitClaim (Context := Context) tag) := splitClaim_determined tag
  have hnp : HasChecker (determinedProj (splitClaim (Context := Context) tag) hd) :=
    hasChecker_trivial _
  have hm : Monotone (splitClaim (Context := Context) tag) :=
    (endurance_iff_monotone Γ (splitClaim (Context := Context) tag) hd hnp).mp hex
  exact splitClaim_not_monotone tag e1 e2 h1 h2 hne ξ hm

/-! ## A decidable checker for `splitClaim`

`viewsConsistent` is `w₁ ⊑ w₂ ∨ w₂ ⊑ w₁` — a bare existential, undecidable in
general over the abstract `Entry`. `Core.Commitment.extDec`/`extDec_iff` already
supply a decision procedure for exactly this shape under `[DecidableEq Entry]`;
`splitClaimDec` below reuses that procedure rather than re-deriving prefix
comparison, mirroring `extDec`'s own `Bool`-valued-checker-plus-`iff`-theorem
pattern (`Core.Commitment`'s "computable commitment witness" section). -/

/-- Decision procedure for `splitClaim tag`, given decidable equality on `Entry`:
    check `extDec` both ways over the tag-split halves of `w` and take the `Bool`
    disjunction — `viewsConsistent`'s `∨` computed rather than merely asserted. -/
def splitClaimDec [DecidableEq Entry] (tag : Entry → Bool) (w : Record Entry) : Bool :=
  extDec (w.filter tag) (w.filter (fun e => ! tag e)) ||
    extDec (w.filter (fun e => ! tag e)) (w.filter tag)

/-- **`splitClaimDec` agrees with `splitClaim`**, given `[DecidableEq Entry]` —
    mirrors `Core.Commitment.extDec_iff`. `splitClaim` is `Determined`
    (`splitClaim_determined`), so the context argument is immaterial; the
    equivalence is stated for an arbitrary `ξ`.

    The hypothesis itself, and why it stays a hypothesis: `Entry` (`Core.Model`'s
    own type parameter) is bare and uninterpreted — no constructors, no
    case-splitting principle, and no equality decision procedure derivable from
    its own declaration alone. So `[DecidableEq Entry]` is never manufactured
    *for the abstract parameter itself* — this file's own `Nonvacuity`/
    `SplitView` witnesses discharge it only by committing to a concrete
    representation (`Unit`/`Bool`), not by deriving it from `Entry` in general.
    Taking decidability as an explicit hypothesis, as here, is what keeps the
    lemma general over whichever `Entry` a caller supplies: the hypothesis is
    *assumed* on every caller who needs this checker to run at that
    generality, and discharged only when a caller commits to a concrete,
    decidable `Entry` — exactly what `Unit`/`Bool` already do above. -/
theorem splitClaimDec_iff [DecidableEq Entry] (tag : Entry → Bool) (w : Record Entry)
    (ξ : Context) : splitClaimDec tag w = true ↔ splitClaim tag w ξ := by
  unfold splitClaimDec splitClaim viewsConsistent
  rw [Bool.or_eq_true, extDec_iff, extDec_iff]

/-! ## The lone view, and disagreement over the real alphabet

`splitClaim` above states agreement between a record's tag-split halves;
`splitDiverge` below is its negation, disagreement, over the same tag. The
declarations here complete the equivocation reading `splitClaim` began: from
one view alone, whether another view agrees with it is not fixed by
anything the record carries; recorded side by side, their disagreement —
once real — survives every extension and has an enduring scheme, at the
oracle stratum; their agreement is verifiable only as of the record it
names. -/

/-- **From one view alone, agreement is not determined.** Holding one view
    as the record and the other as the context, `viewsConsistent` is not
    fixed by the record alone, for any alphabet with two distinct entries:
    `[e1]` agrees with itself and not with `[e2]`. -/
theorem oneView_agreement_undetermined {e1 e2 : Entry} (hne : e1 ≠ e2) :
    ¬ Determined (Context := Record Entry) (fun w ξ => viewsConsistent w ξ) := by
  intro h
  have hyes : viewsConsistent ([e1] : Record Entry) [e1] := Or.inl ⟨[], rfl⟩
  have hno := (h [e1] [e1] [e2]).mp hyes
  rcases hno with ⟨u, hu⟩ | ⟨u, hu⟩
  · simp only [List.singleton_append, List.cons.injEq] at hu
    exact hne hu.1.symm
  · simp only [List.singleton_append, List.cons.injEq] at hu
    exact hne hu.1

/-- **No verifier of any power decides one view's agreement.** The
    determination gate applied to `oneView_agreement_undetermined`: since
    the record alone does not fix agreement, for any alphabet with two
    distinct entries, no scheme over any commitment is even snapshot-sound
    for it. -/
theorem oneView_agreement_no_scheme {e1 e2 : Entry} (hne : e1 ≠ e2) {Comm : Type}
    (Γ : Commitment Entry Comm) :
    ¬ ∃ S : Scheme Γ (Context := Record Entry) (fun w ξ => viewsConsistent w ξ),
      SnapshotSound S :=
  determination_gate (oneView_agreement_undetermined hne)

/-- **Disagreement**, the negation of `splitClaim`: the record's `tag`-true
    and `tag`-false halves do not agree. -/
def splitDiverge (tag : Entry → Bool) : Claim Entry Context :=
  fun w _ => ¬ viewsConsistent (w.filter tag) (w.filter (fun e => ! tag e))

/-- `splitDiverge` only ever inspects the record, never the context. -/
theorem splitDiverge_determined (tag : Entry → Bool) :
    Determined (splitDiverge (Context := Context) tag) :=
  fun _ _ _ => Iff.rfl

/-- **Disagreement is monotone.** Appending to the record appends to each of
    its tag-split halves, and divergence, once real, is permanent
    (`divergence_permanent`). -/
theorem divergence_monotone (tag : Entry → Bool) :
    Monotone (splitDiverge (Context := Context) tag) := by
  rintro w w' ξ hdiv ⟨u, rfl⟩
  show ¬ viewsConsistent ((w ++ u).filter tag) ((w ++ u).filter (fun e => ! tag e))
  rw [List.filter_append, List.filter_append]
  exact divergence_permanent hdiv _ _

/-- **Disagreement has an enduring scheme** over every commitment, at the
    oracle stratum: it is determined and monotone. -/
theorem divergence_enduring [Nonempty Context] {Comm : Type} (Γ : Commitment Entry Comm)
    (tag : Entry → Bool) :
    ∃ S : Scheme Γ (splitDiverge (Context := Context) tag), EnduringSound S :=
  (endurance_iff_monotone Γ _ (splitDiverge_determined tag) (hasChecker_trivial _)).mpr
    (divergence_monotone tag)

/-- **Agreement is verifiable as a snapshot.** `splitClaim` is determined, so
    it has a snapshot-sound scheme at the oracle stratum, over any
    commitment — verifiable only as of the record it names, never enduring
    (`no_enduring_scheme_for_view_consistency`). -/
theorem splitClaim_snapshot [Nonempty Context] {Comm : Type} (Γ : Commitment Entry Comm)
    (tag : Entry → Bool) :
    ∃ S : Scheme Γ (splitClaim (Context := Context) tag), SnapshotSound S :=
  (snapshot_iff_determined_ALL Γ (splitClaim (Context := Context) tag)).mpr
    (splitClaim_determined tag)

end SplitView

/-! This is the monotonicity-failure cell at the meta-record level: equivocation, once real,
is *permanent* (`divergence_permanent`), hence affirmable — its evidence
endures — while honesty is only ever refutative, never provable forever.
The minimal cure is a witness quorum or gossip protocol (cosigned
checkpoints), or restriction to "consistent as of time `t`." -/

end Instance.Identity
