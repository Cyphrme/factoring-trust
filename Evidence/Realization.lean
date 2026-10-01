import Core
import Log.ListModel
import Evidence.Accounting

/-!
# Evidence — Realization: an artifact's parts as logs, and the gate at its seeds

The artifact instance's records are evidence records, which grow by inclusion;
the list model's records are logs, which grow by prefix. A **record
realization** (`RecordRealization`) maps an artifact's parts into logs so that
whatever a part depends on has a prefix of its log: the artifact read inside
the list model. It is supplied per domain, a function bundled with the
properties it must satisfy, the same shape `Factoring.Commitment` takes;
`Entry` is a parameter, opaque here, so the core cannot manufacture one.

- **(R1) faithful** — `m ∈ depclosure n → recordOf m ⊑ recordOf n`, so building
  atop a part extends its log.
- **(R2) seedBoundary** — a part is a seed exactly when its log commits no
  prior entries: `m.seed? = true ↔ recordOf m = []`, tying the seed flag to a
  fact about the log.

Two realizations exist at the prefix order: `countRealization` forgets every
part's identity, and `linRealization` records the parts themselves.

## The gate at the seeds

A domain's binding claim `φ_bind`, a claim over logs, is what discharging a
part would certify. A scheme **discharges** a part when it is snapshot-sound
for `φ_bind` and accepts a certificate at the part's own log (`Discharges`).
When `φ_bind` is not determined, the gate (`Log.determination_gate`)
leaves it no snapshot-sound scheme, so no scheme discharges any part
(`no_seed_discharged`); and every seed stays on the open surface whatever the
evidence (`seeds_always_residual`). Together these are the **trust owed at the seeds**
(`seeds_undischargeable_and_residual`), a corollary of the gate: an
artifact's trust bottoms out at its declared seeds, and no verifier removes
them.

That `φ_bind` is not determined (`hfiber`) is the domain's hypothesis,
stated by the domain and never proved here: that what its seeds bind reads
the world, not the log. For a domain whose binding claim is determined the
gate does not apply, and only the residual half remains.

`Discharges` is a relation, not two facts riding in a pair:
`discharges_forces_binding` consumes both halves in one step, and at a seed
it reads the empty log (`discharges_seed_iff_certifies_empty`).
`no_seed_discharged` needs only the first half, because the gate's verdict
does not depend on the part.

## What a log determines

Whether a part is closed is not determined by the evidence record while the
part is the context (`Evidence.closedClaim_not_determined`): the artifact is
what is unrecorded. A realization records it, more or less. The count
realization records too little: no function of an artifact's log recovers its
open surface (`openSurface_not_function_of_record`). The realization that
records the parts recovers it from the log alone (`openSurface_of_linRecord`).
Record the parts and their edges, and the record determines what is open.

A domain constructs its realization: `Evidence.SuretyLite.suretyRealization`
builds one from a single entry, so the surety instance's trust owed at the seeds takes no
realization as a hypothesis.
-/

namespace Evidence

open Factoring Log

variable {Payload Entry Context : Type}

-- ===========================================================================
-- RecordRealization — an artifact's parts as logs
-- ===========================================================================

/-- **A record realization for `a`**: the domain-supplied map from `a`'s
    parts into logs, subject to (R1) dependency-order faithfulness and (R2)
    the seed boundary — both scoped to `a`'s own closure, not the whole
    `Node Payload` type. **Why scoped:** every statement over a realization
    is about one artifact `a` (`Discharges`, the trust owed at the seeds); `recordOf` is
    never consulted outside `depclosure a`. The unscoped version demanded a
    property no statement uses — `∀ m : Node Payload, m.seed? = true ↔
    m.id = 0` is REFUTABLE by `Node.ground 5 true`, a value no domain's
    builder ever constructs but the open `Node` type still contains, and no
    refinement of a builder's own signature changes what `Node.ground`/
    `Node.derived` — the type's OWN constructors — allow. Scoping to
    `depclosure a` weakens nothing those statements use and makes the
    obligation exactly the theorem a real builder's structure can prove
    (`countRecordOf_faithful` below, discharged unconditionally). Bundled as a structure —
    function plus the properties it must satisfy — mirroring
    `Factoring.Commitment`'s own shape; never constructed in the neutral core,
    always supplied by the domain whose record it is. -/
structure RecordRealization (Payload Entry : Type) (a : Node Payload) where
  /-- The embedding itself — a total function; only its BEHAVIOR on
      `depclosure a` is constrained below. -/
  recordOf : Node Payload → Record Entry
  /-- (R1) Dependency-order faithfulness, scoped to `a`'s closure: for every
      `n` in it, everything `n` depends on (within that same closure)
      records a genuine prefix of `n`'s own record. `m ∈ depclosure a` is
      not separately required — it follows from `n ∈ depclosure a` and
      `m ∈ depclosure n`, and no theorem here needs it stated twice. -/
  faithful : ∀ n ∈ depclosure a, ∀ m ∈ depclosure n, recordOf m ⊑ recordOf n
  /-- (R2) The seed boundary, scoped to `a`'s closure: a seed within it is
      exactly a node whose record commits no prior entries. -/
  seedBoundary : ∀ m ∈ depclosure a, m.seed? = true ↔ recordOf m = []

section RecordRealizationNonvacuity

/-! ## `countRealization` — a realization that reads no artifact

**Finding: a realization that reads only the part it is applied to cannot
carry content.** For ANY `Payload`, a `recordOf` computed from each node value
alone, whose value on a `.derived` node varies with that node's OWN payload
(an injective — or even just non-constant — `encode : Payload → Entry` folded
into a per-node entry), CANNOT satisfy (R1) once a closure contains a
`.derived` node with two or more non-seed inputs — which `Node Payload`
always admits. Proof: let `n` have non-seed siblings `c₁ ≠ c₂` among its
inputs. (R1) forces `recordOf c₁ ⊑ recordOf n` and `recordOf c₂ ⊑ recordOf
n`; two prefixes of the SAME list are mutually comparable, so `recordOf c₁ ⊑
recordOf c₂ ∨ recordOf c₂ ⊑ recordOf c₁` is forced too. A `recordOf` that
reads only the node it is applied to cannot depend on `c₂` (its sibling) or
on `n` (its parent), so this comparability must already hold between `c₁` and
`c₂` as STANDALONE values, and nothing about two independently encoded
payloads guarantees it. The only escape for such a `recordOf` is a non-seed
range totally ordered regardless of content — exactly what a LENGTH (count)
does. `countRealization` below is that construction.

The finding binds only realizations that read no artifact. A
`RecordRealization` is scoped to one artifact `a`, and its `recordOf` may read
`a`: `linRealization` (below) lists `a`'s closure once and records each part
by its position in that one listing, which arranges the comparability the
argument above asks for, and so carries the parts themselves at the same
prefix order. -/

/-- The post-order size: seeds contribute `0`; every other node contributes
    `1` plus its inputs' sizes (summed — a DAG-shared input is counted once
    per path to it, which only strengthens the monotonicity `faithful`
    below needs, never weakens it). -/
def recCount : Node Payload → Nat
  | .ground _ true => 0
  | .ground _ false => 1
  | .derived _ _ inputs => 1 + (inputs.attach.map (fun p => recCount p.1)).sum
termination_by m => sizeOf m
decreasing_by
  simp_wf
  have := List.sizeOf_lt_of_mem p.2
  omega

theorem recCount_eq_zero_iff_seed (m : Node Payload) : recCount m = 0 ↔ m.seed? = true := by
  cases m with
  | ground i s => cases s <;> simp [recCount, Node.seed?]
  | derived i p inputs => simp [recCount, Node.seed?]

/-- A single term of a `List Nat` sum is bounded by the sum — this
    Mathlib-free package proves the one fact `recCount_mono` needs directly
    rather than importing a general-purpose ordered-sum library. -/
theorem le_sum_of_mem {l : List Nat} {x : Nat} (hx : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
      simp only [List.mem_cons] at hx
      simp only [List.sum_cons]
      rcases hx with rfl | hx
      · omega
      · have := ih hx; omega

/-- **(R1)'s content, proved by the SAME well-founded recursion `recCount`
    itself uses**: a node's size never exceeds any ancestor's — the
    `List.replicate`-based `⊑` this licenses (`countRecordOf_faithful`
    below) is where it cashes out. -/
theorem recCount_mono (m : Node Payload) :
    ∀ n : Node Payload, m ∈ depclosure n → recCount m ≤ recCount n
  | .ground i s, hmem => by
      simp only [depclosure, List.mem_cons, List.not_mem_nil, or_false] at hmem
      subst hmem
      exact Nat.le_refl _
  | .derived i payload inputs, hmem => by
      simp only [depclosure, List.mem_cons] at hmem
      rcases hmem with rfl | hmem
      · exact Nat.le_refl _
      · simp only [List.mem_flatMap] at hmem
        obtain ⟨q, hq, hmq⟩ := hmem
        have h1 : recCount m ≤ recCount q.1 := recCount_mono m q.1 hmq
        have h2 : recCount q.1 ≤ (inputs.attach.map (fun p => recCount p.1)).sum :=
          le_sum_of_mem (List.mem_map_of_mem hq)
        simp only [recCount]
        omega
termination_by n => sizeOf n
decreasing_by
  simp_wf
  have := List.sizeOf_lt_of_mem q.2
  omega

/-- The realization itself: `recCount` entries of one given `e`. Parametric
    in a single `Entry` — `Entry`, `Core.Verification.AtTheLog`'s own type parameter, carries
    no inhabitedness assumption, so this (like every entry-parametric witness
    in the corpus, e.g. `Factoring.present`) takes one as a
    hypothesis rather than manufacturing it. -/
def countRecordOf (e : Entry) (m : Node Payload) : Record Entry := List.replicate (recCount m) e

theorem countRecordOf_seedBoundary (e : Entry) (m : Node Payload) :
    m.seed? = true ↔ countRecordOf e m = [] := by
  rw [← recCount_eq_zero_iff_seed, countRecordOf, List.replicate_eq_nil_iff]

theorem countRecordOf_faithful (e : Entry) :
    ∀ m n : Node Payload, m ∈ depclosure n → countRecordOf e m ⊑ countRecordOf e n := by
  intro m n hmem
  obtain ⟨k, hk⟩ := Nat.le.dest (recCount_mono m n hmem)
  refine ⟨List.replicate k e, ?_⟩
  show countRecordOf e n = countRecordOf e m ++ List.replicate k e
  simp only [countRecordOf, ← hk]
  induction recCount m with
  | zero => simp
  | succ j ih => rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, ih, List.cons_append]

/-- **Non-vacuity of `RecordRealization` itself**: R1 and R2 are jointly
    satisfiable, not merely individually statable, unconditionally — no
    hypothesis on `a` needed at all, since `countRecordOf_faithful`/
    `countRecordOf_seedBoundary` already hold for the FULL `Node Payload`
    type, a fortiori for any `depclosure a` restriction of it. -/
def countRealization (e : Entry) (a : Node Payload) : RecordRealization Payload Entry a where
  recordOf := countRecordOf e
  faithful := fun n _ m hmem => countRecordOf_faithful e m n hmem
  seedBoundary := fun m _ => countRecordOf_seedBoundary e m

end RecordRealizationNonvacuity

section Linearization

/-! ## `linRealization` — a realization that carries the parts

The count realization forgets every part's identity. A realization may
instead record the parts themselves, `Entry := Node Payload`, because
`RecordRealization` is scoped to one artifact `a` and its `recordOf` may read
`a`. List `a`'s closure in preorder, `depclosure a`; there every occurrence of
a part is followed by that part's own closure (`depclosure_occurrence`). Record
a non-seed part as the reverse of the suffix of that listing from the part's
last occurrence (`lastSuffix`), and a seed as `[]`. Each part's record is then
a prefix of every part that depends on it, so (R1) holds at `⊑`, and (R2)
holds by the seed clause. The record of a non-seed artifact ends in the
artifact itself, so under this realization the open surface is a function of
the record (`openSurface_of_linRecord`). -/

/-- The suffix of `l` from the last occurrence of `m`, empty when `m` does not
    occur. -/
def lastSuffix {α : Type} [DecidableEq α] : List α → α → List α
  | [], _ => []
  | x :: xs, m => if m ∈ xs then lastSuffix xs m else if x = m then x :: xs else []

theorem lastSuffix_spec {α : Type} [DecidableEq α] : ∀ (l : List α) (m : α), m ∈ l →
    ∃ pre post, l = pre ++ m :: post ∧ lastSuffix l m = m :: post ∧ m ∉ post
  | [], _, h => nomatch h
  | x :: xs, m, h => by
      by_cases hm : m ∈ xs
      · obtain ⟨pre, post, h1, h2, h3⟩ := lastSuffix_spec xs m hm
        exact ⟨x :: pre, post, by simp [h1], by simp [lastSuffix, hm, h2], h3⟩
      · have hx : x = m := by
          rcases List.mem_cons.mp h with h | h
          · exact h.symm
          · exact absurd h hm
        subst hx
        exact ⟨[], xs, rfl, by simp [lastSuffix, hm], hm⟩

/-- An element after the last occurrence of `n` has its own last-occurrence
    suffix inside that tail. -/
theorem lastSuffix_tail {α : Type} [DecidableEq α] : ∀ (l : List α) (n m : α) (t : List α),
    lastSuffix l n = n :: t → m ∈ t → ∃ x, t = x ++ lastSuffix l m
  | [], _, _, _, h, _ => nomatch h
  | y :: ys, n, m, t, h, hm => by
      by_cases hn : n ∈ ys
      · simp only [lastSuffix, hn, if_true] at h
        obtain ⟨x, hx⟩ := lastSuffix_tail ys n m t h hm
        have hmys : m ∈ ys := by
          obtain ⟨pre, post, h1, h2, _⟩ := lastSuffix_spec ys n hn
          rw [h2] at h; cases h
          rw [h1]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hm)
        exact ⟨x, by rw [hx]; simp [lastSuffix, hmys]⟩
      · by_cases hy : y = n
        · simp only [lastSuffix, hn, if_false, hy, if_true, List.cons.injEq] at h
          obtain ⟨_, rfl⟩ := h
          obtain ⟨pre, post, h1, h2, _⟩ := lastSuffix_spec ys m hm
          have e : lastSuffix (y :: ys) m = lastSuffix ys m := by simp [lastSuffix, hm]
          exact ⟨pre, by rw [e, h2]; exact h1⟩
        · simp [lastSuffix, hn, hy] at h

/-- An occurrence of `n` in a flattened list lies inside one block, and what
    follows it in that block is followed by the rest. -/
theorem flatMap_occurrence {β : Type} {g : β → List (Node Payload)} :
    ∀ (xs : List β) (pre post : List (Node Payload)) (n : Node Payload),
      xs.flatMap g = pre ++ n :: post →
      ∃ x ∈ xs, ∃ pre₁ post₁, g x = pre₁ ++ n :: post₁ ∧ ∃ r, post = post₁ ++ r
  | [], pre, _, _, h => by cases pre <;> simp at h
  | x :: xs, pre, post, n, h => by
      rw [List.flatMap_cons] at h
      rcases List.append_eq_append_iff.mp h with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
      · obtain ⟨y, hy, p₁, q₁, hg, r, hr⟩ := flatMap_occurrence xs a' post n h2
        exact ⟨y, List.mem_cons_of_mem _ hy, p₁, q₁, hg, r, hr⟩
      · cases c' with
        | nil =>
            simp at h1 h2
            obtain ⟨y, hy, p₁, q₁, hg, r, hr⟩ :=
              flatMap_occurrence xs [] post n (by simpa using h2.symm)
            exact ⟨y, List.mem_cons_of_mem _ hy, p₁, q₁, hg, r, hr⟩
        | cons c cs =>
            simp only [List.cons_append, List.cons.injEq] at h2
            obtain ⟨rfl, rfl⟩ := h2
            exact ⟨x, List.mem_cons_self, pre, cs, h1, xs.flatMap g, rfl⟩

/-- **The closure is listed in preorder.** Every occurrence of a part in a
    dependency closure is followed by that part's own closure. -/
theorem depclosure_occurrence : ∀ (d : Node Payload) (pre post : List (Node Payload))
    (n : Node Payload), depclosure d = pre ++ n :: post → ∃ r, n :: post = depclosure n ++ r
  | .ground i s, pre, post, n, h => by
      simp only [depclosure] at h
      cases pre with
      | nil => simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨[], by simp [depclosure]⟩
      | cons _ _ => simp at h
  | .derived i p inputs, pre, post, n, h => by
      rw [depclosure] at h
      cases pre with
      | nil =>
          simp only [List.nil_append, List.cons.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨[], by rw [depclosure]; simp⟩
      | cons q pre' =>
          simp only [List.cons_append, List.cons.injEq] at h
          obtain ⟨y, hy, p₁, q₁, hg, r, hr⟩ := flatMap_occurrence _ pre' post n h.2
          have := List.sizeOf_lt_of_mem y.2
          obtain ⟨r', hr'⟩ := depclosure_occurrence y.1 p₁ q₁ n hg
          exact ⟨r' ++ r, by rw [hr, ← List.cons_append, hr', List.append_assoc]⟩
termination_by d => sizeOf d

variable [DecidableEq Payload]

/-- The record of `m` within `a`: `[]` for a seed, and otherwise the reverse of
    the suffix of `a`'s preorder listing from `m`'s last occurrence. -/
def linRecord (a m : Node Payload) : Record (Node Payload) :=
  if m.seed? then [] else (lastSuffix (depclosure a) m).reverse

/-- **A content-carrying realization at prefix growth.** `linRecord a`
    satisfies (R1) at `⊑` and (R2) on `a`'s closure, with the parts
    themselves as entries. -/
def linRealization (a : Node Payload) : RecordRealization Payload (Node Payload) a where
  recordOf := linRecord a
  faithful := by
    intro n hn m hm
    by_cases hms : m.seed? = true
    · exact ⟨linRecord a n, by simp [linRecord, hms]⟩
    by_cases hns : n.seed? = true
    · have : depclosure n = [n] := by
        cases n with
        | ground i s => simp [depclosure]
        | derived i p xs => simp [Node.seed?] at hns
      rw [this] at hm; simp at hm; subst hm; exact ext_refl _
    obtain ⟨pre, post, h1, h2, _⟩ := lastSuffix_spec _ n hn
    obtain ⟨r, hr⟩ := depclosure_occurrence a pre post n h1
    have hmem : m ∈ n :: post := by rw [hr]; exact List.mem_append_left _ hm
    by_cases hmn : m = n
    · subst hmn; exact ext_refl _
    have hmp : m ∈ post := (List.mem_cons.mp hmem).resolve_left hmn
    obtain ⟨x, hx⟩ := lastSuffix_tail _ n m post h2 hmp
    refine ⟨(n :: x).reverse, ?_⟩
    simp only [linRecord, hms, hns, Bool.false_eq_true, if_false, h2, hx]
    simp
  seedBoundary := by
    intro m hm
    by_cases hs : m.seed? = true
    · simp [linRecord, hs]
    · obtain ⟨_, post, _, h2, _⟩ := lastSuffix_spec _ m hm
      simp [linRecord, hs, h2]

end Linearization

-- ===========================================================================
-- Discharges — a relation
-- ===========================================================================

/-- **`Discharges`**: `S : Scheme oracle () Γ.C φ_bind` discharges `m`'s establishment
    without admission — `S` is snapshot-sound for the domain's binding
    claim, AND `S`'s verifier accepts a certificate for `m`'s OWN record
    under the realization `ρ`.
    `ρ.recordOf` is a total function, so `Discharges` itself needs no
    membership proof — only `ρ`'s TYPE names the `a` its properties are
    scoped to. -/
def Discharges {Comm : Type} {a : Node Payload} (Γ : Factoring.Commitment (prefixGrowth Entry) Comm) (φ_bind : Claim Entry Context)
    (ρ : RecordRealization Payload Entry a) (S : Scheme oracle () Γ.C φ_bind) (m : Node Payload) : Prop :=
  SnapshotSound S ∧ ∃ c, S.V (Γ.C (ρ.recordOf m)) c

/-- **The joint-consumption witness.** `hsound` (from the FIRST conjunct) is
    a function `∀ w c, S.V (Γ.C w) c → ∀ ξ, φ_bind w ξ`; applying it to `c`
    and `hc` (from the SECOND conjunct, at `w := ρ.recordOf m` specifically
    — `m`'s own record under `ρ`, nothing else) is the one proof step that
    genuinely needs both halves of `Discharges` — the first half alone is a
    function with nothing to apply it to, the second alone is an
    unauthenticated acceptance with no guarantee it means anything. -/
theorem discharges_forces_binding {Comm : Type} {a : Node Payload} (Γ : Factoring.Commitment (prefixGrowth Entry) Comm)
    (φ_bind : Claim Entry Context) (ρ : RecordRealization Payload Entry a) (S : Scheme oracle () Γ.C φ_bind) (m : Node Payload)
    (h : Discharges Γ φ_bind ρ S m) : ∀ ξ, φ_bind (ρ.recordOf m) ξ := by
  obtain ⟨hsound, c, hc⟩ := h
  exact fun ξ => hsound (ρ.recordOf m) c hc _ ξ rfl

/-- **The seed-specific content R2 buys.** For a seed IN `a`'s closure,
    `Discharges` reduces to "S certifies at the EMPTY record" — a fact
    genuinely different from discharging any other node (which would
    certify at that node's own, generally nonempty, record). Uses R2
    (`ρ.seedBoundary`, needing `hm : m ∈ depclosure a` now that it is
    scoped) to rewrite `ρ.recordOf m` to `[]` under the seed hypothesis —
    the part's seed flag and the realization's own law combining to
    produce a fact about the log, not decoration. -/
theorem discharges_seed_iff_certifies_empty {Comm : Type} {a : Node Payload} (Γ : Factoring.Commitment (prefixGrowth Entry) Comm)
    (φ_bind : Claim Entry Context) (ρ : RecordRealization Payload Entry a) (S : Scheme oracle () Γ.C φ_bind) (m : Node Payload)
    (hm : m ∈ depclosure a) (hseed : m.seed? = true) :
    Discharges Γ φ_bind ρ S m ↔ SnapshotSound S ∧ ∃ c, S.V (Γ.C []) c := by
  have hrec : ρ.recordOf m = [] := (ρ.seedBoundary m hm).mp hseed
  rw [Discharges, hrec]

-- ===========================================================================
-- The gate: nothing is discharged
-- ===========================================================================

/-- **No seed is discharged.** Under the domain's own `hfiber`, no scheme
    discharges `m` —
    genuinely `m`-independent: `Discharges` demands `SnapshotSound S`, and
    `hfiber`, via `Log.determination_gate`, rules out every
    `SnapshotSound` scheme for `φ_bind` outright, regardless of which record
    it would have certified. This is exactly the half of `Discharges` that
    does NOT need `ρ` — the half that does is
    `discharges_forces_binding`/`discharges_seed_iff_certifies_empty`. -/
theorem no_seed_discharged {Comm : Type} {a : Node Payload} (Γ : Factoring.Commitment (prefixGrowth Entry) Comm)
    (φ_bind : Claim Entry Context) (hfiber : ¬ Factoring.Determined φ_bind) (ρ : RecordRealization Payload Entry a)
    (S : Scheme oracle () Γ.C φ_bind) (m : Node Payload) :
    ¬ Discharges Γ φ_bind ρ S m :=
  fun h => determination_gate hfiber ⟨S, h.1⟩

-- ===========================================================================
-- Discharges — non-vacuity (positively inhabited, for any realization)
-- ===========================================================================

section DischargesNonvacuity

/-- The trivial binding claim: holds everywhere, at every record AND every
    context — genuinely context-free by inspection, not merely `Determined`
    (a weaker, context-INDEPENDENT-VALUE fact) in the sense the general
    machinery below would need. Used only to witness that `Discharges` is
    genuinely SATISFIABLE in general (contrast `no_seed_discharged`, where
    `hfiber` makes it never hold). -/
def trivialClaim (Entry Context : Type) : Claim Entry Context := fun _ _ => True

/-- **Hand-built, not routed through `snapshot_oracle`.** That general
    machinery builds a verifier that recomputes the commitment and checks a
    certificate carrying a context at which the claim holds. `trivialClaim`
    never needs to inspect `ξ` at all, so the always-accepting verifier below
    is `SnapshotSound` by a one-line `trivial`, with no certificate to carry:
    the difference between "a scheme exists because the claim is
    `Determined`" and "THIS claim needs no certificate at all." -/
def trivialScheme {Comm : Type} (Γ : Factoring.Commitment (prefixGrowth Entry) Comm) : Scheme oracle () Γ.C (trivialClaim Entry Context) where
  Proof := Unit
  eP := ()
  V := fun _ _ => True
  dec := trivial
  complete := fun _ _ _ => ⟨(), trivial⟩

theorem trivialScheme_snapshotSound {Comm : Type} (Γ : Factoring.Commitment (prefixGrowth Entry) Comm) :
    SnapshotSound (φ := trivialClaim Entry Context) (trivialScheme Γ) :=
  fun _ _ _ _ _ _ => trivial

theorem trivialClaim_scheme_exists {Comm : Type} (Γ : Factoring.Commitment (prefixGrowth Entry) Comm) :
    ∃ S : Scheme oracle () Γ.C (trivialClaim Entry Context), SnapshotSound S :=
  ⟨trivialScheme Γ, trivialScheme_snapshotSound Γ⟩

/-- `Discharges` is inhabited FOR ANY node `m` and ANY realization `ρ` — not
    just seeds: `trivialClaim`'s scheme accepts a certificate at every
    record (its completeness is unconditional), so applying `S.complete`
    AT `ρ.recordOf m` specifically produces the second conjunct. This is the
    check that `Discharges` is not vacuous — were it identically `False`
    (or the two conjuncts unreachable together), neither
    `no_seed_discharged` nor this witness would say anything. **`ξ` is an explicit parameter, not `default`**: the
    conclusion never mentions `ξ` (`Discharges` has none), so manufacturing
    one internally would only be for `S.complete`'s sake — and manufacturing
    a `Context` value from a bare `[Nonempty Context]` instance needs
    `Classical.choice`. Taking `ξ` from the caller keeps this theorem, and
    everything in `Evidence/` that depends on it, in that choice's absence. -/
theorem discharges_nonvacuous {Comm : Type} {a : Node Payload} (Γ : Factoring.Commitment (prefixGrowth Entry) Comm)
    (ρ : RecordRealization Payload Entry a) (m : Node Payload) (ξ : Context) :
    ∃ S : Scheme oracle () Γ.C (trivialClaim Entry Context), Discharges Γ (trivialClaim Entry Context) ρ S m := by
  obtain ⟨S, hS⟩ := trivialClaim_scheme_exists Γ
  obtain ⟨c, hc⟩ := S.complete (ρ.recordOf m) ξ trivial
  exact ⟨S, hS, c, hc⟩

end DischargesNonvacuity

-- ===========================================================================
-- The trust owed at the seeds: a corollary of the gate
-- ===========================================================================

variable {Label Signer : Type} [DecidableEq Label]

/-- **The trust owed at the seeds.** Under the domain's `hfiber`, no scheme
    `S : Scheme oracle () Γ.C φ_bind` is snapshot-sound, so none discharges
    any seed under any realization (`no_seed_discharged`, the gate applied to
    the binding claim), and every seed `m` in `a`'s closure stays on `a`'s
    open surface whatever the evidence (`seeds_always_residual`,
    `classify`'s own cascade). -/
theorem seeds_undischargeable_and_residual {Comm : Type} (Γ : Factoring.Commitment (prefixGrowth Entry) Comm)
    (φ_bind : Claim Entry Context) (hfiber : ¬ Factoring.Determined φ_bind) (a : Node Payload)
    (wellFormed : Payload → Bool) (labelOf : Payload → Label) (closureOk : Payload → Bool)
    (P : Policy Signer) (σ : EvidenceRecord Signer Label) :
    ∀ S : Scheme oracle () Γ.C φ_bind, ∀ m ∈ depclosure a, m.seed? = true →
      ¬ SnapshotSound S ∧ m ∈ openSurface wellFormed labelOf closureOk P σ a :=
  fun S m hmem hseed =>
    ⟨fun h => determination_gate hfiber ⟨S, h⟩,
     seeds_always_residual wellFormed labelOf closureOk P σ a m hmem hseed⟩

-- ===========================================================================
-- The open surface is not a function of the record
-- ===========================================================================

/-! This section asks whether `openSurface` FACTORS through `recordOf` at all
— whether the accounting could, in principle, be recomputed from the log a
realization supplies rather than from `Node Payload` directly.

**The witness.** `wNode` (`Evidence.Accounting`) and `wUntargeted` below share
one shape: a single `.derived` node over one seed input, so `recCount` — and
hence `countRecordOf e`, for any fixed `e : Entry` — agrees on both, *as the
same function*, not merely as equal values (`countRealization`'s `recordOf`
field is `countRecordOf e`, which never consults its scoping argument `a` at
all). They differ only in `id`: `wNode` carries `1`, the id `wEvidence`'s evidence
targets; `wUntargeted` carries `2`, which `wEvidence` targets nothing. Under the
SAME `wWellFormed`/`wLabelOf`/`wClosureOk`/`wPolicy`/`wEvidence`, that one-field
difference is invisible to the record (`recCount` never reads `id`) but
decisive for `classify`: `wNode` closes (`wNode_total`'s computation) and so
is *absent* from its own open surface, while `wUntargeted` fails
establishment outright (`established` tests for a vouch keyed to its OWN
`id`, and none exists) and so is *present* in its own open surface — visible
at a glance as membership in a list, not a fact requiring a decision
procedure to see.

**What this rules out.** No function `F : Record → List (Node Payload)` can
recover `openSurface a` from `ρ.recordOf a` alone, for a fixed accounting
context (`wellFormed`, `labelOf`, `closureOk`, `P`, `σ`) and *varying over every
domain-supplied `RecordRealization`* — `openSurface_not_function_of_record`
below derives a contradiction from assuming one exists. So the record a
realization supplies need not determine the accounting: `Node`'s `id` (and,
by the same argument applied to `established`/`corroborated`, its `payload`)
carries information `classify` depends on that a faithful (R1),
seed-respecting (R2) realization is not obliged to retain, and
`countRealization` collapses it by construction.

**What this does NOT rule out.**
- It does not question `openSurface`'s own definition: `openSurface` is,
  trivially and by construction, a function of `(Node Payload, wellFormed, labelOf,
  closureOk, P, σ)` — the five arguments it is literally applied to. The claim
  concerns only whether it *additionally* factors through the strictly
  smaller quotient `recordOf` induces on `Node Payload`.
- It does not show every `RecordRealization` collapses `id`/`payload`, nor
  that the accounting cannot be read from a record. `linRealization` records
  the parts themselves, at the same prefix order, and under it the open
  surface of every non-seed artifact is a function of the record
  (`openSurface_of_linRecord`): record the parts and their edges, and the
  record determines what is open. What this section shows is that a record
  NEED not determine it, and `countRealization` is a genuine
  `RecordRealization` witnessing that — one witness suffices to refute a
  universally-quantified `∃ F`.
- It does not touch the trust owed at the seeds, which consumes a realization only
  for `Discharges`, never as a purported *source* for `openSurface`. This
  section is the one place the two are compared directly. -/

section RecordDoesNotDetermineTrustSurface

/-- The second witness graph, sharing `wNode`'s shape (one `.derived` node over
    one seed input — so the same `recCount`, hence the same `countRecordOf e`
    value, for any `e`) but a different `id`: `2`, which `wEvidence`'s evidence
    (keyed to `1`) does not target. -/
def wUntargeted : Node Unit := .derived 2 () [Node.ground 0 true]

/-- `wUntargeted` fails establishment outright: `wEvidence`'s only vouch targets
    id `1`, not `wUntargeted.id = 2`, so `classify` cannot even reach the
    corroboration/closure conjuncts — the establishment clause fires first. -/
theorem wUntargeted_anonymous :
    classify wWellFormed wLabelOf wClosureOk wPolicy wEvidence wUntargeted = .anonymous := by
  have hChk : established wWellFormed wLabelOf wPolicy wEvidence 2 () = false := by
    simp [established, wWellFormed, wPolicy, wEvidence]
  show classify wWellFormed wLabelOf wClosureOk wPolicy wEvidence (Node.derived 2 () [Node.ground 0 true]) = _
  simp [classify, hChk]

/-- `wUntargeted` sits in its own open surface — the visible half of the
    difference: unlike `wNode` (`wNode_total`), it never closes. -/
theorem wUntargeted_mem_own_openSurface :
    wUntargeted ∈ openSurface wWellFormed wLabelOf wClosureOk wPolicy wEvidence wUntargeted := by
  simp only [openSurface, List.mem_filter]
  refine ⟨self_mem_depclosure wUntargeted, ?_⟩
  simp [wUntargeted_anonymous]

/-- **The record is the same VALUE, by the same function, at both roots.**
    `countRealization e a`'s `recordOf` field is `countRecordOf e`, which
    never consults `a` at all — and the two roots also happen to share the
    same `recCount` (both are one `.derived` node over one seed input), so
    the SAME function returns the SAME value at both. This is not "two
    records that happen to compute equal by coincidence of content," it is
    one function, applied to two different artifacts,
    landing on one value — discharging vacuity guard 3 in its strongest
    form. -/
theorem wNode_wUntargeted_recordOf_eq (e : Entry) :
    (countRealization e wNode).recordOf wNode = (countRealization e wUntargeted).recordOf wUntargeted := by
  show countRecordOf e wNode = countRecordOf e wUntargeted
  have h1 : recCount wNode = 1 := by
    show recCount (Node.derived 1 () [Node.ground 0 true]) = 1
    simp [recCount]
  have h2 : recCount wUntargeted = 1 := by
    show recCount (Node.derived 2 () [Node.ground 0 true]) = 1
    simp [recCount]
  simp [countRecordOf, h1, h2]

/-- **The open surfaces genuinely differ**, `wWellFormed`/`wLabelOf`/`wClosureOk`/
    `wPolicy`/`wEvidence` held fixed throughout (vacuity guard 2): `wUntargeted`
    belongs to its own surface, but `wNode`'s surface is confined to `wNode`'s
    own two-element closure (`{wNode, Node.ground 0 true}`, computed exactly
    as `wNode_total` computes it) and `wUntargeted` (id `2`) is neither — so
    equal surfaces would place `wUntargeted` inside a closure it structurally
    cannot belong to. -/
theorem wNode_wUntargeted_openSurface_ne :
    openSurface wWellFormed wLabelOf wClosureOk wPolicy wEvidence wNode ≠
      openSurface wWellFormed wLabelOf wClosureOk wPolicy wEvidence wUntargeted := by
  intro heq
  have hmem : wUntargeted ∈ openSurface wWellFormed wLabelOf wClosureOk wPolicy wEvidence wNode := by
    rw [heq]; exact wUntargeted_mem_own_openSurface
  have hdep : wUntargeted ∈ depclosure wNode := (List.mem_filter.mp hmem).1
  have hlist : depclosure wNode = [Node.derived 1 () [Node.ground 0 true], Node.ground 0 true] := by
    show depclosure (Node.derived 1 () [Node.ground 0 true]) = _
    rw [depclosure]; simp [depclosure]
  rw [hlist] at hdep
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hdep
  rcases hdep with h | h <;> simp [wUntargeted] at h

/-- **The open surface is not a function of the record.** No `F : Record →
    List (Node Unit)` recovers `openSurface a` from `ρ.recordOf a` alone,
    uniformly over every `a` and every `ρ : RecordRealization Unit a` —
    `wNode` and `wUntargeted`, both genuinely realized by
    `countRealization e` (its `faithful` and `seedBoundary` fields
    discharged by `countRecordOf_faithful`/`countRecordOf_seedBoundary`,
    never postulated), have the IDENTICAL record
    value at their own roots (`wNode_wUntargeted_recordOf_eq`) but DIFFERENT
    open surfaces (`wNode_wUntargeted_openSurface_ne`), `wWellFormed`/`wLabelOf`/
    `wClosureOk`/`wPolicy`/`wEvidence` fixed throughout: `F` would have to equal
    both. A record need not determine the accounting; one that records the
    parts does (`openSurface_of_linRecord`) — see the section docstring above
    for what this claim does and does not cover. -/
theorem openSurface_not_function_of_record (e : Entry) :
    ¬ ∃ F : Record Entry → List (Node Unit),
        ∀ (a : Node Unit) (ρ : RecordRealization Unit Entry a),
          openSurface wWellFormed wLabelOf wClosureOk wPolicy wEvidence a = F (ρ.recordOf a) := by
  rintro ⟨F, hF⟩
  apply wNode_wUntargeted_openSurface_ne
  rw [hF wNode (countRealization e wNode), hF wUntargeted (countRealization e wUntargeted),
    wNode_wUntargeted_recordOf_eq e]

/-- **A record that carries the parts determines the open surface.** Under
    `linRealization`, at prefix growth, the record of every non-seed artifact
    ends in the artifact itself, so one function of the record recovers its
    open surface, for a fixed accounting context, uniformly over every
    non-seed artifact. Seeds are excluded by (R2): every seed's record is
    `[]`. -/
theorem openSurface_of_linRecord [DecidableEq Payload] {Label Signer : Type} [DecidableEq Label]
    (wellFormed : Payload → Bool) (labelOf : Payload → Label) (closureOk : Payload → Bool)
    (P : Policy Signer) (σ : EvidenceRecord Signer Label) :
    ∃ F : Record (Node Payload) → List (Node Payload), ∀ a : Node Payload, a.seed? = false →
      openSurface wellFormed labelOf closureOk P σ a = F ((linRealization a).recordOf a) := by
  refine ⟨fun r => match r.getLast? with
    | some x => openSurface wellFormed labelOf closureOk P σ x
    | none => [], fun a ha => ?_⟩
  obtain ⟨_, post, _, h2, _⟩ := lastSuffix_spec _ a (self_mem_depclosure a)
  simp [linRealization, linRecord, ha, h2]

end RecordDoesNotDetermineTrustSurface

end Evidence
