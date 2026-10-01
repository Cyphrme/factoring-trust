import Core
import Docimastic.Accounting

/-!
# Docimastic — Ceiling: the gate's scheme-world result forces the accounting-world
# trust surface to contain the seeds, for every scheme

The determination gate (`Factoring.determination_gate`) proves a scheme-world
fact about a binding claim `φ_bind : Claim` and the accounting works over a
closure `a : Node Payload`; nothing in either relates the two. This file
builds that junction: a map from
the accounting world into the scheme world, and a notion of a scheme
discharging a node that genuinely consumes both.

## A conjunction is not a relation

Taking "`S` discharges `m`" to be `m.seed? = true ∧ SnapshotSound S` fails:
every consumer of such a definition projects exactly one component, so it is
two independent facts riding in a pair rather than a relation, and the
non-vacuity of each half is no evidence the two interact. Nor can the
neutral core relate them directly. `Scheme Γ φ_bind`'s only surface is
`Comm`/`Proof` (`V : Comm → Proof → Prop`), and nothing in `Node Payload` —
abstract, carrying no `Record` — can reach it without a map. `Entry` is a
parameter, opaque here, so the core cannot manufacture one: the map is
supplied per domain, a function bundled with the properties it must satisfy,
the same shape `Core.Commitment` takes.

## `RecordRealization` — the embedding, named and required

A **record realization** `ρ : RecordRealization Payload Entry` is `recordOf : Node
Payload → Record` satisfying:
- **(R1) faithful** — dependency-order faithfulness: `m ∈ depclosure n →
  recordOf m ⊑ recordOf n`, so building atop an artifact EXTENDS its record.
- **(R2) seedBoundary** — a node is a seed exactly when its record commits no
  prior entries: `m.seed? = true ↔ recordOf m = []`. This ties the
  accounting-side seed flag to a scheme-side FACT ABOUT THE RECORD, not to a
  bare Boolean sitting next to an unrelated one.

`countRealization` below (parametric in one `Entry`, since the parameter
carries no inhabitedness assumption) proves R1 and R2 jointly satisfiable —
the structure itself is non-vacuous before anything is built on it. It
forgets every part's identity. `linRealization` is a second realization, at
the same prefix order, that records the parts themselves, and under it the
record determines the open surface (`openSurface_of_linRecord`).

## `Discharges` — a genuine relation

`Discharges Γ φ_bind ρ S m := SnapshotSound S ∧ ∃ c, S.V (Γ.C (ρ.recordOf m))
c` — "S certifies m's establishment from `ρ.recordOf m` alone." Some proof
consumes both components in one step: `discharges_forces_binding` applies the
first component (a function), `hsound (ρ.recordOf m) c hc`, to witnesses
extracted from the second, so neither half is discardable there.
`no_seed_discharged` proves its conclusion from `SnapshotSound S` alone,
because that fact — `hfiber` rules out every `SnapshotSound` scheme for
`φ_bind` — is genuinely `m`-independent; the joint content lives in
`discharges_forces_binding` and `discharges_seed_iff_certifies_empty`, not in
`no_seed_discharged`.

## A vouch's warrant

Refutation, stated growth-generically in `Core.Growth`, holds over the evidence
record, which grows by inclusion: a vouch and a refutation of it both endure,
and every verdict read at an evidence record endures as of that record
(`vouch_refutation_endures`). That is what testimony's authority rests on: a
false vouch stays on record as false.

## The instance constructs its realization

An unconstructed `ρ` only shows the ceiling holds IF a realization exists;
it never shows one does. `Instance.SuretyLite.suretyRealization` builds its
realization concretely from one entry `e0`, so `surety_ceiling` takes no `ρ`
argument. The instance's model (`LitePayload`) is local to this repository
and self-contained.
-/

namespace Docimastic

open Factoring

variable {Payload Entry Context : Type}

-- ===========================================================================
-- RecordRealization — the missing embedding
-- ===========================================================================

/-- **A record realization for `a`**: the domain-supplied map from the
    accounting world into the scheme world, subject to (R1) dependency-order
    faithfulness and (R2) the seed boundary — both scoped to `a`'s own
    closure, not the whole `Node Payload` type. **Why scoped:**
    the ceiling itself is always a statement about one specific `a`
    (`Docimastic.ceiling` takes it as a parameter); `recordOf` is never
    consulted outside `depclosure a`. The unscoped version demanded a
    property the theorem never uses — `∀ m : Node Payload, m.seed? = true ↔
    m.id = 0` is REFUTABLE by `Node.ground 5 true`, a value no domain's
    builder ever constructs but the open `Node` type still contains, and no
    refinement of a builder's own signature changes what `Node.ground`/
    `Node.derived` — the type's OWN constructors — allow. Scoping to
    `depclosure a` weakens nothing the ceiling depends on and makes the
    obligation exactly the theorem a real builder's structure can prove
    (`countRecordOf_faithful` below, discharged unconditionally). Bundled as a structure —
    function plus the properties it must satisfy — mirroring
    `Factoring.Commitment`'s own shape; never constructed in the neutral core,
    always supplied by the instance whose record it is. -/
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
    in a single `Entry` — `Entry`, `Core.Model`'s own type parameter, carries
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
-- Discharges, second attempt — a genuine relation
-- ===========================================================================

/-- **`Discharges`**: `S : Scheme Γ φ_bind` discharges `m`'s establishment
    without admission — `S` is snapshot-sound for the domain's binding
    claim, AND `S`'s verifier accepts a certificate for `m`'s OWN record
    under the realization `ρ`.
    `ρ.recordOf` is a total function, so `Discharges` itself needs no
    membership proof — only `ρ`'s TYPE names the `a` its properties are
    scoped to. -/
def Discharges {Comm : Type} {a : Node Payload} (Γ : Factoring.Commitment (prefixGrowth Entry) Comm) (φ_bind : Claim Entry Context)
    (ρ : RecordRealization Payload Entry a) (S : Scheme Γ φ_bind) (m : Node Payload) : Prop :=
  SnapshotSound S ∧ ∃ c, S.V (Γ.C (ρ.recordOf m)) c

/-- **The joint-consumption witness.** `hsound` (from the FIRST conjunct) is
    a function `∀ w c, S.V (Γ.C w) c → ∀ ξ, φ_bind w ξ`; applying it to `c`
    and `hc` (from the SECOND conjunct, at `w := ρ.recordOf m` specifically
    — `m`'s own record under `ρ`, nothing else) is the one proof step that
    genuinely needs both halves of `Discharges` — the first half alone is a
    function with nothing to apply it to, the second alone is an
    unauthenticated acceptance with no guarantee it means anything. -/
theorem discharges_forces_binding {Comm : Type} {a : Node Payload} (Γ : Factoring.Commitment (prefixGrowth Entry) Comm)
    (φ_bind : Claim Entry Context) (ρ : RecordRealization Payload Entry a) (S : Scheme Γ φ_bind) (m : Node Payload)
    (h : Discharges Γ φ_bind ρ S m) : ∀ ξ, φ_bind (ρ.recordOf m) ξ := by
  obtain ⟨hsound, c, hc⟩ := h
  exact hsound (ρ.recordOf m) c hc

/-- **The seed-specific content R2 buys.** For a seed IN `a`'s closure,
    `Discharges` reduces to "S certifies at the EMPTY record" — a fact
    genuinely different from discharging any other node (which would
    certify at that node's own, generally nonempty, record). Uses R2
    (`ρ.seedBoundary`, needing `hm : m ∈ depclosure a` now that it is
    scoped) to rewrite `ρ.recordOf m` to `[]` under the seed hypothesis —
    the accounting-side flag and the realization's own law combining to
    produce a scheme-world fact, not decoration. -/
theorem discharges_seed_iff_certifies_empty {Comm : Type} {a : Node Payload} (Γ : Factoring.Commitment (prefixGrowth Entry) Comm)
    (φ_bind : Claim Entry Context) (ρ : RecordRealization Payload Entry a) (S : Scheme Γ φ_bind) (m : Node Payload)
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
    `hfiber`, via `Factoring.determination_gate`, rules out every
    `SnapshotSound` scheme for `φ_bind` outright, regardless of which record
    it would have certified. This is exactly the half of `Discharges` that
    does NOT need `ρ` — the half that does is
    `discharges_forces_binding`/`discharges_seed_iff_certifies_empty`. -/
theorem no_seed_discharged {Comm : Type} {a : Node Payload} (Γ : Factoring.Commitment (prefixGrowth Entry) Comm)
    (φ_bind : Claim Entry Context) (hfiber : ¬ Factoring.Determined φ_bind) (ρ : RecordRealization Payload Entry a)
    (S : Scheme Γ φ_bind) (m : Node Payload) :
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
    genuinely SATISFIABLE in general (contrast `ceiling_nonvacuous` below,
    where `hfiber` makes it never hold). -/
def trivialClaim (Entry Context : Type) : Claim Entry Context := fun _ _ => True

/-- **Hand-built, not routed through `snapshot_oracle`.** That general
    machinery builds a verifier that recomputes the commitment and checks a
    certificate carrying a context at which the claim holds. `trivialClaim`
    never needs to inspect `ξ` at all, so the always-accepting verifier below
    is `SnapshotSound` by a one-line `trivial`, with no certificate to carry:
    the difference between "a scheme exists because the claim is
    `Determined`" and "THIS claim needs no certificate at all." -/
def trivialScheme {Comm : Type} (Γ : Factoring.Commitment (prefixGrowth Entry) Comm) : Scheme Γ (trivialClaim Entry Context) where
  Proof := Unit
  V := fun _ _ => True
  completeness := fun _ _ _ => ⟨(), trivial⟩

theorem trivialScheme_snapshotSound {Comm : Type} (Γ : Factoring.Commitment (prefixGrowth Entry) Comm) :
    SnapshotSound (φ := trivialClaim Entry Context) (trivialScheme Γ) :=
  fun _ _ _ _ => trivial

theorem trivialClaim_scheme_exists {Comm : Type} (Γ : Factoring.Commitment (prefixGrowth Entry) Comm) :
    ∃ S : Scheme Γ (trivialClaim Entry Context), SnapshotSound S :=
  ⟨trivialScheme Γ, trivialScheme_snapshotSound Γ⟩

/-- `Discharges` is inhabited FOR ANY node `m` and ANY realization `ρ` — not
    just seeds: `trivialClaim`'s scheme accepts a certificate at every
    record (its completeness is unconditional), so applying `S.completeness`
    AT `ρ.recordOf m` specifically produces the second conjunct. This is the
    check that `Discharges` is not vacuous — were it identically `False`
    (or the two conjuncts unreachable together), neither
    `no_seed_discharged` nor this witness would say anything. **`ξ` is an explicit parameter, not `default`**: the
    conclusion never mentions `ξ` (`Discharges` has none), so manufacturing
    one internally would only be for `S.completeness`'s sake — and manufacturing
    a `Context` value from a bare `[Nonempty Context]` instance needs
    `Classical.choice`. Taking `ξ` from the caller keeps this theorem, and
    everything in `Docimastic/` that depends on it, in that choice's absence. -/
theorem discharges_nonvacuous {Comm : Type} {a : Node Payload} (Γ : Factoring.Commitment (prefixGrowth Entry) Comm)
    (ρ : RecordRealization Payload Entry a) (m : Node Payload) (ξ : Context) :
    ∃ S : Scheme Γ (trivialClaim Entry Context), Discharges Γ (trivialClaim Entry Context) ρ S m := by
  obtain ⟨S, hS⟩ := trivialClaim_scheme_exists Γ
  obtain ⟨c, hc⟩ := S.completeness (ρ.recordOf m) ξ trivial
  exact ⟨S, hS, c, hc⟩

end DischargesNonvacuity

-- ===========================================================================
-- The seed junction: surface lower bound, genuinely joint
-- ===========================================================================

variable {Label Signer : Type} [DecidableEq Label]

/-- **The quantified-over-schemes seed junction.** For EVERY
    scheme `S : Scheme Γ φ_bind`, every seed `m` in `a`'s closure is
    simultaneously (a) undischargeable by `S` (`no_seed_discharged`, the
    scheme-world side)
    and (b) forced into `a`'s trust surface regardless (`seeds_always_
    residual`, the accounting-world side) — the SAME `m`, in the SAME
    theorem, under the SAME hypothesis. Honest about (a): its own proof does
    not need `ρ` (`no_seed_discharged` is `m`-independent, see its
    docstring) — `ρ` enters here only to give `Discharges` a well-typed
    statement to negate. The genuine node/scheme interaction lives in
    `discharges_forces_binding`, not here; what this theorem adds is `φ_bind`
    and `a` co-occurring in one theorem's conclusion. -/
theorem seeds_undischargeable_and_residual {Comm : Type} (Γ : Factoring.Commitment (prefixGrowth Entry) Comm)
    (φ_bind : Claim Entry Context) (hfiber : ¬ Factoring.Determined φ_bind) (a : Node Payload)
    (ρ : RecordRealization Payload Entry a)
    (wellFormed : Payload → Bool) (labelOf : Payload → Label) (closureOk : Payload → Bool)
    (P : Policy Signer) (σ : EvidenceRecord Signer Label) :
    ∀ S : Scheme Γ φ_bind, ∀ m ∈ depclosure a, m.seed? = true →
      ¬ Discharges Γ φ_bind ρ S m ∧ m ∈ openSurface wellFormed labelOf closureOk P σ a :=
  fun S m hmem hseed =>
    ⟨no_seed_discharged Γ φ_bind hfiber ρ S m,
     seeds_always_residual wellFormed labelOf closureOk P σ a m hmem hseed⟩

-- ===========================================================================
-- The ceiling: minimality attained, not merely bounded
-- ===========================================================================

/-- **Minimality attained.** Under `Total a`, the trust surface is EXACTLY the seed members of
    the closure — not merely bounded below by them (`seeds_always_residual`
    gives that unconditionally) but equal, the "minimality attained" reading
    of the total ceiling. Restates
    `Docimastic.Accounting.total_iff_every_nonseed_closed` (stated in
    accounting-internal terms) in the companion theorem's own vocabulary
    (`openSurface`/seed-filter over `depclosure`). -/
theorem ceiling_minimality (wellFormed : Payload → Bool) (labelOf : Payload → Label)
    (closureOk : Payload → Bool) (P : Policy Signer) (σ : EvidenceRecord Signer Label)
    (a : Node Payload) :
    Total wellFormed labelOf closureOk P σ a ↔
      openSurface wellFormed labelOf closureOk P σ a = (depclosure a).filter (fun m => m.seed?) := by
  constructor
  · intro hTotal
    have hnonseed := (total_iff_every_nonseed_closed wellFormed labelOf closureOk P σ a).mp hTotal
    show (depclosure a).filter (fun m => !decide (classify wellFormed labelOf closureOk P σ m = .closed)) =
        (depclosure a).filter (fun m => m.seed?)
    apply List.filter_congr
    intro m hmem
    by_cases hseed : m.seed? = true
    · simp [hseed, seeds_are_given wellFormed labelOf closureOk P σ m hseed]
    · have hnotseed : m.seed? = false := by simpa using hseed
      simp [hnotseed, hnonseed m hmem hnotseed]
  · intro heq
    apply (total_iff_every_nonseed_closed wellFormed labelOf closureOk P σ a).mpr
    intro m hmem hnotseed
    by_cases hnc : classify wellFormed labelOf closureOk P σ m = .closed
    · exact hnc
    · exfalso
      have hmemSurface : m ∈ openSurface wellFormed labelOf closureOk P σ a := by
        simp only [openSurface, List.mem_filter]
        exact ⟨hmem, by simp [hnc]⟩
      rw [heq] at hmemSurface
      simp only [List.mem_filter] at hmemSurface
      rw [hmemSurface.2] at hnotseed
      exact absurd hnotseed (by simp)

-- ===========================================================================
-- Growth alignment — resolved in two halves
-- ===========================================================================

/-! The accounting-internal half — `EvidenceExt`, `corroborated_mono_evidence`,
`established_mono_evidence`, `classify_closed_mono_evidence` — now lives in
`Docimastic.Classify`, where `corroborated`/`established`/`classify` themselves
are defined; this file consumes it (via `Accounting` → `Classify`) rather
than restating it. Only the `Total` corollary below, whose subject is this
file's own `Total`, stays here. -/

/-- The `Total` corollary: totality, once achieved, survives every further
    extension of the evidence snapshot. -/
theorem total_mono_evidence (wellFormed : Payload → Bool) (labelOf : Payload → Label)
    (closureOk : Payload → Bool) (P : Policy Signer) {σ σ' : EvidenceRecord Signer Label}
    (hext : EvidenceExt σ σ') (a : Node Payload) (hTotal : Total wellFormed labelOf closureOk P σ a) :
    Total wellFormed labelOf closureOk P σ' a := by
  rw [total_iff_every_nonseed_closed] at hTotal ⊢
  intro m hmem hnotseed
  exact classify_closed_mono_evidence wellFormed labelOf closureOk P hext m (hTotal m hmem hnotseed)

/-! **Growth alignment, cross-domain half — resolved by `RecordRealization`
above.** "Record extension `⊑`" is an order on `Factoring.Record`;
`EvidenceExt` above is an order on `Docimastic.EvidenceRecord Signer Label` — the two
stay genuinely disjoint (this section's `EvidenceExt` facts are unconditional
and never need a realization at all). `RecordRealization`'s own (R1) IS the
growth-alignment hypothesis, scoped to `a`'s closure — `ρ.faithful` is
literally "`depclosure`-membership within `a`'s own closure transports to
`⊑`." `growth_alignment` below is the `Monotone` consequence of R1, stated
directly in `depclosure`'s own vocabulary rather than a bare `⊑` hypothesis. -/

/-- **Growth alignment.** Given a realization `ρ` for `a` and `φ_bind`
    `Monotone`: `φ_bind` holding at `m`'s record transports to any `n` in
    `a`'s closure with `m` in its dependency closure — accounting-world
    growth (`depclosure` membership) forces scheme-world growth (`⊑`) via
    (R1), and `Monotone` does the rest. -/
theorem growth_alignment {Payload : Type} {a : Node Payload} (φ_bind : Claim Entry Context)
    (hmono : Factoring.Monotone (prefixGrowth Entry) φ_bind) (ρ : RecordRealization Payload Entry a)
    (n : Node Payload) (hn : n ∈ depclosure a) (m : Node Payload) (hmem : m ∈ depclosure n)
    (ξ : Context) (h : φ_bind (ρ.recordOf m) ξ) :
    φ_bind (ρ.recordOf n) ξ :=
  hmono (ρ.recordOf m) (ρ.recordOf n) ξ h (ρ.faithful n hn m hmem)

-- ===========================================================================
-- `ceiling`, restated — φ_bind and a genuinely linked
-- ===========================================================================

/-- **`ceiling`.** The companion display: the gate
    (`Factoring.determination_gate`); the quantified-over-schemes seed junction
    (`seeds_undischargeable_and_residual`); the ceiling's minimality
    equality (`ceiling_minimality`); and completeness
    (`total_carries_both_species` — per-member: each non-seed closure member
    is `derived`, and both counted items name that member's own `id`, the
    vouch its own `labelOf` payload besides). `ρ` is threaded through
    for `Discharges` to be well-typed — supplied by the caller (an instance)
    or, absent one, taken as an explicit hypothesis exactly like `hfiber`. -/
theorem ceiling {Comm : Type} (Γ : Factoring.Commitment (prefixGrowth Entry) Comm) (φ_bind : Claim Entry Context)
    (hfiber : ¬ Factoring.Determined φ_bind) (a : Node Payload) (ρ : RecordRealization Payload Entry a)
    (wellFormed : Payload → Bool) (labelOf : Payload → Label) (closureOk : Payload → Bool)
    (P : Policy Signer) (σ : EvidenceRecord Signer Label) :
    (¬ ∃ S : Scheme Γ φ_bind, SnapshotSound S) ∧
    (∀ S : Scheme Γ φ_bind, ∀ m ∈ depclosure a, m.seed? = true →
      ¬ Discharges Γ φ_bind ρ S m ∧ m ∈ openSurface wellFormed labelOf closureOk P σ a) ∧
    (Total wellFormed labelOf closureOk P σ a →
      openSurface wellFormed labelOf closureOk P σ a = (depclosure a).filter (fun m => m.seed?)) ∧
    (Total wellFormed labelOf closureOk P σ a →
      ∀ m ∈ depclosure a, m.seed? = false →
        ∃ i payload inputs, m = .derived i payload inputs ∧
          (∃ s, Evidence.corroboration (Label := Label) s i ∈ basis wellFormed labelOf closureOk P σ a) ∧
          (∃ s, Evidence.vouch s i (labelOf payload) ∈ basis wellFormed labelOf closureOk P σ a)) :=
  ⟨determination_gate hfiber,
   seeds_undischargeable_and_residual Γ φ_bind hfiber a ρ wellFormed labelOf closureOk P σ,
   fun hTotal => (ceiling_minimality wellFormed labelOf closureOk P σ a).mp hTotal,
   fun hTotal m hmem hnotSeed =>
     total_carries_both_species wellFormed labelOf closureOk P σ a hTotal m hmem hnotSeed⟩

-- ===========================================================================
-- Non-vacuity for the junction itself
-- ===========================================================================

section Nonvacuity

/-- The witness closure: a single derived node closing directly onto the
    genesis seed — the neutral core's own instance of the base-bounded
    `Total` shape `Instance.SuretyLite` also exhibits, reused here so the
    junction's own witnesses do not depend on that instance package. -/
def wNode : Node Unit := .derived 1 () [Node.ground 0 true]

def wPolicy : Policy Unit := ⟨fun _ => true, fun _ => true⟩
def wSnap : EvidenceRecord Unit Unit := [.vouch () 1 (), .corroboration () 1]
def wWellFormed : Unit → Bool := fun _ => true
def wTagOf : Unit → Unit := fun _ => ()
def wClosureOk : Unit → Bool := fun _ => true

theorem wNode_total : Total wWellFormed wTagOf wClosureOk wPolicy wSnap wNode := by
  apply (total_iff_every_nonseed_closed wWellFormed wTagOf wClosureOk wPolicy wSnap wNode).mpr
  intro m hmem hnotseed
  have hlist : depclosure wNode = [Node.derived 1 () [Node.ground 0 true], Node.ground 0 true] := by
    show depclosure (Node.derived 1 () [Node.ground 0 true]) = _
    rw [depclosure]; simp [depclosure]
  rw [hlist] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · simp [Docimastic.classify, established, corroborated, wWellFormed, wTagOf, wClosureOk,
      wPolicy, wSnap, Node.id, Node.seed?]
  · simp [Node.seed?] at hnotseed

/-- **Non-vacuity for `ceiling` itself**, in the development's own style
    (as `Effective.characterization_nonvacuous`): a genuinely undetermined
    `φ_bind` — `Factoring.exists_undetermined_claim`'s witness, reused
    rather than re-extracted: this theorem threads the separating-pair
    hypothesis `hnt` through to that call rather than destructuring it
    itself, so it adds no new destructuring site — over a genuine `Total`
    closure (`wNode_total`) and a genuine
    `RecordRealization` (`countRealization e`, parametric in one `Entry`),
    with the restated `ceiling`'s first three conjuncts firing on real data.
    The fourth (completeness) is witnessed separately, over this same
    closure, by `total_pins_to_its_member` below. -/
theorem ceiling_nonvacuous (hnt : ∃ ξ ξ' : Context, ξ ≠ ξ') (e : Entry) :
    ∃ (φ_bind : Claim Entry Context), ¬ Factoring.Determined φ_bind ∧
      (¬ ∃ S : Scheme idCommitment φ_bind, SnapshotSound S) ∧
      (∀ S : Scheme idCommitment φ_bind, ∀ m ∈ depclosure wNode, m.seed? = true →
        ¬ Discharges idCommitment φ_bind (countRealization e wNode) S m ∧
          m ∈ openSurface wWellFormed wTagOf wClosureOk wPolicy wSnap wNode) ∧
      openSurface wWellFormed wTagOf wClosureOk wPolicy wSnap wNode =
        (depclosure wNode).filter (fun m => m.seed?) := by
  obtain ⟨φ_bind, hnd⟩ := exists_undetermined_claim hnt
  exact ⟨φ_bind, hnd, determination_gate hnd,
    seeds_undischargeable_and_residual idCommitment φ_bind hnd wNode (countRealization e wNode)
      wWellFormed wTagOf wClosureOk wPolicy wSnap,
    (ceiling_minimality wWellFormed wTagOf wClosureOk wPolicy wSnap wNode).mp wNode_total⟩

end Nonvacuity

-- ===========================================================================
-- Strictness of the per-member accounting conclusions
-- ===========================================================================

/-! **A different question from the block above.** Non-vacuity asks whether a
statement's hypotheses are inhabited. **Strictness** asks whether its
CONCLUSION says more than the degenerate reading it replaced —
`Docimastic.Accounting`'s completeness theorems once concluded with an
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
    counted corroboration names `wNode`'s OWN id. This is also the `ceiling`
    completeness conjunct firing on a real instance — the one conjunct
    `ceiling_nonvacuous` does not reach. -/
theorem total_pins_to_its_member :
    ∃ s, Evidence.corroboration (Label := Unit) s wNode.id ∈
      basis wWellFormed wTagOf wClosureOk wPolicy wSnap wNode := by
  obtain ⟨i, _payload, _inputs, hm, hcorr, _⟩ :=
    total_carries_both_species wWellFormed wTagOf wClosureOk wPolicy wSnap wNode wNode_total
      wNode (self_mem_depclosure wNode) (by simp [wNode, Node.seed?])
  have hid : wNode.id = i := by rw [hm]; rfl
  rw [hid]
  exact hcorr

/-- `wNode` with an UNCOUNTED node above it: `wSnap` names id 1 only, so id 2
    carries no evidence of its own. -/
def wUncounted : Node Unit := .derived 2 () [wNode]

/-- **The anonymous conclusion is degenerate, and the pinned one is not.** At
    `wUncounted` — a genuine non-seed member of its own closure — the
    anonymous conclusion is satisfied outright by the items `wSnap` supplies
    for the DIFFERENT member below it, while the pinned conclusion is
    refuted. `Total` necessarily fails here (last conjunct): were it to hold,
    `total_carries_both_species` would supply the pin. That is the point —
    the two conclusions are compared at a fixed member, which is where the
    anonymous form's member-independence lived, and the theorem's own
    hypotheses are untouched. -/
theorem anonymous_basis_claim_is_degenerate :
    wUncounted ∈ depclosure wUncounted ∧ wUncounted.seed? = false ∧
      ((∃ e ∈ basis wWellFormed wTagOf wClosureOk wPolicy wSnap wUncounted,
          ∃ s t, e = Evidence.corroboration s t) ∧
        (∃ e ∈ basis wWellFormed wTagOf wClosureOk wPolicy wSnap wUncounted,
          ∃ s t label, e = Evidence.vouch s t label)) ∧
      ¬ (∃ s, Evidence.corroboration (Label := Unit) s wUncounted.id ∈
          basis wWellFormed wTagOf wClosureOk wPolicy wSnap wUncounted) ∧
      ¬ Total wWellFormed wTagOf wClosureOk wPolicy wSnap wUncounted := by
  refine ⟨self_mem_depclosure wUncounted, by simp [wUncounted, Node.seed?], ⟨?_, ?_⟩, ?_, ?_⟩
  · refine ⟨Evidence.corroboration () 1, ?_, (), 1, rfl⟩
    simp [basis, wUncounted, wNode, wSnap, wPolicy, wWellFormed, wTagOf, wClosureOk, depclosure,
      classify, established, corroborated, Node.id, Node.seed?]
  · refine ⟨Evidence.vouch () 1 (), ?_, (), 1, (), rfl⟩
    simp [basis, wUncounted, wNode, wSnap, wPolicy, wWellFormed, wTagOf, wClosureOk, depclosure,
      classify, established, corroborated, Node.id, Node.seed?]
  · rintro ⟨s, hs⟩
    simp [basis, wUncounted, wNode, wSnap, wPolicy, wWellFormed, wTagOf, wClosureOk, depclosure,
      classify, established, corroborated, Node.id, Node.seed?] at hs
  · refine unclosed_member_defeats_total wWellFormed wTagOf wClosureOk wPolicy wSnap wUncounted
      wUncounted (self_mem_depclosure wUncounted) (by simp [wUncounted, Node.seed?]) ?_
    simp [wUncounted, wNode, classify, established, wWellFormed, wTagOf, wPolicy, wSnap]

end Strictness

-- ===========================================================================
-- A vouch's warrant: Refutation over the evidence record
-- ===========================================================================

/-! **Why a vouch has authority.** A vouch and a binding claim answer
different questions. Binding asks whether a part's content matches its label,
and when the record carries the content that question is determined. A vouch
asserts something no record determines: that a responsible party stands
behind this part, in this artifact. What gives that assertion weight is not
that it is believed but that it is accountable. The evidence record grows by
inclusion and erases nothing, so Refutation holds over it exactly as over the
log (`Factoring.refuted_verifiable`, `Factoring.asOfAlong_verifiable`): a vouch,
once recorded, stays recorded; a refutation of it, once recorded, stays
recorded beside it; and every verdict read at an evidence record stays the
verdict as of that record. A false vouch is therefore on record as false for
good, against the signer who made it, and verifiably so. -/

section Warrant

variable {Signer Label : Type}

/-- The evidence record's growth is element inclusion. -/
theorem evidenceExt_iff_incl (σ σ' : EvidenceRecord Signer Label) :
    EvidenceExt σ σ' ↔ (inclGrowth (Evidence Signer Label)).grow σ σ' := Iff.rfl

/-- **A vouch and its refutation both endure.** Over any commitment to the
    evidence record's inclusion growth, at the oracle stratum: that the vouch
    `v` is recorded and some recorded entry refutes it has an enduring scheme,
    whatever the domain counts as refuting a vouch; and the verdict `b` that
    `classify` gives a part at an evidence record `σ_t`, read as of `σ_t`, has
    one too, however the part's current verdict moves as evidence grows. -/
theorem vouch_refutation_endures [DecidableEq Label] {Comm : Type}
    (Γ : Commitment (inclGrowth (Evidence Signer Label)) Comm)
    (wellFormed : Payload → Bool) (labelOf : Payload → Label) (closureOk : Payload → Bool)
    (P : Policy Signer) :
    (∀ (v : Evidence Signer Label) (refutes : Evidence Signer Label → Prop),
      Verifiable oracle () Γ.C EvidenceExt
        (fun σ (_ : Context) => v ∈ σ ∧ ∃ e ∈ σ, refutes e)) ∧
    (∀ (σ_t : EvidenceRecord Signer Label) (m : Node Payload) (b : Bucket),
      Verifiable oracle () Γ.C EvidenceExt
        (asOfAlong (inclGrowth (Evidence Signer Label)) σ_t
          (fun σ (_ : Context) => classify wellFormed labelOf closureOk P σ m = b))) :=
  ⟨fun v refutes => refuted_verifiable (fun _ _ h => h) Γ v refutes,
    fun σ_t _ _ => asOfAlong_verifiable (fun _ _ _ => incl_trans) Γ (fun _ _ _ => Iff.rfl) σ_t⟩

end Warrant

-- ===========================================================================
-- The trust surface is not a function of the record
-- ===========================================================================

/-! **A different question from both blocks above.** Non-vacuity asks whether
`ceiling`'s hypotheses are inhabited; strictness asks whether a conclusion is
degenerate. This section asks whether `openSurface` FACTORS through
`recordOf` at all — whether the accounting could, in principle, be recomputed
from the record alone rather than from `Node Payload` directly.

**The witness.** `wNode` (already used above) and `wUntargeted` below share
one shape: a single `.derived` node over one seed input, so `recCount` — and
hence `countRecordOf e`, for any fixed `e : Entry` — agrees on both, *as the
same function*, not merely as equal values (`countRealization`'s `recordOf`
field is `countRecordOf e`, which never consults its scoping argument `a` at
all). They differ only in `id`: `wNode` carries `1`, the id `wSnap`'s evidence
targets; `wUntargeted` carries `2`, which `wSnap` targets nothing. Under the
SAME `wWellFormed`/`wTagOf`/`wClosureOk`/`wPolicy`/`wSnap`, that one-field
difference is invisible to the record (`recCount` never reads `id`) but
decisive for `classify`: `wNode` closes (`wNode_total`'s computation) and so
is *absent* from its own trust surface, while `wUntargeted` fails
establishment outright (`established` tests for a vouch keyed to its OWN
`id`, and none exists) and so is *present* in its own trust surface — visible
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
- It does not touch anything `ceiling`, `no_seed_discharged`,
  `seeds_undischargeable_and_residual`, `ceiling_minimality`, or growth alignment already
  established; those all consume `RecordRealization` for `Discharges`
  (the scheme-world side), never as a purported *source* for
  `openSurface` (the accounting-world side). This section is the first
  place the two are compared directly. -/

section RecordDoesNotDetermineTrustSurface

/-- The second witness graph, sharing `wNode`'s shape (one `.derived` node over
    one seed input — so the same `recCount`, hence the same `countRecordOf e`
    value, for any `e`) but a different `id`: `2`, which `wSnap`'s evidence
    (keyed to `1`) does not target. -/
def wUntargeted : Node Unit := .derived 2 () [Node.ground 0 true]

/-- `wUntargeted` fails establishment outright: `wSnap`'s only vouch targets
    id `1`, not `wUntargeted.id = 2`, so `classify` cannot even reach the
    corroboration/closure conjuncts — the establishment clause fires first. -/
theorem wUntargeted_anonymous :
    classify wWellFormed wTagOf wClosureOk wPolicy wSnap wUntargeted = .anonymous := by
  have hChk : established wWellFormed wTagOf wPolicy wSnap 2 () = false := by
    simp [established, wWellFormed, wPolicy, wSnap]
  show classify wWellFormed wTagOf wClosureOk wPolicy wSnap (Node.derived 2 () [Node.ground 0 true]) = _
  simp [classify, hChk]

/-- `wUntargeted` sits in its own trust surface — the visible half of the
    difference: unlike `wNode` (`wNode_total`), it never closes. -/
theorem wUntargeted_mem_own_openSurface :
    wUntargeted ∈ openSurface wWellFormed wTagOf wClosureOk wPolicy wSnap wUntargeted := by
  simp only [openSurface, List.mem_filter]
  refine ⟨self_mem_depclosure wUntargeted, ?_⟩
  simp [wUntargeted_anonymous]

/-- **The record is the same VALUE, by the same function, at both roots.**
    `countRealization e a`'s `recordOf` field is `countRecordOf e`, which
    never consults `a` at all — and the two roots also happen to share the
    same `recCount` (both are one `.derived` node over one seed input), so
    the SAME function returns the SAME value at both. This is not "two
    records that happen to compute equal by coincidence of content," it is
    one function, applied to two different accounting-world arguments,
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

/-- **The trust surfaces genuinely differ**, `wWellFormed`/`wTagOf`/`wClosureOk`/
    `wPolicy`/`wSnap` held fixed throughout (vacuity guard 2): `wUntargeted`
    belongs to its own surface, but `wNode`'s surface is confined to `wNode`'s
    own two-element closure (`{wNode, Node.ground 0 true}`, computed exactly
    as `wNode_total` computes it) and `wUntargeted` (id `2`) is neither — so
    equal surfaces would place `wUntargeted` inside a closure it structurally
    cannot belong to. -/
theorem wNode_wUntargeted_openSurface_ne :
    openSurface wWellFormed wTagOf wClosureOk wPolicy wSnap wNode ≠
      openSurface wWellFormed wTagOf wClosureOk wPolicy wSnap wUntargeted := by
  intro heq
  have hmem : wUntargeted ∈ openSurface wWellFormed wTagOf wClosureOk wPolicy wSnap wNode := by
    rw [heq]; exact wUntargeted_mem_own_openSurface
  have hdep : wUntargeted ∈ depclosure wNode := (List.mem_filter.mp hmem).1
  have hlist : depclosure wNode = [Node.derived 1 () [Node.ground 0 true], Node.ground 0 true] := by
    show depclosure (Node.derived 1 () [Node.ground 0 true]) = _
    rw [depclosure]; simp [depclosure]
  rw [hlist] at hdep
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hdep
  rcases hdep with h | h <;> simp [wUntargeted] at h

/-- **The trust surface is not a function of the record.** No `F : Record →
    List (Node Unit)` recovers `openSurface a` from `ρ.recordOf a` alone,
    uniformly over every `a` and every `ρ : RecordRealization Unit a` —
    `wNode` and `wUntargeted`, both genuinely realized by
    `countRealization e` (its `faithful` and `seedBoundary` fields
    discharged by `countRecordOf_faithful`/`countRecordOf_seedBoundary`,
    never postulated), have the IDENTICAL record
    value at their own roots (`wNode_wUntargeted_recordOf_eq`) but DIFFERENT
    trust surfaces (`wNode_wUntargeted_openSurface_ne`), `wWellFormed`/`wTagOf`/
    `wClosureOk`/`wPolicy`/`wSnap` fixed throughout: `F` would have to equal
    both. A record need not determine the accounting; one that records the
    parts does (`openSurface_of_linRecord`) — see the section docstring above
    for what this claim does and does not cover. -/
theorem openSurface_not_function_of_record (e : Entry) :
    ¬ ∃ F : Record Entry → List (Node Unit),
        ∀ (a : Node Unit) (ρ : RecordRealization Unit Entry a),
          openSurface wWellFormed wTagOf wClosureOk wPolicy wSnap a = F (ρ.recordOf a) := by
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

end Docimastic
