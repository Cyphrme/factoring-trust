/-!
# Evidence — Node: the neutral closure-member shape

A closure member is either `ground` (no domain payload — a raw admitted
input, a genesis seed when `isSeed = true`, or any other build-recordless
member) or `derived` (a domain payload plus a list of build inputs). Any
domain-specific fields (class, mode, gates, …) are collapsed into one
abstract `Payload` — the domain supplies its own predicates over `Payload`
in `Evidence.Classify`, rather than this file baking in any particular
domain's field list.

Acyclicity is by construction, not by axiom: `inputs : List (Node Payload)`
inside `.derived` makes every build input a strictly smaller subterm, so no
node can (transitively) name itself as its own input. This file therefore
cannot express — let alone need to exclude — a circular-justification fixed
point; that is a stronger property than a bounded model-checked absence, but
a different claim, not a re-derivation of one.

A seed is a leaf by type: only `ground`, which has no inputs, carries the
seed flag (`Node.seed?`), so a derived part is never a seed and nothing
stands beneath a seed.
-/

namespace Evidence

variable (Payload : Type)

/-- A closure member: `ground` (no build record — carries only its identity
    tag and whether it is a genesis seed) or `derived` (a domain payload over
    a list of build inputs). -/
inductive Node where
  | ground (id : Nat) (isSeed : Bool)
  | derived (id : Nat) (payload : Payload) (inputs : List Node)

variable {Payload}

/-- The bare identity tag every `Node` carries — `Evidence` targets an `id`,
    not a full `Node` value, mirroring the reference's identity-not-structure
    comparison. An `id` names one part of an artifact exactly when the
    artifact is `Identified`. -/
def Node.id : Node Payload → Nat
  | .ground i _ => i
  | .derived i _ _ => i

/-- A genesis seed is a `ground` node flagged as such; every `derived` node is
    never a seed. -/
def Node.seed? : Node Payload → Bool
  | .ground _ s => s
  | .derived .. => false

/-! ## Node identity

Two closure members are the same part exactly when they are the same `Node`
value: same tag, same payload, same inputs. That is the key the distinct
counts in `Evidence.Accounting` and `Evidence.Partition` deduplicate by — not
`Node.id`, which in general two different parts can share; the closures where
they cannot are `Identified` (below). `deriving
DecidableEq` does not apply to this nested inductive, so the decision
procedure is written out: a mutual structural recursion over a node and its
input list. -/

mutual
/-- Decidable equality of nodes, by structure. -/
def Node.decEq [DecidableEq Payload] : (m n : Node Payload) → Decidable (m = n)
  | .ground i s, .ground j t =>
      if h : i = j ∧ s = t then isTrue (by obtain ⟨rfl, rfl⟩ := h; rfl)
      else isFalse (by intro e; cases e; exact h ⟨rfl, rfl⟩)
  | .ground .., .derived .. => isFalse (by intro e; cases e)
  | .derived .., .ground .. => isFalse (by intro e; cases e)
  | .derived i p xs, .derived j q ys =>
      if h : i = j ∧ p = q then
        match Node.decEqList xs ys with
        | isTrue hl => isTrue (by obtain ⟨rfl, rfl⟩ := h; rw [hl])
        | isFalse hl => isFalse (by intro e; cases e; exact hl rfl)
      else isFalse (by intro e; cases e; exact h ⟨rfl, rfl⟩)
/-- Decidable equality of input lists, by structure. -/
def Node.decEqList [DecidableEq Payload] : (xs ys : List (Node Payload)) → Decidable (xs = ys)
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse (by intro e; cases e)
  | _ :: _, [] => isFalse (by intro e; cases e)
  | x :: xs, y :: ys =>
      match Node.decEq x y with
      | isTrue hx =>
          match Node.decEqList xs ys with
          | isTrue hl => isTrue (by rw [hx, hl])
          | isFalse hl => isFalse (by intro e; cases e; exact hl rfl)
      | isFalse hx => isFalse (by intro e; cases e; exact hx rfl)
end

instance [DecidableEq Payload] : DecidableEq (Node Payload) := Node.decEq

/-- The dependency closure of `m`: reflexive — `m` is always its own head —
    and the transitive image of `.derived`'s `inputs`. It is the tree
    unfolding, not a set: an input reached along two build paths is listed
    once per path, so its length counts paths. Every count of parts is taken
    over its distinct members instead (`Evidence.card`). Well-founded by
    construction: each `p` drawn from `inputs.attach` is a strictly smaller
    subterm of `m`, discharged by `List.sizeOf_lt_of_mem`. No fuel, no axiom. -/
def depclosure : Node Payload → List (Node Payload)
  | .ground i s => [.ground i s]
  | .derived i p inputs =>
      .derived i p inputs :: inputs.attach.flatMap (fun q => depclosure q.1)
termination_by m => sizeOf m
decreasing_by
  all_goals
    simp_wf
    have := List.sizeOf_lt_of_mem q.2
    omega

theorem self_mem_depclosure (m : Node Payload) : m ∈ depclosure m := by
  cases m <;> simp [depclosure]

/-! ## Evidence names a part when ids are unique

A part is a `Node` value, and evidence names an `id`. The two identities agree
on an artifact exactly when no two distinct parts of its closure share an `id`
(`Identified`); then each evidence item names at most one part, and an id-keyed
account of the artifact is a part-wise one: at the ceiling, the corroboration
and the vouch the basis holds for a member's id
(`Evidence.total_carries_both_species`) are that member's own. The invariant is per closure: an
evidence record serving several artifacts needs it of a closure holding them
all. A domain that derives each `derived` part's `id` as a collision-resistant
digest of its payload and its inputs' ids (content addressing) meets it for
every closure, up to a collision; one that numbers parts positionally, as
`Evidence.Grades` does, meets it by construction. -/

/-- **`Identified a`**: within `a`'s closure, an `id` names one part — two
    parts sharing an `id` are the same part. -/
def Identified (a : Node Payload) : Prop :=
  ∀ m ∈ depclosure a, ∀ n ∈ depclosure a, m.id = n.id → m = n

instance [DecidableEq Payload] (a : Node Payload) : Decidable (Identified a) :=
  inferInstanceAs (Decidable (∀ m ∈ depclosure a, ∀ n ∈ depclosure a, m.id = n.id → m = n))

end Evidence

/-! ## `Identified` is a genuine restriction -/

/-- A closure with two members sharing `id = 1` is not identified. -/
example : ¬ Evidence.Identified
    (Evidence.Node.derived (Payload := Bool) 2 true
      [Evidence.Node.derived 1 true [], Evidence.Node.derived 1 false []]) := by decide +kernel
