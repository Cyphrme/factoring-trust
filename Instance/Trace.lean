import Ceiling

/-!
# Instance.Trace — a concrete closure, traced admission by admission

The paper's interval figure (the open surface partitioned between the
provenance floor and the total ceiling) is not drawn by hand: it is the
trace this module computes, over one concrete closure and one fixed
sequence of admissions, with `Ceiling`'s own definitions — `depclosure`,
`classify`, `trustSurface`, `surfaceSeeds`/`surfaceVouched`/
`surfaceAnonymous`, `distance` — evaluated at every prefix of that
sequence. To change the figure, change the instance here; the drawing
tool (`docs/paper/tools/make_fig_interval.py`) reads the JSON `main`
prints and lays the cells out.

    lake env lean --run Instance/Trace.lean

## The instance

Eight members, payload `Unit`, one admitted signer, every gate passing:

| id | shape                | inputs |
|----|----------------------|--------|
| 1  | ground, seed         | —      |
| 2  | ground, seed         | —      |
| 3  | ground, seed         | —      |
| 4  | derived              | 1      |
| 5  | derived              | 2, 3   |
| 6  | derived              | —      |
| 7  | derived              | 4, 5   |
| 8  | derived (the root)   | 7, 6   |

Ten admissions, `v` a vouch for the id and `c` a corroboration of it:
`v4 c4 v5 v7 c5 c6 v6 v8 c7 c8`. Snapshot `σ k` is the first `k` of them.

Chosen so the trace exhibits every fact the figure's caption names, and
two the caption does not: the vouched part rises only when a vouch takes a
member out of the anonymous part (`k = 1, 3, 4, 7, 8`); the provenance
floor is reached by a vouch (`k = 8`), so the surface is flat there and
the distance equals the whole non-seed surface; after the floor the
distance only falls; the total ceiling is reached when only the three
seeds remain (`k = 10`). At `k = 6` a corroboration of the still-anonymous
member 6 moves nothing — the column is empty because closure needs both
evidence species (`Ceiling.declaration_alone_never_closes`), so no member
ever closes by corroboration alone; at `k = 7` the vouch for 6 then closes
it straight out of the anonymous part, without ever counting toward the
distance.

## What is evaluated, and what is proved

`classify` and `depclosure` are structurally recursive (well-founded on
`sizeOf`), so every list above is computable and `#eval`-able. `Total` and
`ProvenanceFloor` are `Prop`s; the trace reports them through `floorB` and
`ceilingB`, whose agreement with the definitions is not assumed but
proved for every snapshot (`floorB_iff`, `ceilingB_iff`) from
`Ceiling.provenance_floor_iff_no_anonymous` and
`Ceiling.total_iff_no_vouched_no_anonymous`. The instance facts below are
kernel-checked by `decide +kernel` — the elaborator's `decide` cannot
unfold the well-founded recursion, the kernel can — and `#print axioms`
shows only Lean's standard three (`propext`, `Classical.choice`,
`Quot.sound`): no `native_decide`, nothing left unproved.
-/

namespace Instance.Trace

open Ceiling

/-- One admitted signer, admitted for both species. -/
def P : Policy Unit := ⟨fun _ => true, fun _ => true⟩

def gate : Unit → Bool := fun _ => true
def tagOf : Unit → Unit := fun _ => ()
def closureOk : Unit → Bool := fun _ => true

def s1 : Node Unit := .ground 1 true
def s2 : Node Unit := .ground 2 true
def s3 : Node Unit := .ground 3 true
def d4 : Node Unit := .derived 4 () [s1]
def d5 : Node Unit := .derived 5 () [s2, s3]
def d6 : Node Unit := .derived 6 () []
def d7 : Node Unit := .derived 7 () [d4, d5]

/-- The root: its dependency closure is the whole eight-member instance,
    and it is a tree, so `depclosure` lists each member exactly once. -/
def root : Node Unit := .derived 8 () [d7, d6]

/-- The admissions, in order. -/
def admissions : List (Evidence Unit Unit) :=
  [ .vouch () 4 (), .corroboration () 4, .vouch () 5 (), .vouch () 7 (),
    .corroboration () 5, .corroboration () 6, .vouch () 6 (), .vouch () 8 (),
    .corroboration () 7, .corroboration () 8 ]

/-- Snapshot `k`: the first `k` admissions. Consecutive snapshots are
    prefixes, so `SnapshotExt (σ k) (σ (k+1))` holds and every growth
    theorem of `Ceiling.Accounting` applies between adjacent columns. -/
def σ (k : Nat) : Snapshot Unit Unit := admissions.take k

/-- The number of snapshots: the empty one plus one per admission. -/
def snapshots : Nat := admissions.length + 1

/-! ## The two marks, made executable -/

/-- `ProvenanceFloor` at `σ`, as a `Bool`: the anonymous part is empty. -/
def floorB (σ : Snapshot Unit Unit) : Bool :=
  (surfaceAnonymous gate tagOf closureOk P σ root).isEmpty

/-- `Total` at `σ`, as a `Bool`: the vouched and anonymous parts are both
    empty. -/
def ceilingB (σ : Snapshot Unit Unit) : Bool :=
  (surfaceVouched gate tagOf closureOk P σ root).isEmpty &&
    (surfaceAnonymous gate tagOf closureOk P σ root).isEmpty

theorem floorB_iff (σ : Snapshot Unit Unit) :
    floorB σ = true ↔ ProvenanceFloor gate tagOf P σ root := by
  rw [provenance_floor_iff_no_anonymous gate tagOf closureOk P σ root]
  simp [floorB, List.isEmpty_iff]

theorem ceilingB_iff (σ : Snapshot Unit Unit) :
    ceilingB σ = true ↔ Total gate tagOf closureOk P σ root := by
  rw [total_iff_no_vouched_no_anonymous]
  simp [ceilingB, List.isEmpty_iff]

/-! ## The trace -/

def ids (l : List (Node Unit)) : List Nat := l.map Node.id

/-- The members `classify` puts in `.closed` at `σ` — the complement of the
    surface within the closure. -/
def closedPart (σ : Snapshot Unit Unit) : List (Node Unit) :=
  (depclosure root).filter fun m => decide (classify gate tagOf closureOk P σ m = .closed)

/-- One column of the figure: the snapshot index, the admission that
    produced it (`""` for the empty snapshot), and the four parts by id. -/
structure Row where
  k : Nat
  kind : String
  target : Nat
  closed : List Nat
  seeds : List Nat
  vouched : List Nat
  anonymous : List Nat
  surface : Nat
  distance : Nat
  floor : Bool
  ceiling : Bool

def admissionKind : Evidence Unit Unit → String × Nat
  | .corroboration _ t => ("c", t)
  | .vouch _ t _ => ("v", t)

def row (k : Nat) : Row :=
  let (kind, target) :=
    if k = 0 then ("", 0) else
      match admissions[k - 1]? with
      | some e => admissionKind e
      | none => ("", 0)
  { k := k
    kind := kind
    target := target
    closed := ids (closedPart (σ k))
    seeds := ids (surfaceSeeds gate tagOf closureOk P (σ k) root)
    vouched := ids (surfaceVouched gate tagOf closureOk P (σ k) root)
    anonymous := ids (surfaceAnonymous gate tagOf closureOk P (σ k) root)
    surface := card (trustSurface gate tagOf closureOk P (σ k) root)
    distance := distance gate tagOf closureOk P (σ k) root
    floor := floorB (σ k)
    ceiling := ceilingB (σ k) }

def trace : List Row := (List.range snapshots).map row

/-- The per-column counts the figure draws. -/
structure Counts where
  closed : Nat
  anonymous : Nat
  vouched : Nat
  seeds : Nat
  surface : Nat
  distance : Nat
  floor : Bool
  ceiling : Bool
  deriving DecidableEq, Repr

def counts (r : Row) : Counts :=
  { closed := card r.closed, anonymous := card r.anonymous,
    vouched := card r.vouched, seeds := card r.seeds,
    surface := r.surface, distance := r.distance,
    floor := r.floor, ceiling := r.ceiling }

def table : List Counts := trace.map counts

/-! ## Instance theorems, kernel-checked -/

/-- The provenance floor holds at snapshot 8 … -/
theorem floor_at_eight : ProvenanceFloor gate tagOf P (σ 8) root :=
  (floorB_iff _).mp (by decide +kernel)

/-- … and at no earlier snapshot. -/
theorem no_floor_before_eight (k : Nat) (hk : k < 8) :
    ¬ ProvenanceFloor gate tagOf P (σ k) root := fun h => by
  have h1 := (floorB_iff _).mpr h
  have h2 : ∀ k < 8, floorB (σ k) = false := by decide +kernel
  rw [h2 k hk] at h1
  exact Bool.false_ne_true h1

/-- The total ceiling holds at snapshot 10 … -/
theorem ceiling_at_ten : Total gate tagOf closureOk P (σ 10) root :=
  (ceilingB_iff _).mp (by decide +kernel)

/-- … and at no earlier snapshot. -/
theorem no_ceiling_before_ten (k : Nat) (hk : k < 10) :
    ¬ Total gate tagOf closureOk P (σ k) root := fun h => by
  have h1 := (ceilingB_iff _).mpr h
  have h2 : ∀ k < 10, ceilingB (σ k) = false := by decide +kernel
  rw [h2 k hk] at h1
  exact Bool.false_ne_true h1

/-- The floor is reached by a vouch, and the surface is flat across that
    step: nothing closes at `k = 8`, a member only moves from the
    anonymous part to the vouched part. -/
theorem floor_step_is_flat :
    admissions[7]? = some (.vouch () 8 ()) ∧
      (trustSurface gate tagOf closureOk P (σ 8) root).length =
        (trustSurface gate tagOf closureOk P (σ 7) root).length := by
  decide +kernel

/-- The corroboration at `k = 6` targets a still-anonymous member and moves
    nothing: every part is the same list at `σ 6` as at `σ 5`. -/
theorem corroboration_alone_moves_nothing :
    admissions[5]? = some (.corroboration () 6) ∧
      ids (trustSurface gate tagOf closureOk P (σ 6) root) =
        ids (trustSurface gate tagOf closureOk P (σ 5) root) ∧
      ids (surfaceVouched gate tagOf closureOk P (σ 6) root) =
        ids (surfaceVouched gate tagOf closureOk P (σ 5) root) := by
  decide +kernel

/-- Member 6 closes straight out of the anonymous part at `k = 7` and is
    never in the vouched part at any snapshot. -/
theorem six_closes_direct :
    6 ∈ ids (surfaceAnonymous gate tagOf closureOk P (σ 6) root) ∧
      6 ∈ ids (closedPart (σ 7)) ∧
      ∀ k < snapshots, 6 ∉ ids (surfaceVouched gate tagOf closureOk P (σ k) root) := by
  decide +kernel

/-- The table the figure draws, pinned: one row per snapshot, with the
    distinct counts of closed, anonymous, vouched, and seed members, the
    surface's distinct-part count, the distance, and the two marks. -/
theorem table_eq :
    table =
      [ ⟨0, 5, 0, 3, 8, 0, false, false⟩,
        ⟨0, 4, 1, 3, 8, 1, false, false⟩,
        ⟨1, 4, 0, 3, 7, 0, false, false⟩,
        ⟨1, 3, 1, 3, 7, 1, false, false⟩,
        ⟨1, 2, 2, 3, 7, 2, false, false⟩,
        ⟨2, 2, 1, 3, 6, 1, false, false⟩,
        ⟨2, 2, 1, 3, 6, 1, false, false⟩,
        ⟨3, 1, 1, 3, 5, 1, false, false⟩,
        ⟨3, 0, 2, 3, 5, 2, true, false⟩,
        ⟨4, 0, 1, 3, 4, 1, true, false⟩,
        ⟨5, 0, 0, 3, 3, 0, true, true⟩ ] := by
  decide +kernel

/-! ## JSON -/

def natList (l : List Nat) : String :=
  "[" ++ ", ".intercalate (l.map toString) ++ "]"

def quoted (s : String) : String := "\"" ++ s ++ "\""

def boolStr (b : Bool) : String := if b then "true" else "false"

def memberJson (m : Node Unit) : String :=
  match m with
  | .ground i s =>
      "{\"id\": " ++ toString i ++ ", \"seed\": " ++ boolStr s ++ ", \"inputs\": []}"
  | .derived i _ inputs =>
      "{\"id\": " ++ toString i ++ ", \"seed\": false, \"inputs\": " ++
        natList (ids inputs) ++ "}"

def rowJson (r : Row) : String :=
  "{\"k\": " ++ toString r.k ++
    ", \"kind\": " ++ quoted r.kind ++
    ", \"target\": " ++ toString r.target ++
    ", \"closed\": " ++ natList r.closed ++
    ", \"seeds\": " ++ natList r.seeds ++
    ", \"vouched\": " ++ natList r.vouched ++
    ", \"anonymous\": " ++ natList r.anonymous ++
    ", \"surface\": " ++ toString r.surface ++
    ", \"distance\": " ++ toString r.distance ++
    ", \"floor\": " ++ boolStr r.floor ++
    ", \"ceiling\": " ++ boolStr r.ceiling ++ "}"

def traceJson : String :=
  "{\"root\": " ++ toString root.id ++
    ",\n \"members\": [" ++ ", ".intercalate ((depclosure root).map memberJson) ++ "],\n" ++
    " \"snapshots\": [\n  " ++ ",\n  ".intercalate (trace.map rowJson) ++ "\n ]}"

end Instance.Trace

def main : IO Unit := IO.println Instance.Trace.traceJson
