import Evidence.Partition

/-!
# Evidence.Trace — a concrete closure, traced admission by admission

**Rank: structures (3), the evidence record; a realization.** It reads the
landmarks and the partition of the open surface (`Evidence.Accounting`,
`Evidence.Partition`) and exhibits them on one concrete closure: the
provenance threshold is reached by a vouch, the distance rises and then
falls, and the root stands on its seeds at the last admission. Its
pinned results (`parts_eq`, `closeStep_eq`) are tables of that one instance,
not general theorems.

The paper's closure figure is a tree of eight parts over three seeds, each
part labelled by the step of its attestation and the step of its
corroboration and drawn at the height of the step at which it closed. It is
not drawn by hand: the heights are read off the trace this module computes,
over one concrete closure and one fixed sequence of admissions, with
`Evidence`'s own definitions — `depclosure`, `classify`, `openSurface`,
`surfaceSeeds`/`surfaceVouched`/`surfaceAnonymous`, `distance` — evaluated
at every prefix of that sequence. To change the figure, change the instance
here; `main` prints the trace as JSON.

    lake env lean --run Evidence/Trace.lean

## The instance

Eight members, payload `Unit`, one admitted signer, every wellFormed passing:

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
`v4 c4 v5 v7 c5 c6 v6 v8 c7 c8`. EvidenceRecord `σ k` is the first `k` of them.

Chosen so the trace exhibits the following: the vouched part rises only when
a vouch takes a member out of the anonymous part (`k = 1, 3, 4, 7, 8`); the
provenance
threshold is reached by a vouch (`k = 8`), so the surface is flat there and
the distance equals the whole non-seed surface; after the threshold the
distance only falls; the root stands on its seeds when only the three
seeds remain (`k = 10`). At `k = 6` a corroboration of the still-anonymous
member 6 moves nothing — the column is empty because closure needs both
evidence species (`Evidence.declaration_alone_never_closes`), so no member
ever closes by corroboration alone; at `k = 7` the vouch for 6 then closes
it straight out of the anonymous part, without ever counting toward the
distance.

## What is evaluated, and what is proved

`classify` and `depclosure` are structurally recursive (well-founded on
`sizeOf`), so every list above is computable and `#eval`-able. `StandsOnSeeds` and
`ProvenanceThreshold` are `Prop`s; the trace reports them through `thresholdB` and
`standsOnSeedsB`, whose agreement with the definitions is not assumed but
proved for every snapshot (`thresholdB_iff`, `standsOnSeedsB_iff`) from
`Evidence.provenanceThreshold_iff_no_anonymous` and
`Evidence.standsOnSeeds_iff_no_vouched_no_anonymous`; so the trace's two
mark columns (`threshold` and `ceiling`, its label for
`StandsOnSeeds`), which `table_eq` decides over `Bool`, are the proved
marks.
The instance facts below are kernel-checked by `decide +kernel` (the
elaborator's `decide` cannot unfold the well-founded recursion, the kernel
can), with no `native_decide`.
-/

namespace Evidence.Trace

open Evidence

/-- One admitted signer, admitted for both species. -/
def P : Policy Unit := ⟨fun _ => true, fun _ => true⟩

def wellFormed : Unit → Bool := fun _ => true
def labelOf : Unit → Unit := fun _ => ()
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
def admissions : List (Item Unit Unit) :=
  [ .vouch () 4 (), .corroboration () 4, .vouch () 5 (), .vouch () 7 (),
    .corroboration () 5, .corroboration () 6, .vouch () 6 (), .vouch () 8 (),
    .corroboration () 7, .corroboration () 8 ]

/-- Evidence record `k`: the first `k` admissions. Consecutive records are
    prefixes, so `Factoring.Incl (σ k) (σ (k+1))` holds and every growth
    theorem of `Evidence.Accounting` applies between adjacent columns. -/
def σ (k : Nat) : EvidenceRecord Unit Unit := admissions.take k

/-- The number of snapshots: the empty one plus one per admission. -/
def snapshots : Nat := admissions.length + 1

/-! ## The two marks, made executable -/

/-- `ProvenanceThreshold` at `σ`, as a `Bool`: the anonymous part is empty. -/
def thresholdB (σ : EvidenceRecord Unit Unit) : Bool :=
  (surfaceAnonymous wellFormed labelOf closureOk P σ [root]).isEmpty

/-- `StandsOnSeeds` at `σ`, as a `Bool`: the vouched and anonymous parts are both
    empty. -/
def standsOnSeedsB (σ : EvidenceRecord Unit Unit) : Bool :=
  (surfaceVouched wellFormed labelOf closureOk P σ [root]).isEmpty &&
    (surfaceAnonymous wellFormed labelOf closureOk P σ [root]).isEmpty

theorem thresholdB_iff (σ : EvidenceRecord Unit Unit) :
    thresholdB σ = true ↔ ProvenanceThreshold wellFormed labelOf P σ [root] := by
  rw [provenanceThreshold_iff_no_anonymous wellFormed labelOf closureOk P σ [root]]
  simp [thresholdB, List.isEmpty_iff]

theorem standsOnSeedsB_iff (σ : EvidenceRecord Unit Unit) :
    standsOnSeedsB σ = true ↔ StandsOnSeeds wellFormed labelOf closureOk P σ [root] := by
  rw [standsOnSeeds_iff_no_vouched_no_anonymous]
  simp [standsOnSeedsB, List.isEmpty_iff]

/-! ## The trace -/

def ids (l : List (Node Unit)) : List Nat := l.map Node.id

/-- The members `classify` puts in `.closed` at `σ` — the complement of the
    surface within the closure. -/
def closedPart (σ : EvidenceRecord Unit Unit) : List (Node Unit) :=
  (depclosure root).filter fun m => decide (classify wellFormed labelOf closureOk P σ m = .closed)

/-- One column of the trace: the snapshot index, the admission that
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
  threshold : Bool
  ceiling : Bool

def admissionKind : Item Unit Unit → String × Nat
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
    seeds := ids (surfaceSeeds wellFormed labelOf closureOk P (σ k) [root])
    vouched := ids (surfaceVouched wellFormed labelOf closureOk P (σ k) [root])
    anonymous := ids (surfaceAnonymous wellFormed labelOf closureOk P (σ k) [root])
    surface := card (openSurface wellFormed labelOf closureOk P (σ k) [root])
    distance := distance wellFormed labelOf closureOk P (σ k) [root]
    threshold := thresholdB (σ k)
    ceiling := standsOnSeedsB (σ k) }

def trace : List Row := (List.range snapshots).map row

/-- The per-column counts of the trace. -/
structure Counts where
  closed : Nat
  anonymous : Nat
  vouched : Nat
  seeds : Nat
  surface : Nat
  distance : Nat
  threshold : Bool
  ceiling : Bool
  deriving DecidableEq, Repr

def counts (r : Row) : Counts :=
  { closed := card r.closed, anonymous := card r.anonymous,
    vouched := card r.vouched, seeds := card r.seeds,
    surface := r.surface, distance := r.distance,
    threshold := r.threshold, ceiling := r.ceiling }

def table : List Counts := trace.map counts

/-! ## Instance theorems, kernel-checked -/

/-- The table of the trace, pinned: one row per snapshot, with the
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

/-- The per-part table behind the figure: at every snapshot `k`, the ids of
    the closure's closed parts, its seeds, its vouched parts and its anonymous
    parts, each list in the order `depclosure` visits the members. Every
    member is in exactly one list (`classify_exhaustive`). The snapshots
    read: at `k = 0` the five derived members are anonymous; at
    `k = 4` (after `v4 c4 v5 v7`) member 4 is closed, 5 and 7 vouched, 6 and
    8 anonymous; at `k = 8` nothing is anonymous, which is the provenance
    threshold, with 4, 5 and 6 closed and 7 and 8 vouched; at `k = 10` all five
    derived members are closed and only the seeds `1, 2, 3` remain open, which
    is standing on the seeds. The counts of `table_eq` are the lengths of these
    lists. -/
theorem parts_eq :
    trace.map (fun r => (r.k, r.closed, r.seeds, r.vouched, r.anonymous)) =
      [ (0, [], [1, 2, 3], [], [8, 7, 4, 5, 6]),
        (1, [], [1, 2, 3], [4], [8, 7, 5, 6]),
        (2, [4], [1, 2, 3], [], [8, 7, 5, 6]),
        (3, [4], [1, 2, 3], [5], [8, 7, 6]),
        (4, [4], [1, 2, 3], [7, 5], [8, 6]),
        (5, [4, 5], [1, 2, 3], [7], [8, 6]),
        (6, [4, 5], [1, 2, 3], [7], [8, 6]),
        (7, [4, 5, 6], [1, 2, 3], [7], [8]),
        (8, [4, 5, 6], [1, 2, 3], [8, 7], []),
        (9, [7, 4, 5, 6], [1, 2, 3], [8], []),
        (10, [8, 7, 4, 5, 6], [1, 2, 3], [], []) ] := by
  decide +kernel

/-- The first snapshot at which member `m` is closed, read off the per-part
    table, `none` if it never is. -/
def closeStep (m : Nat) : Option Nat :=
  (trace.find? fun r => m ∈ r.closed).map Row.k

/-- **When each part closes.** The three seeds never close (they are
    given, so `classify` never places them in `closed`); the derived
    members 4, 5, 6, 7 and 8 first close at steps 2, 5, 7, 9 and 10, each at
    the admission that completes its vouch and corroboration (`c4`, `c5`,
    `v6`, `c7`, `c8`), and the root closes last, at the final step. Read off
    the same trace. -/
theorem closeStep_eq :
    (List.range 8).map (fun i => closeStep (i + 1)) =
      [none, none, none, some 2, some 5, some 7, some 9, some 10] := by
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
    ", \"threshold\": " ++ boolStr r.threshold ++
    ", \"ceiling\": " ++ boolStr r.ceiling ++ "}"

def traceJson : String :=
  "{\"root\": " ++ toString root.id ++
    ",\n \"members\": [" ++ ", ".intercalate ((depclosure root).map memberJson) ++ "],\n" ++
    " \"snapshots\": [\n  " ++ ",\n  ".intercalate (trace.map rowJson) ++ "\n ]}"

end Evidence.Trace

def main : IO Unit := IO.println Evidence.Trace.traceJson
