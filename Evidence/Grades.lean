import Evidence.Partition

/-!
# Evidence.Grades — the paper's grades as the artifact instance's verdicts

**Rank: structures (3), the evidence record; a domain reading.** It reads
the grades of `Evidence.Classify` (`vouched` is the paper's *attested*), and
contributes no result about trust owed: it instantiates the evidence record
at the paper itself, so that the guide's grades are `classify`'s verdicts.

The reviewer's guide grades every claim of the paper: given, anonymous,
vouched, closed by a machine-checked proof, or closed by reasoning the text
carries. This module reads those grades as the artifact instance
(`Evidence`) judging the paper, and `Evidence.SelfInstance`, generated from the
paper's own claim markers, proves by kernel evaluation that each claim's grade
is `classify`'s verdict on it.

## The instantiation

* **The paper** is one derived node whose inputs are its claims (`paper`), one
  node per claim marker, numbered in document order from `1`.
* **A claim's node** follows its grade (`Grade.node`): a given claim is a
  declared seed, an anonymous one an undeclared leaf, and every other claim a
  derived node with no inputs whose payload is its obligation id. The label a
  vouch names is that obligation id, so a vouch stands behind one claim.
* **The well-formedness and closure tests** are the generator's own checks,
  which pass for every claim it emits: it refuses to write any output while
  a marker is malformed or a closed or vouched claim names no backing it can
  resolve. Here both are therefore constant `true`.
* **The evidence** (`Grade.evidence`): the authors' marker on a claim is their
  vouch that the sentence says what its backing shows; a cited source vouches
  for what it is cited for; the build that elaborates `Checks.lean`
  corroborates a mechanized claim; a reasoned claim's corroboration is the
  argument in the text, run by the reader.
* **The policies** admit the authors and cited sources as vouchers. The
  machine-only policy (`machineOnly`) admits the build alone as corroborator;
  the reader-admitting policy (`readerAdmitting`) admits the reader's own
  re-run as well.

Under both policies a given claim is given, an anonymous one
is not established, a vouched one is established and not
corroborated, and a mechanized one is closed. A reasoned claim is
vouched under the machine-only policy and closed under the reader-admitting
one (`Grade.bucket`): what closes it is the reader's admission of their own
re-run, a relativity the classifier itself never resolves.

## What the self-instance shows

It shows that the guide's grades are the classifier's verdicts under this
instantiation: the grading is consistent with the model. It does not show
that any claim of the paper is true. The evidence it classifies is the
authors' markers and the citations, taken as given; a wrong marker is
graded as faithfully as a right one.
-/

namespace Evidence.Grades

open Evidence

/-- The guide's grades, with closure split by what corroborates it. -/
inductive Grade where
  | given | anonymous | vouched | mechanized | reasoned
  deriving DecidableEq, Repr

/-- Who signs evidence about the paper: its authors, a cited source, the build
    of the mechanization, and the reader. -/
inductive Signer where
  | authors | source | build | reader
  deriving DecidableEq, Repr

/-- The node a claim with this grade is: a given claim a declared seed, an
    anonymous one an undeclared leaf, any other a derived node with no inputs
    whose payload is its obligation id. -/
def Grade.node (i : Nat) (obl : String) : Grade → Node String
  | .given => .ground i true
  | .anonymous => .ground i false
  | .vouched | .mechanized | .reasoned => .derived i obl []

/-- The evidence a claim with this grade carries: the authors' vouch on every
    derived claim, with a cited source's vouch, the build's corroboration, or
    the reader's re-run as corroboration, by grade. -/
def Grade.evidence (i : Nat) (obl : String) : Grade → EvidenceRecord Signer String
  | .given | .anonymous => []
  | .vouched => [.vouch .authors i obl, .vouch .source i obl]
  | .mechanized => [.vouch .authors i obl, .corroboration .build i]
  | .reasoned => [.vouch .authors i obl, .corroboration .reader i]

/-- The verdict a grade names, with or without the reader's re-run admitted:
    given is given, anonymous unestablished, vouched is vouched and not
    corroborated, mechanized closed, and reasoned closed exactly when the
    reader is admitted. -/
def Grade.bucket (readerAdmitted : Bool) : Grade → Bucket
  | .given => .given
  | .anonymous => .anonymous
  | .vouched => .vouched
  | .mechanized => .closed
  | .reasoned => if readerAdmitted then .closed else .vouched

/-- The machine-only policy: the authors and cited sources vouch, only the
    build corroborates. -/
def machineOnly : Policy Signer :=
  ⟨fun s => s == .build, fun s => s == .authors || s == .source⟩

/-- The reader-admitting policy: as `machineOnly`, and the reader's own re-run
    of an argument corroborates too. -/
def readerAdmitting : Policy Signer :=
  ⟨fun s => s == .build || s == .reader, fun s => s == .authors || s == .source⟩

/-- The paper's claim nodes, from its claims' obligation ids and grades in
    document order, numbered from `1`. -/
def claimNodes (claims : List (String × Grade)) : List (Node String) :=
  claims.zipIdx.map fun ((obl, g), i) => g.node (i + 1) obl

/-- The paper: one derived node, numbered `0`, whose inputs are its claims. -/
def paper (claims : List (String × Grade)) : Node String :=
  .derived 0 "paper" (claimNodes claims)

/-- All the evidence the paper's claims carry. -/
def evidence (claims : List (String × Grade)) : EvidenceRecord Signer String :=
  claims.zipIdx.flatMap fun ((obl, g), i) => g.evidence (i + 1) obl

/-- `classify`'s verdict under the policy `P` on each member of the paper's
    closure beneath the paper itself, which are its claims, against all the
    evidence the paper carries, with the generator's well-formedness and
    closure tests. -/
def verdicts (P : Policy Signer) (claims : List (String × Grade)) : List Bucket :=
  ((depclosure (paper claims)).drop 1).map
    (classify (fun _ => true) id (fun _ => true) P (evidence claims))

end Evidence.Grades

/-! ## The vouched branch -/

/-- A vouched claim is vouched and not closed under either policy: its
    source's vouch establishes it, and nothing corroborates it. -/
example : Evidence.Grades.verdicts Evidence.Grades.machineOnly [("c", .vouched)] = [.vouched] ∧
    Evidence.Grades.verdicts Evidence.Grades.readerAdmitting [("c", .vouched)] = [.vouched] := by
  decide +kernel
