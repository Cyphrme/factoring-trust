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
  declared seed, an anonymous one an undeclared leaf, and a vouched or
  reasoned claim a derived node with no inputs whose payload is its
  obligation id. A mechanized claim is a sentence part over one input, its
  declaration part, numbered `n + i` among `n` claims so that it is distinct
  from every claim. The label a vouch names is that obligation id, so a vouch
  stands behind one claim.
* **The well-formedness and closure tests** are the generator's own checks,
  which pass for every claim it emits: it refuses to write any output while
  a marker is malformed or a closed or vouched claim names no backing it can
  resolve. Here both are therefore constant `true`.
* **The evidence** (`Grade.evidence`): the authors' marker on a claim is their
  vouch that the sentence says what its backing shows; a cited source vouches
  for what it is cited for; a reasoned claim's corroboration is the argument
  in the text, run by the reader. A mechanized claim has two parts: the build
  that elaborates `Checks.lean` corroborates its declaration part, which
  checks that the declaration exists and elaborates, and the reader's re-run
  of the statement match corroborates the sentence, since the build does not
  check that the sentence says what the declaration states.
* **The policies** admit the authors and cited sources as vouchers. The
  machine-only policy (`machineOnly`) admits the build alone as corroborator;
  the reader-admitting policy (`readerAdmitting`) admits the reader's own
  re-run as well.

Under both policies a given claim is given, an anonymous one
is not established, and a vouched one is established and not
corroborated. A reasoned claim and a mechanized one are vouched under the
machine-only policy and closed under the reader-admitting one
(`Grade.bucket`): what closes them is the reader's admission of their own
re-run, a relativity the classifier itself never resolves. Nothing that
checks less than the sentence corroborates it, so the build alone closes only
a mechanized claim's declaration part, never the sentence.

`verdicts` classifies the claims, and `tally` counts them by bucket. The
generated `Evidence.SelfInstance.verdict` states the paper's tallies under
both policies, whether its claims meet the provenance threshold, and whether
they stand on their seeds; the generator writes each number and each negation
from the grades, and the kernel checks them, so a wrong one fails the build.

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

/-- The node claim `i` of `n` with this grade is: a given claim a declared
    seed, an anonymous one an undeclared leaf, a vouched or reasoned one a
    derived node with no inputs whose payload is its obligation id. A
    mechanized claim is a sentence part over one input, its declaration part,
    numbered `n + i`. -/
def Grade.node (n i : Nat) (obl : String) : Grade → Node String
  | .given => .ground i true
  | .anonymous => .ground i false
  | .vouched | .reasoned => .derived i obl []
  | .mechanized => .derived i obl [.derived (n + i) (obl ++ "#decl") []]

/-- The evidence claim `i` of `n` with this grade carries: the authors' vouch
    on every derived claim, with a cited source's vouch or the reader's re-run
    as corroboration, by grade. A mechanized claim: the authors vouch for the
    sentence and for its declaration, the build corroborates the declaration,
    and the reader's re-run of the statement match corroborates the
    sentence. -/
def Grade.evidence (n i : Nat) (obl : String) : Grade → EvidenceRecord Signer String
  | .given | .anonymous => []
  | .vouched => [.vouch .authors i obl, .vouch .source i obl]
  | .reasoned => [.vouch .authors i obl, .corroboration .reader i]
  | .mechanized =>
      [.vouch .authors i obl, .corroboration .reader i,
       .vouch .authors (n + i) (obl ++ "#decl"), .corroboration .build (n + i)]

/-- The verdict a grade names, with or without the reader's re-run admitted:
    given is given, anonymous unestablished, vouched is vouched and not
    corroborated, and mechanized and reasoned closed exactly when the reader
    is admitted. -/
def Grade.bucket (readerAdmitted : Bool) : Grade → Bucket
  | .given => .given
  | .anonymous => .anonymous
  | .vouched => .vouched
  | .mechanized | .reasoned => if readerAdmitted then .closed else .vouched

/-- The machine-only policy: the authors and cited sources vouch, only the
    build corroborates. -/
def machineOnly : Policy Signer :=
  ⟨fun s => s == .build, fun s => s == .authors || s == .source⟩

/-- The reader-admitting policy: as `machineOnly`, and the reader's own re-run
    of an argument corroborates too. -/
def readerAdmitting : Policy Signer :=
  ⟨fun s => s == .build || s == .reader, fun s => s == .authors || s == .source⟩

/-- The paper's claim nodes, from its claims' obligation ids and grades in
    document order, numbered from `1`; the roots of its closure. -/
def claimNodes (claims : List (String × Grade)) : List (Node String) :=
  claims.zipIdx.map fun ((obl, g), i) => g.node claims.length (i + 1) obl

/-- The paper: one derived node, numbered `0`, whose inputs are its claims. -/
def paper (claims : List (String × Grade)) : Node String :=
  .derived 0 "paper" (claimNodes claims)

/-- All the evidence the paper's claims carry. -/
def evidence (claims : List (String × Grade)) : EvidenceRecord Signer String :=
  claims.zipIdx.flatMap fun ((obl, g), i) => g.evidence claims.length (i + 1) obl

/-- `classify`'s verdict under the policy `P` on each of the paper's claims,
    against all the evidence the paper carries, with the generator's
    well-formedness and closure tests. The declaration parts are inputs, not
    claims. -/
def verdicts (P : Policy Signer) (claims : List (String × Grade)) : List Bucket :=
  (claimNodes claims).map (classify (fun _ => true) id (fun _ => true) P (evidence claims))

/-- Claims counted by bucket: given, anonymous, vouched, closed. -/
def tally (bs : List Bucket) : Nat × Nat × Nat × Nat :=
  (bs.count .given, bs.count .anonymous, bs.count .vouched, bs.count .closed)

end Evidence.Grades

/-! ## The vouched branch -/

/-- A vouched claim is vouched and not closed under either policy: its
    source's vouch establishes it, and nothing corroborates it. -/
example : Evidence.Grades.verdicts Evidence.Grades.machineOnly [("c", .vouched)] = [.vouched] ∧
    Evidence.Grades.verdicts Evidence.Grades.readerAdmitting [("c", .vouched)] = [.vouched] := by
  decide +kernel
