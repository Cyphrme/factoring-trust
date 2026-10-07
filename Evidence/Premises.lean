import Evidence.Grounding
import Evidence.Partition

/-!
# Evidence — Premises: the step's mode, the two classes, strikes and the seal

`parts as` is the spine: every admissibility condition below is a ∀-test
over it, and every fault is an ∃-test over it, with the failing part itself
as witness (`SomePart`, `AllParts`). The two closure quantifiers are the
only shape either kind of condition takes.

**The step's mode.** A domain admits a `derived` step one of two ways:
offered as entailed, or admitted as a presumption, kept on record only
while nothing refutes it (`defeasibleStep`). The class a part falls into
reads that admission mode, never the payload's content: `Bounded` is every
part a declared seed or a step offered as entailed, `Defeasible` is some
part admitted as a presumption, and the two are exclusive
(`not_bounded_and_defeasible`). The binary mode is justified by the two
repairs of determination in `Core.Owed.Cures` (cited, not imported): a
claim that fails determination is repaired by fixing the context, which a
declared given or an entailed step does, or by changing the claim into a
class decided independently of it, which a presumption does, kept only
until refuted. Past the provenance threshold every part is classified one
way or the other (`bounded_or_defeasible_of_provenanceThreshold`); short of
it, a concealed undeclared leaf can be neither (`neither_iff`).

**Strikes and contradictions.** An admitted refutation of a part's label
indicts that part by transposition when the part is a presumption
(`Struck`), and reads as a contradiction — the record cannot choose
between the refuter and the given — when the part is bounded
(`Contradicted`). Past the provenance threshold, no admitted refutation
vanishes: it strikes or it contradicts (`strikes_or_contradicts`).
`Contradicted` is identified here, by the same sorting theorem, but it is
not counted among the five faults below: contradiction is nrd's separate
ruin, not a defect this vocabulary charges to the record.

**The seal.** A presumption whose label nothing refutes is sealed
(`Sealed`); nothing ever strikes it (`sealedPart_never_refuted`), and past
the provenance threshold a sealed part cannot be made strikeable by any
further evidence (`strikeable_iff_of_provenanceThreshold`).

A part cannot contain itself — acyclicity is `Node`'s own shape
(`Evidence.Node`) — so "rests on itself" can only mean sharing a *name*
with a different part of the closure; that collision is identified in
`Evidence.Faults`, not here. Every part carries exactly one derivation: a
`Node` value fixes its own build record, if it has one. "Premise" names
leaves only — a declared seed or an undeclared leaf, never a derived step.
-/

namespace Evidence

open Factoring (Incl)

variable {Payload Label Signer : Type}

/-! ## Two closure quantifiers -/

/-- The closure's ∃-test: some part the roots stand on, read from `[m]`,
    satisfies `p`. Every fault below is one of these, with the failing
    part as its own witness. -/
def SomePart (p : Node Payload → Prop) (as : List (Node Payload)) : Prop := ∃ m ∈ parts as, p m

/-- The closure's ∀-test: every part the roots stand on, read from `[m]`,
    satisfies `p`. Every admissibility condition below is one of these. -/
def AllParts (p : Node Payload → Prop) (as : List (Node Payload)) : Prop := ∀ m ∈ parts as, p m

/-- **An ∃ travels up**: witnessed in one member's own closure, it is
    witnessed in any closure standing on that member — heredity for
    faults. -/
theorem SomePart.of_mem {p : Node Payload → Prop} {as : List (Node Payload)} {m : Node Payload}
    (hm : m ∈ parts as) (h : SomePart p [m]) : SomePart p as := sorry

/-- **A ∀ travels down**: holding over a closure, it holds restricted to
    any member's own closure — heredity for admissibility conditions. -/
theorem AllParts.of_mem {p : Node Payload → Prop} {as : List (Node Payload)} {m : Node Payload}
    (h : AllParts p as) (hm : m ∈ parts as) : AllParts p [m] := sorry

/-- A Boolean per-part test holds somewhere in the closure exactly when a
    scan finds it: decided from the record, with the part as witness. -/
theorem somePart_iff_any (f : Node Payload → Bool) (as : List (Node Payload)) :
    SomePart (fun m => f m = true) as ↔ (parts as).any f = true := sorry

instance (f : Node Payload → Bool) (as : List (Node Payload)) :
    Decidable (SomePart (fun m => f m = true) as) :=
  decidable_of_iff _ (somePart_iff_any f as).symm

/-! ## The step's mode and the classes -/

/-- The step is admitted as a presumption, kept while unrefuted. With no
    inputs it is an ordinary premise. The mode is how the step was
    admitted, not what its content is about. -/
def defeasiblePart (defeasibleStep : Payload → Bool) : Node Payload → Bool
  | .ground .. => false
  | .derived _ p _ => defeasibleStep p

/-- A declared seed or a step offered as entailed: the admission mode the
    class `Bounded` reads at a single part. -/
def boundedPart (defeasibleStep : Payload → Bool) : Node Payload → Bool
  | .ground _ s => s
  | .derived _ p _ => !defeasibleStep p

/-- **Bounded**, relative to the declared givens: every part is a declared
    seed or a step offered as entailed. -/
def Bounded (defeasibleStep : Payload → Bool) (as : List (Node Payload)) : Prop :=
  AllParts (fun m => boundedPart defeasibleStep m = true) as

/-- **Defeasible**: some part is admitted as a presumption. -/
def Defeasible (defeasibleStep : Payload → Bool) (as : List (Node Payload)) : Prop :=
  SomePart (fun m => defeasiblePart defeasibleStep m = true) as

variable (defeasibleStep : Payload → Bool)

/-- **Exclusive**: no closure is both bounded and defeasible — a part
    cannot be both a declared-or-entailed step and a kept presumption. -/
theorem not_bounded_and_defeasible (as : List (Node Payload)) :
    ¬ (Bounded defeasibleStep as ∧ Defeasible defeasibleStep as) := sorry

/-- **The concealed leaf**: short of being bounded or defeasible, the
    closure holds an undeclared leaf — no payload to admit any mode at all
    — and no presumption. -/
theorem neither_iff (as : List (Node Payload)) :
    (¬ Bounded defeasibleStep as ∧ ¬ Defeasible defeasibleStep as) ↔
      (∃ m ∈ parts as, ∃ i, m = Node.ground i false) ∧ ¬ Defeasible defeasibleStep as := sorry

/-- **Back to the givens**: past the provenance threshold, every leaf the
    closure stands on is a declared seed. -/
theorem leaves_are_givens [DecidableEq Label] (wellFormed : Payload → Bool)
    (labelOf : Payload → Label) (P : Policy Signer) (σ : EvidenceRecord Signer Label)
    {as : List (Node Payload)} (hp : ProvenanceThreshold wellFormed labelOf P σ as) :
    ∀ m ∈ parts as, ∀ i s, m = Node.ground i s → s = true := sorry

/-- **The gate restricts**: the provenance threshold on a closure gives the
    threshold on every one of its parts' own closures. -/
theorem provenanceThreshold_of_mem [DecidableEq Label] (wellFormed : Payload → Bool)
    (labelOf : Payload → Label) (P : Policy Signer) (σ : EvidenceRecord Signer Label)
    {as : List (Node Payload)} (hp : ProvenanceThreshold wellFormed labelOf P σ as)
    {m : Node Payload} (hm : m ∈ parts as) : ProvenanceThreshold wellFormed labelOf P σ [m] := sorry

/-- **Past the gate, classified**: meeting the provenance threshold, every
    closure is bounded or defeasible — the concealed leaf `neither_iff`
    names is itself ruled out, since every leaf is a declared seed
    (`leaves_are_givens`). -/
theorem bounded_or_defeasible_of_provenanceThreshold [DecidableEq Label]
    (wellFormed : Payload → Bool) (labelOf : Payload → Label) (P : Policy Signer)
    (σ : EvidenceRecord Signer Label) {as : List (Node Payload)}
    (hp : ProvenanceThreshold wellFormed labelOf P σ as) :
    Bounded defeasibleStep as ∨ Defeasible defeasibleStep as := sorry

/-! ## Strikes and contradictions -/

variable (labelOf : Payload → Label) (P : Policy Signer) (refutes : Label → Label → Bool)

/-- An admitted refutation of `m`'s own id at `m`'s own label is on
    record. A `ground` part has no label, so nothing ever refutes it. -/
def refuted (σ : EvidenceRecord Signer Label) : Node Payload → Bool
  | .ground .. => false
  | .derived i p _ => σ.any fun e => match e with
      | .vouch s t l => P.admittedVoucher s && t == i && refutes l (labelOf p)
      | .corroboration .. => false

/-- **Refutation endures**: an admitted refutation on record stays on
    record as the evidence record grows. -/
theorem refuted_mono {σ σ' : EvidenceRecord Signer Label} (hg : Incl σ σ') {m : Node Payload}
    (h : refuted labelOf P refutes σ m = true) : refuted labelOf P refutes σ' m = true := sorry

/-- **Struck**: an admitted refutation of a part whose closure is
    defeasible. A refutation of an entailed step indicts the presumptions
    beneath it (transposition). A strike is a refutation on record, an
    attack, not that anything is false. -/
def Struck (σ : EvidenceRecord Signer Label) (as : List (Node Payload)) : Prop :=
  SomePart (fun m => refuted labelOf P refutes σ m = true ∧ Defeasible defeasibleStep [m]) as

/-- **Contradicted**: the bounded twin — an admitted refutation of a part
    whose closure is bounded: some given, some step's declared mode, or the
    refuter is wrong, and the record cannot choose which. The art's alarm,
    not a diagnosis. -/
def Contradicted (σ : EvidenceRecord Signer Label) (as : List (Node Payload)) : Prop :=
  SomePart (fun m => refuted labelOf P refutes σ m = true ∧ Bounded defeasibleStep [m]) as

/-- **Struck endures**: a strike on record stays on record as the evidence
    record grows. -/
theorem struck_mono {σ σ' : EvidenceRecord Signer Label} (hg : Incl σ σ')
    {as : List (Node Payload)} (h : Struck defeasibleStep labelOf P refutes σ as) :
    Struck defeasibleStep labelOf P refutes σ' as := sorry

/-- **Contradiction endures**: a contradiction on record stays on record as
    the evidence record grows. -/
theorem contradicted_mono {σ σ' : EvidenceRecord Signer Label} (hg : Incl σ σ')
    {as : List (Node Payload)} (h : Contradicted defeasibleStep labelOf P refutes σ as) :
    Contradicted defeasibleStep labelOf P refutes σ' as := sorry

/-- **Nothing outside undoes a bounded part**: a bounded closure is never
    struck — `not_bounded_and_defeasible` forbids both at once. -/
theorem bounded_never_struck {as : List (Node Payload)} (hb : Bounded defeasibleStep as)
    (σ : EvidenceRecord Signer Label) : ¬ Struck defeasibleStep labelOf P refutes σ as := sorry

/-- **No refutation vanishes past the gate**: past the provenance
    threshold, an admitted refutation of any part of a closure strikes it
    or contradicts it. -/
theorem strikes_or_contradicts [DecidableEq Label] (wellFormed : Payload → Bool)
    {σ₀ : EvidenceRecord Signer Label} {as : List (Node Payload)}
    (hp : ProvenanceThreshold wellFormed labelOf P σ₀ as)
    (σ : EvidenceRecord Signer Label) {m : Node Payload} (hm : m ∈ parts as)
    (hr : refuted labelOf P refutes σ m = true) :
    Struck defeasibleStep labelOf P refutes σ as ∨ Contradicted defeasibleStep labelOf P refutes σ as := sorry

/-! ## The seal -/

/-- **The lock**: a presumption whose label nothing refutes. -/
def sealedPart : Node Payload → Prop
  | .ground .. => False
  | .derived _ p _ => defeasibleStep p = true ∧ ∀ l, refutes l (labelOf p) = false

/-- **Sealed**: some part of the closure is locked. -/
def Sealed (as : List (Node Payload)) : Prop := SomePart (sealedPart defeasibleStep labelOf refutes) as

/-- A sealed part is never refuted, at any evidence record. -/
theorem sealedPart_never_refuted {m : Node Payload}
    (hs : sealedPart defeasibleStep labelOf refutes m) (σ : EvidenceRecord Signer Label) :
    refuted labelOf P refutes σ m = false := sorry

/-- **The policy cannot seal**: past the provenance threshold, a part is
    strikeable by some larger evidence record exactly when some label
    refutes it — no admission policy can seal a part the channel leaves
    open. -/
theorem strikeable_iff_of_provenanceThreshold [DecidableEq Label] (wellFormed : Payload → Bool)
    {σ : EvidenceRecord Signer Label} {as : List (Node Payload)}
    (hp : ProvenanceThreshold wellFormed labelOf P σ as)
    {i : Nat} {p : Payload} {xs : List (Node Payload)} (hm : Node.derived i p xs ∈ parts as) :
    (∃ σ', Incl σ σ' ∧ refuted labelOf P refutes σ' (Node.derived i p xs) = true) ↔
      ∃ l, refutes l (labelOf p) = true := sorry

end Evidence

/-! ## Examples: the worked closure

A spine of four parts the figure reads throughout: a declared seed
(`axiom0`); `proof`, a presumption built over it; `obs`, an undeclared leaf
admitted as a presumption with no inputs; and `concl`, a presumption over
both. Four evidence records, `σ₀` through `σ₃`, grow it from below the gate
to struck. -/

namespace Evidence.Spine

open Evidence

def axiom0 : Node Bool := .ground 0 true
def proof : Node Bool := .derived 2 false [axiom0]
def obs : Node Bool := .derived 1 true []
def concl : Node Bool := .derived 3 false [proof, obs]
def P : Policy Unit := ⟨fun _ => true, fun _ => true⟩
def wf : Bool → Bool := fun _ => true
def ok : Bool → Bool := fun _ => true
def differs : Bool → Bool → Bool := fun l l' => l != l'

def σ₀ : EvidenceRecord Unit Bool := [.vouch () 1 true, .vouch () 3 false]
def σ₁ : EvidenceRecord Unit Bool := σ₀ ++ [.vouch () 2 false]
def σ₂ : EvidenceRecord Unit Bool :=
  σ₁ ++ [.corroboration () 1, .corroboration () 2, .corroboration () 3]
def σ₃ : EvidenceRecord Unit Bool := σ₂ ++ [.vouch () 1 false]

theorem classes_of_examples :
    Bounded id [proof] ∧ Defeasible id [obs] ∧ Defeasible id [concl] := sorry

/-- Below the gate: `concl` is still anonymous at `σ₀`, `proof` unvouched. -/
theorem strip_σ₀ : ¬ ProvenanceThreshold wf id P σ₀ [concl] := sorry

/-- At the gate: `σ₁` meets the provenance threshold but does not yet stand
    on its seeds. -/
theorem strip_σ₁ : ProvenanceThreshold wf id P σ₁ [concl] ∧ ¬ StandsOnSeeds wf id ok P σ₁ [concl] := sorry

/-- Standing, not struck: `σ₂` closes the whole closure and refutes
    nothing. -/
theorem strip_σ₂ : StandsOnSeeds wf id ok P σ₂ [concl] ∧ ¬ Struck id id P differs σ₂ [concl] := sorry

/-- Standing and struck: `σ₃` adds a refutation of `obs`, a presumption. -/
theorem strip_σ₃ : StandsOnSeeds wf id ok P σ₃ [concl] ∧ Struck id id P differs σ₃ [concl] := sorry

theorem strip_grows : Factoring.Incl σ₀ σ₁ ∧ Factoring.Incl σ₁ σ₂ ∧ Factoring.Incl σ₂ σ₃ := sorry

/-- A refutation of the entailed `concl` strikes, by transposition. -/
theorem transposed_strike : Struck id id P differs [.vouch () 3 true] [concl] ∧
    defeasiblePart id concl = false := sorry

/-- A refutation of the bounded `proof` contradicts, and does not strike. -/
theorem contradiction : Contradicted id id P differs [.vouch () 2 true] [concl] ∧
    ¬ Struck id id P differs [.vouch () 2 true] [proof] := sorry

/-- The mode is not the content: a conjecture on a formal given, admitted
    as a presumption, is defeasible. -/
def conj : Node Bool := .derived 5 true [axiom0]
theorem conjecture_defeasible : Defeasible id [conj] ∧ ¬ Bounded id [conj] := sorry

/-- The grades do not split by admission mode: a presumption and an
    entailed step can classify identically. -/
theorem defeasible_not_graded :
    classify (fun _ : Bool => true) (fun _ : Bool => ()) (fun _ : Bool => true)
        (⟨fun _ => true, fun _ => true⟩ : Policy Unit)
        [Item.vouch () 1 (), Item.corroboration () 1] (Node.derived 1 true []) =
      classify (fun _ : Bool => true) (fun _ : Bool => ()) (fun _ : Bool => true)
        (⟨fun _ => true, fun _ => true⟩ : Policy Unit)
        [Item.vouch () 1 (), Item.corroboration () 1] (Node.derived 1 false []) ∧
    defeasiblePart id (Node.derived 1 true [] : Node Bool) = true ∧
    defeasiblePart id (Node.derived 1 false [] : Node Bool) = false := sorry

end Evidence.Spine
