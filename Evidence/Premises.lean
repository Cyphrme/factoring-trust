import Evidence.Grounding
import Evidence.Partition

/-!
# Evidence — Premises: the step's mode, the two classes, strikes and the seal

**Rank: structures (3), the evidence record.** Admission is Write-once read
at the evidence record. This module reads Write-once from the foundation
(`Factoring.kept_iff`), the best repairs of determination from the maps
(`Factoring.det_below`, `Factoring.det_above`) and the provenance threshold
of `Evidence.Accounting`, and contributes two kinds of result: corollaries
of Write-once, an admission kept exactly when no extension strikes it
(`admission_kept`, `bounded_admission_kept`), and the classification of
closures by how each step was admitted, with the sorting of refutations,
which mentions neither verification nor growth and is the structure's own
content.

`parts as` is the spine: every condition a whole closure must meet below
is a ∀-test over it (`AllParts`), and every fault is an ∃-test over it,
with the failing part itself as witness (`SomePart`). The two closure
quantifiers are the only shape either kind of condition takes.

**The step's kind.** A `derived` step is one of two kinds: a deduction,
admitted as entailed, which the domain's step check audits (the unentailed
fault, `Evidence.Faults`); or an observation or hypothesis, admitted as
presumed, kept on record only while nothing refutes it (`defeasibleStep`).
The class a part falls into reads the step's kind, never the payload's
content: `Bounded` is every part a declared seed or a deduction,
`Defeasible` is some step presumed, and the two are exclusive
(`not_bounded_and_defeasible`). The two kinds are the pair of best
repairs of determination (`Factoring.det_below`, `Factoring.det_above` in
`Core.Maps.Exits`): from below, what the record entails, which a declared
seed or a deduction provides; from above, what the record has not
refuted, which a presumption is, kept only until refuted. Past the
provenance threshold every list of roots is bounded or defeasible
(`bounded_or_defeasible_of_provenanceThreshold`); short of it, a closure
holding an undeclared leaf and no presumption is neither (`neither_iff`).

**Strikes and contradictions.** An admitted refutation of a part's label
indicts that part by transposition when the part's closure holds a
presumption (`Struck`), and reads as a contradiction — the record cannot
choose between the refuter and the given — when the part is bounded
(`Contradicted`). Past the provenance threshold, no admitted refutation
vanishes: it strikes or it contradicts (`strikes_or_contradicts`).
`Contradicted` is identified here, by the same sorting theorem, but it is
not among the faults of `Evidence.Faults`: a contradiction says that some
given, some step's kind or the refuter is wrong without saying
which, so it charges no defect to the presentation.

**The seal.** A presumption whose label nothing refutes is sealed
(`Sealed`); it is never refuted, at any record, and so cannot be made
strikeable by any further evidence (`sealedPart_never_refuted`). Past
the provenance threshold, a part is strikeable by some larger record
exactly when some label refutes it: the policy cannot seal
(`strikeable_iff_of_provenanceThreshold`).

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

/-- The closure's ∃-test: some part the roots stand on satisfies `p`.
    Every fault below is one of these, with the failing part as its own
    witness. -/
def SomePart (p : Node Payload → Prop) (as : List (Node Payload)) : Prop := ∃ m ∈ parts as, p m

/-- The closure's ∀-test: every part the roots stand on satisfies `p`.
    Every condition a whole closure must meet is one of these. -/
def AllParts (p : Node Payload → Prop) (as : List (Node Payload)) : Prop := ∀ m ∈ parts as, p m

/-- **An ∃ travels up**: witnessed in one member's own closure, it is
    witnessed in any closure standing on that member — heredity for
    faults. -/
theorem SomePart.of_mem {p : Node Payload → Prop} {as : List (Node Payload)} {m : Node Payload}
    (hm : m ∈ parts as) (h : SomePart p [m]) : SomePart p as := by
  obtain ⟨n, hn, hp⟩ := h
  rw [parts_singleton] at hn
  exact ⟨n, depclosure_subset_parts hm hn, hp⟩

/-- **A ∀ travels down**: holding over a closure, it holds restricted to
    any member's own closure — heredity for conditions on a whole
    closure. -/
theorem AllParts.of_mem {p : Node Payload → Prop} {as : List (Node Payload)} {m : Node Payload}
    (h : AllParts p as) (hm : m ∈ parts as) : AllParts p [m] := by
  intro n hn
  rw [parts_singleton] at hn
  exact h n (depclosure_subset_parts hm hn)

/-- A Boolean per-part test holds somewhere in the closure exactly when a
    scan finds it: decided from the record, with the part as witness. -/
theorem somePart_iff_any (f : Node Payload → Bool) (as : List (Node Payload)) :
    SomePart (fun m => f m = true) as ↔ (parts as).any f = true := by
  simp [SomePart, List.any_eq_true]

instance (f : Node Payload → Bool) (as : List (Node Payload)) :
    Decidable (SomePart (fun m => f m = true) as) :=
  decidable_of_iff _ (somePart_iff_any f as).symm

/-! ## The step's mode and the classes -/

/-- **Admitted as a presumption**: a derived step the domain marks so
    (`defeasibleStep`), kept while unrefuted. A ground part is never one.
    The mode is how the step was admitted, not what its content is
    about. -/
def defeasiblePart (defeasibleStep : Payload → Bool) : Node Payload → Bool
  | .ground .. => false
  | .derived _ p _ => defeasibleStep p

/-- A declared seed or a deduction: the step kind the class `Bounded`
    reads at a single part. -/
def boundedPart (defeasibleStep : Payload → Bool) : Node Payload → Bool
  | .ground _ s => s
  | .derived _ p _ => !defeasibleStep p

/-- **Bounded**: every part is a declared seed or a deduction, admitted as
    entailed; no step is presumed. -/
def Bounded (defeasibleStep : Payload → Bool) (as : List (Node Payload)) : Prop :=
  AllParts (fun m => boundedPart defeasibleStep m = true) as

/-- **Defeasible**: some step is an observation or hypothesis, admitted
    as presumed. -/
def Defeasible (defeasibleStep : Payload → Bool) (as : List (Node Payload)) : Prop :=
  SomePart (fun m => defeasiblePart defeasibleStep m = true) as

variable (defeasibleStep : Payload → Bool)

/-- **Exclusive**: no closure is both bounded and defeasible — a part
    cannot be both a seed or deduction and a kept presumption. -/
theorem not_bounded_and_defeasible (as : List (Node Payload)) :
    ¬ (Bounded defeasibleStep as ∧ Defeasible defeasibleStep as) := by
  rintro ⟨hb, m, hm, hp⟩
  have hb' := hb m hm
  cases m with
  | ground => simp [defeasiblePart] at hp
  | derived i p xs => simp [defeasiblePart] at hp; simp [boundedPart, hp] at hb'

/-- **The concealed leaf**: short of being bounded or defeasible, the
    closure holds an undeclared leaf — no payload to admit any mode at all
    — and no presumption. -/
theorem neither_iff (as : List (Node Payload)) :
    (¬ Bounded defeasibleStep as ∧ ¬ Defeasible defeasibleStep as) ↔
      (∃ m ∈ parts as, ∃ i, m = Node.ground i false) ∧ ¬ Defeasible defeasibleStep as := by
  constructor
  · rintro ⟨hnb, hnd⟩
    refine ⟨Classical.byContradiction fun hno => hnb fun m hm => ?_, hnd⟩
    cases m with
    | ground i s =>
        cases s
        · exact absurd ⟨_, hm, i, rfl⟩ hno
        · rfl
    | derived i p xs =>
        cases h : defeasibleStep p
        · simp [boundedPart, h]
        · exact absurd ⟨_, hm, by simp [defeasiblePart, h]⟩ hnd
  · rintro ⟨⟨m, hm, i, rfl⟩, hnd⟩
    exact ⟨fun hb => by have := hb _ hm; simp [boundedPart] at this, hnd⟩

/-- **Back to the givens**: past the provenance threshold, every leaf the
    closure stands on is a declared seed. -/
theorem leaves_are_givens [DecidableEq Label] (wellFormed : Payload → Bool)
    (labelOf : Payload → Label) (P : Policy Signer) (σ : EvidenceRecord Signer Label)
    {as : List (Node Payload)} (hp : ProvenanceThreshold wellFormed labelOf P σ as) :
    ∀ m ∈ parts as, ∀ i s, m = Node.ground i s → s = true := by
  intro m hm i s he
  cases s
  · subst he
    obtain ⟨_, _, _, h, _⟩ := hp _ hm rfl
    cases h
  · rfl

/-- **The provenance threshold restricts**: the threshold on a closure gives
    the threshold on every one of its parts' own closures. -/
theorem provenanceThreshold_of_mem [DecidableEq Label] (wellFormed : Payload → Bool)
    (labelOf : Payload → Label) (P : Policy Signer) (σ : EvidenceRecord Signer Label)
    {as : List (Node Payload)} (hp : ProvenanceThreshold wellFormed labelOf P σ as)
    {m : Node Payload} (hm : m ∈ parts as) : ProvenanceThreshold wellFormed labelOf P σ [m] := by
  intro n hn hs
  rw [parts_singleton] at hn
  exact hp n (depclosure_subset_parts hm hn) hs

/-- **Past the provenance threshold, classified**: every closure is bounded
    or defeasible — the concealed leaf `neither_iff` names is itself ruled
    out, since every leaf is a declared seed (`leaves_are_givens`). -/
theorem bounded_or_defeasible_of_provenanceThreshold [DecidableEq Label]
    (wellFormed : Payload → Bool) (labelOf : Payload → Label) (P : Policy Signer)
    (σ : EvidenceRecord Signer Label) {as : List (Node Payload)}
    (hp : ProvenanceThreshold wellFormed labelOf P σ as) :
    Bounded defeasibleStep as ∨ Defeasible defeasibleStep as := by
  by_cases hd : Defeasible defeasibleStep as
  · exact Or.inr hd
  · refine Or.inl (Classical.byContradiction fun hb => ?_)
    obtain ⟨⟨m, hm, i, rfl⟩, -⟩ := (neither_iff defeasibleStep as).mp ⟨hb, hd⟩
    exact Bool.false_ne_true (leaves_are_givens wellFormed labelOf P σ hp _ hm i false rfl)

/-! ## Strikes and contradictions -/

variable (labelOf : Payload → Label) (P : Policy Signer) (refutes : Label → Label → Bool)

/-- An admitted refutation of `m` is on record: a vouch by an admitted
    voucher for `m`'s id, carrying a label that refutes `m`'s label
    (`refutes l (labelOf p)`). A `ground` part has no label, so nothing
    ever refutes it. -/
def refuted (σ : EvidenceRecord Signer Label) : Node Payload → Bool
  | .ground .. => false
  | .derived i p _ => σ.any fun e => match e with
      | .vouch s t l => P.admittedVoucher s && t == i && refutes l (labelOf p)
      | .corroboration .. => false

/-- **Refutation endures**: an admitted refutation on record stays on
    record as the evidence record grows. -/
theorem refuted_mono {σ σ' : EvidenceRecord Signer Label} (hg : Incl σ σ') {m : Node Payload}
    (h : refuted labelOf P refutes σ m = true) : refuted labelOf P refutes σ' m = true := by
  cases m with
  | ground => simp [refuted] at h
  | derived i p xs => exact any_persists hg h

/-- **Struck**: an admitted refutation of a part whose closure is
    defeasible. A refutation of an entailed step indicts the presumptions
    beneath it (transposition). A strike is a refutation on record, an
    attack, not that anything is false. -/
def Struck (σ : EvidenceRecord Signer Label) (as : List (Node Payload)) : Prop :=
  SomePart (fun m => refuted labelOf P refutes σ m = true ∧ Defeasible defeasibleStep [m]) as

/-- **Contradicted**: an admitted refutation of a part whose closure is
    bounded: some given, some step's kind, or the refuter is
    wrong, and the record cannot choose which. It raises an alarm without
    a diagnosis. -/
def Contradicted (σ : EvidenceRecord Signer Label) (as : List (Node Payload)) : Prop :=
  SomePart (fun m => refuted labelOf P refutes σ m = true ∧ Bounded defeasibleStep [m]) as

/-- **Struck endures**: a strike on record stays on record as the evidence
    record grows. -/
theorem struck_mono {σ σ' : EvidenceRecord Signer Label} (hg : Incl σ σ')
    {as : List (Node Payload)} (h : Struck defeasibleStep labelOf P refutes σ as) :
    Struck defeasibleStep labelOf P refutes σ' as :=
  let ⟨m, hm, hr, hd⟩ := h; ⟨m, hm, refuted_mono labelOf P refutes hg hr, hd⟩

/-- **Contradiction endures**: a contradiction on record stays on record as
    the evidence record grows. -/
theorem contradicted_mono {σ σ' : EvidenceRecord Signer Label} (hg : Incl σ σ')
    {as : List (Node Payload)} (h : Contradicted defeasibleStep labelOf P refutes σ as) :
    Contradicted defeasibleStep labelOf P refutes σ' as :=
  let ⟨m, hm, hr, hb⟩ := h; ⟨m, hm, refuted_mono labelOf P refutes hg hr, hb⟩

/-- `refuted` depends only on the set of policy-admitted items in `σ`. -/
theorem refuted_eq_of_admitted_iff {σ₁ σ₂ : EvidenceRecord Signer Label}
    (h : ∀ e, e.admitted P = true → (e ∈ σ₁ ↔ e ∈ σ₂)) (m : Node Payload) :
    refuted labelOf P refutes σ₁ m = refuted labelOf P refutes σ₂ m := by
  cases m with
  | ground => rfl
  | derived i p xs =>
      exact any_eq_of_admitted_iff h fun e he => by
        cases e with
        | vouch s t l =>
            simp only [Bool.and_eq_true] at he
            exact he.1.1
        | corroboration => simp at he

/-- `Struck` depends only on the set of policy-admitted items in `σ`. -/
theorem struck_iff_of_admitted_iff {σ₁ σ₂ : EvidenceRecord Signer Label}
    (h : ∀ e, e.admitted P = true → (e ∈ σ₁ ↔ e ∈ σ₂)) (as : List (Node Payload)) :
    Struck defeasibleStep labelOf P refutes σ₁ as ↔
      Struck defeasibleStep labelOf P refutes σ₂ as := by
  simp only [Struck, SomePart, refuted_eq_of_admitted_iff labelOf P refutes h]

/-- `Contradicted` depends only on the set of policy-admitted items in `σ`. -/
theorem contradicted_iff_of_admitted_iff {σ₁ σ₂ : EvidenceRecord Signer Label}
    (h : ∀ e, e.admitted P = true → (e ∈ σ₁ ↔ e ∈ σ₂)) (as : List (Node Payload)) :
    Contradicted defeasibleStep labelOf P refutes σ₁ as ↔
      Contradicted defeasibleStep labelOf P refutes σ₂ as := by
  simp only [Contradicted, SomePart, refuted_eq_of_admitted_iff labelOf P refutes h]

/-- **Nothing outside undoes a bounded part**: a bounded closure is never
    struck — `not_bounded_and_defeasible` forbids both at once. -/
theorem bounded_never_struck {as : List (Node Payload)} (hb : Bounded defeasibleStep as)
    (σ : EvidenceRecord Signer Label) : ¬ Struck defeasibleStep labelOf P refutes σ as :=
  fun ⟨_, hm, _, hd⟩ => not_bounded_and_defeasible defeasibleStep as ⟨hb, SomePart.of_mem hm hd⟩

/-- **An admission is kept exactly when no extension strikes it.** A
    corollary of Write-once, `Factoring.kept_iff`. That the closure is not
    struck is a claim on evidence records with no context; an admission made
    once, with no further check, is kept at every later evidence record
    exactly when that claim is monotone along inclusion. Write-once is read
    at the oracle, with monotonicity spelled out at the evidence record's
    growth. -/
theorem admission_kept (as : List (Node Payload)) :
    Factoring.Verifiable Factoring.oracle () id
        (Factoring.inclGrowth (Item Signer Label)).grow
        (fun σ (_ : Unit) => ¬ Struck defeasibleStep labelOf P refutes σ as) ↔
      ∀ σ σ' : EvidenceRecord Signer Label, Incl σ σ' →
        ¬ Struck defeasibleStep labelOf P refutes σ as →
          ¬ Struck defeasibleStep labelOf P refutes σ' as :=
  (Factoring.kept_iff _ _).trans
    ⟨fun h σ σ' hg hn => h σ σ' () hn hg, fun h σ σ' _ hn hg => h σ σ' hg hn⟩

/-- **A bounded admission is kept for good.** A corollary of
    `admission_kept`. A bounded closure is never struck at any evidence
    record (`bounded_never_struck`), so no extension strikes it and the
    admission is kept: the entailment endpoint of Write-once, where a
    defeasible closure is the until-refuted one. -/
theorem bounded_admission_kept {as : List (Node Payload)}
    (hb : Bounded defeasibleStep as) :
    Factoring.Verifiable Factoring.oracle () id
      (Factoring.inclGrowth (Item Signer Label)).grow
      (fun σ (_ : Unit) => ¬ Struck defeasibleStep labelOf P refutes σ as) :=
  (admission_kept defeasibleStep labelOf P refutes _).mpr fun _ σ' _ _ =>
    bounded_never_struck defeasibleStep labelOf P refutes hb σ'

/-- **No refutation vanishes past the provenance threshold**: an admitted
    refutation of any part of a closure strikes it or contradicts it. -/
theorem strikes_or_contradicts [DecidableEq Label] (wellFormed : Payload → Bool)
    {σ₀ : EvidenceRecord Signer Label} {as : List (Node Payload)}
    (hp : ProvenanceThreshold wellFormed labelOf P σ₀ as)
    (σ : EvidenceRecord Signer Label) {m : Node Payload} (hm : m ∈ parts as)
    (hr : refuted labelOf P refutes σ m = true) :
    Struck defeasibleStep labelOf P refutes σ as ∨ Contradicted defeasibleStep labelOf P refutes σ as := by
  rcases bounded_or_defeasible_of_provenanceThreshold defeasibleStep wellFormed labelOf P σ₀
      (provenanceThreshold_of_mem wellFormed labelOf P σ₀ hp hm) with hb | hd
  · exact Or.inr ⟨m, hm, hr, hb⟩
  · exact Or.inl ⟨m, hm, hr, hd⟩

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
    refuted labelOf P refutes σ m = false := by
  cases m with
  | ground => exact hs.elim
  | derived i p xs =>
    cases hr : refuted labelOf P refutes σ (.derived i p xs)
    · rfl
    · obtain ⟨e, -, he⟩ := List.any_eq_true.mp hr
      cases e with
      | vouch s t l =>
        simp only [Bool.and_eq_true] at he
        rw [hs.2 l] at he
        exact absurd he.2 Bool.false_ne_true
      | corroboration => exact absurd he Bool.false_ne_true

/-- **The policy cannot seal**: past the provenance threshold, a part is
    strikeable by some larger evidence record exactly when some label
    refutes it — no admission policy can seal a part the channel leaves
    open. -/
theorem strikeable_iff_of_provenanceThreshold [DecidableEq Label] (wellFormed : Payload → Bool)
    {σ : EvidenceRecord Signer Label} {as : List (Node Payload)}
    (hp : ProvenanceThreshold wellFormed labelOf P σ as)
    {i : Nat} {p : Payload} {xs : List (Node Payload)} (hm : Node.derived i p xs ∈ parts as) :
    (∃ σ', Incl σ σ' ∧ refuted labelOf P refutes σ' (Node.derived i p xs) = true) ↔
      ∃ l, refutes l (labelOf p) = true := by
  constructor
  · rintro ⟨σ', -, hr⟩
    obtain ⟨e, -, he⟩ := List.any_eq_true.mp hr
    cases e with
    | vouch s t l =>
      simp only [Bool.and_eq_true] at he
      exact ⟨l, he.2⟩
    | corroboration => simp at he
  · rintro ⟨l, hl⟩
    obtain ⟨i', p', xs', he, hest⟩ := hp _ hm rfl
    cases he
    simp only [established, Bool.and_eq_true, List.any_eq_true] at hest
    obtain ⟨-, e, -, he⟩ := hest
    cases e with
    | vouch s t l' =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at he
      refine ⟨σ ++ [Item.vouch s i l], fun x hx => List.mem_append_left _ hx, ?_⟩
      simp [refuted, he.1.1, hl]
    | corroboration => simp at he

end Evidence

/-! ## Examples: the worked closure

A spine of four parts: a declared seed (`axiom0`); `proof`, a deduction
from it, admitted as entailed; `obs`, an observation admitted as presumed,
with no inputs; and `concl`, a deduction from both. Four evidence
records, `σ₀` through `σ₃`, grow it from below the provenance threshold to
struck. -/

namespace Evidence.Worked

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
    Bounded id [proof] ∧ Defeasible id [obs] ∧ Defeasible id [concl] := by
  refine ⟨?_, ⟨obs, by decide +kernel, rfl⟩, ⟨obs, by decide +kernel, rfl⟩⟩
  intro m hm
  simp [proof, axiom0, depclosure] at hm
  rcases hm with rfl | rfl <;> rfl

/-- Below the provenance threshold: at `σ₀`, `proof` is unvouched, so the
    closure of `concl` holds an anonymous part. -/
theorem strip_σ₀ : ¬ ProvenanceThreshold wf id P σ₀ [concl] := by
  rw [provenanceThreshold_iff_no_anonymous wf id ok P σ₀ [concl]]; decide +kernel

/-- At the provenance threshold: `σ₁` meets it but does not yet stand
    on its seeds. -/
theorem strip_σ₁ : ProvenanceThreshold wf id P σ₁ [concl] ∧ ¬ StandsOnSeeds wf id ok P σ₁ [concl] := by
  refine ⟨(provenanceThreshold_iff_no_anonymous wf id ok P σ₁ [concl]).mpr (by decide +kernel), ?_⟩
  intro h; have := h concl (by decide +kernel); simp [concl, Node.seed?] at this

/-- Standing, not struck: `σ₂` closes the whole closure and refutes
    nothing. -/
theorem strip_σ₂ : StandsOnSeeds wf id ok P σ₂ [concl] ∧ ¬ Struck id id P differs σ₂ [concl] := by
  refine ⟨fun m hm => ?_, fun ⟨m, hm, hr, _⟩ => ?_⟩
  · have : openSurface wf id ok P σ₂ [concl] = [axiom0] := by decide +kernel
    rw [this] at hm; simp at hm; subst hm; rfl
  · have hparts : parts [concl] = [concl, proof, axiom0, obs] := by decide +kernel
    rw [hparts] at hm; simp at hm
    rcases hm with rfl | rfl | rfl | rfl <;> revert hr <;> decide +kernel

/-- Standing and struck: `σ₃` adds a refutation of `obs`, a presumption. -/
theorem strip_σ₃ : StandsOnSeeds wf id ok P σ₃ [concl] ∧ Struck id id P differs σ₃ [concl] := by
  refine ⟨fun m hm => ?_, ⟨obs, by decide +kernel, by decide +kernel, ⟨obs, by decide +kernel, rfl⟩⟩⟩
  have : openSurface wf id ok P σ₃ [concl] = [axiom0] := by decide +kernel
  rw [this] at hm; simp at hm; subst hm; rfl

/-- The four evidence records grow by inclusion. -/
theorem strip_grows : Factoring.Incl σ₀ σ₁ ∧ Factoring.Incl σ₁ σ₂ ∧ Factoring.Incl σ₂ σ₃ :=
  ⟨fun _ h => List.mem_append_left _ h, fun _ h => List.mem_append_left _ h,
   fun _ h => List.mem_append_left _ h⟩

/-- A refutation of the entailed `concl` strikes, by transposition. -/
theorem transposed_strike : Struck id id P differs [.vouch () 3 true] [concl] ∧
    defeasiblePart id concl = false :=
  ⟨⟨concl, by decide +kernel, by decide +kernel, ⟨obs, by decide +kernel, rfl⟩⟩, rfl⟩

/-- A refutation of the bounded `proof` contradicts, and does not strike. -/
theorem contradiction : Contradicted id id P differs [.vouch () 2 true] [concl] ∧
    ¬ Struck id id P differs [.vouch () 2 true] [proof] :=
  ⟨⟨proof, by decide +kernel, by decide +kernel, classes_of_examples.1⟩,
   bounded_never_struck id id P differs classes_of_examples.1 _⟩

/-- The mode is not the content: a conjecture on a formal given, admitted
    as a presumption, is defeasible. -/
def conj : Node Bool := .derived 5 true [axiom0]
theorem conjecture_defeasible : Defeasible id [conj] ∧ ¬ Bounded id [conj] :=
  ⟨⟨conj, by decide +kernel, rfl⟩,
   fun h => by have := h conj (by decide +kernel); simp [boundedPart, conj] at this⟩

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
    defeasiblePart id (Node.derived 1 false [] : Node Bool) = false :=
  ⟨by decide +kernel, rfl, rfl⟩

end Evidence.Worked
