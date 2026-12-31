import Evidence.Premises

/-!
# Evidence — Faults: the six named defects of a presentation

**Rank: structures (3), the evidence record.** It reads the closure scans
of `Evidence.Premises` and the identity of parts (`Evidence.Node`), and
contributes the faults of a submission as checks on the record. The three
naming faults are failures of the map from parts to names to identify, so
`Identified` asks of the names what binding asks of a commitment function in
the given (the names must bind); the other three are failures of a step, a
grade or a confirmation to meet the condition it asserts. The results are
theorems of this structure; none restates a lower rank.

Each fault is a check on the record, one condition per datum: a name is
unique; a deduction, admitted as entailed, passes the domain's step check;
an asserted grade does not exceed the one the record computes; a
confirmation of a presumption does not read a presumption beneath it. The
list is complete only relative to this vocabulary, and each fault's data
are parameters of its own test; nothing in `Evidence.Premises` depends on
them (`entails`, `asserted`, `builtFrom`, `open_`). That every fault is a
Boolean scan exhibiting its failing part is a remark about how each is
decided, not what any of the four results below rest on.

**What carries content, in four theorems.** Content addressing excludes
all three naming faults at once (`identified_no_naming_fault`): a
collision-resistant digest identifies the closure, and `Identified` alone
already rules out shadowing, equivocation and circularity. **Collisions
are not local**: two root lists, each free of a naming collision, can
collide when joined, a seed in one sharing an id with a built part in the
other (`collision_not_union_closed`) — so `shadowed` and `equivocal` are
checked over the whole closure of the roots, never part by part. Every
other condition here is local, a test over one part's own closure, and for
those the core, the greatest fault-free sub-list of roots, exists
(`core`, `core_faultFree`, `core_greatest`). And each fault is either
durable as the evidence record grows (`accommodated_mono`) or read only at
the presentation's own record, curable as it grows (`inflated_anti`).
-/

namespace Evidence

open Factoring (Incl)

variable {Payload Label Signer : Type}
variable (defeasibleStep : Payload → Bool)
variable (labelOf : Payload → Label) (P : Policy Signer) (refutes : Label → Label → Bool)

/-! ## Collisions of names -/

/-- **Circular**: the part rests on a different part bearing its own id.
    Evidence keys on ids, so a part resting on one bearing its own id is
    read as resting on itself. -/
def circularPart [DecidableEq Payload] (m : Node Payload) : Bool :=
  (depclosure m).any fun n => !(decide (n = m)) && n.id == m.id

/-- **Identified forbids circularity**: within an `Identified` closure, no
    part rests on one bearing its own id. -/
theorem identified_not_circular [DecidableEq Payload] {as : List (Node Payload)}
    (h : Identified as) : ¬ SomePart (fun m => circularPart m = true) as := by
  rintro ⟨m, hm, hc⟩
  obtain ⟨n, hn, hb⟩ := List.any_eq_true.mp hc
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq] at hb
  exact hb.1 (h n (depclosure_subset_parts hm hn) m hm hb.2)

/-- **Shadowed**: a declared seed shares its id with another part of the
    closure, so the seed's standing as a given covers a part the record
    builds or leaves undeclared. Collisions are checked over the whole
    closure of the roots: they are not local, and a union of
    collision-free roots can collide. -/
def shadowed [DecidableEq Payload] (as : List (Node Payload)) : Bool :=
  (parts as).any fun m => m.seed? && (parts as).any fun n => !(decide (n = m)) && n.id == m.id

/-- **Equivocal**: two derived parts share an id with different payloads:
    one name, two contents. Same payload with different inputs is
    alternative support, which is not a fault. Collisions are checked over
    the whole closure of the roots, like `shadowed`: they are not local. -/
def equivocal [DecidableEq Payload] (as : List (Node Payload)) : Bool :=
  (parts as).any fun m => (parts as).any fun n => match m, n with
    | .derived i p _, .derived j q _ => i == j && !(decide (p = q))
    | _, _ => false

/-- **Names that bind exclude all three naming faults.** `Identified`, names
    injective over the closure, rules out shadowing, equivocation and
    circularity; content addressing would supply `Identified`, unmechanized,
    so it is not one more check to run but a reason the three never fire. -/
theorem identified_no_naming_fault [DecidableEq Payload] {as : List (Node Payload)}
    (h : Identified as) :
    shadowed as = false ∧ equivocal as = false ∧
      ¬ SomePart (fun m => circularPart m = true) as := by
  refine ⟨?_, ?_, identified_not_circular h⟩
  · apply Bool.eq_false_iff.mpr; intro hc
    obtain ⟨m, hm, hmb⟩ := List.any_eq_true.mp hc
    simp only [Bool.and_eq_true] at hmb
    obtain ⟨n, hn, hb⟩ := List.any_eq_true.mp hmb.2
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq] at hb
    exact hb.1 (h n hn m hm hb.2)
  · apply Bool.eq_false_iff.mpr; intro hc
    obtain ⟨m, hm, hmb⟩ := List.any_eq_true.mp hc
    obtain ⟨n, hn, hb⟩ := List.any_eq_true.mp hmb
    cases m with
    | ground => cases n <;> simp at hb
    | derived i p xs =>
      cases n with
      | ground => simp at hb
      | derived j q ys =>
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_false_iff_not] at hb
        have := h _ hm _ hn (by simp [Node.id, hb.1])
        cases this; exact hb.2 rfl

/-! ## Steps, presentations, confirmations, channels -/

/-- **Unentailed**: a deduction, admitted as entailed, that the domain's
    step check refuses. The check reads the step's inputs, which
    `wellFormed` and `closureOk` cannot: a smuggled representation — a
    deduction over formal inputs whose content faces the world, claiming
    an entailment its inputs cannot carry — is an instance of what this
    check catches. -/
def unentailedPart (entails : Payload → List (Node Payload) → Bool) : Node Payload → Bool
  | .ground .. => false
  | .derived _ p xs => !defeasibleStep p && !entails p xs

/-- **Inflated**: a presentation at `σa` asserts a grade above the one the
    record computes there. Authority is closed asserted over vouched.
    Identified at the presentation's own record `σa`: later evidence can
    only cure it, so identifying it later needs `σa` exhibited. -/
def inflatedPart [DecidableEq Label] (wellFormed : Payload → Bool) (closureOk : Payload → Bool)
    (asserted : Nat → Option Bucket) (σa : EvidenceRecord Signer Label) (m : Node Payload) : Bool :=
  match asserted m.id with
  | none => false
  | some b => !Bucket.leB b (classify wellFormed labelOf closureOk P σa m)

/-- **Inflation only cures**: an inflation present at a later record was
    present at every earlier one, so as evidence grows an inflation can
    disappear but never appear. -/
theorem inflated_anti [DecidableEq Label] (wellFormed : Payload → Bool) (closureOk : Payload → Bool)
    (asserted : Nat → Option Bucket) {σ σ' : EvidenceRecord Signer Label} (hg : Incl σ σ')
    (m : Node Payload) (h : inflatedPart labelOf P wellFormed closureOk asserted σ' m = true) :
    inflatedPart labelOf P wellFormed closureOk asserted σ m = true := by
  unfold inflatedPart at *
  cases ha : asserted m.id with
  | none => simp [ha] at h
  | some b =>
    simp only [ha, Bool.not_eq_true', Bool.eq_false_iff] at h ⊢
    intro hb
    apply h
    rw [Bucket.leB_iff] at hb ⊢
    exact Bucket.le_trans hb (classify_rank_monotone wellFormed labelOf closureOk P hg m)

/-- **Accommodated**: an admitted corroboration of a presumption read a
    presumption beneath it, a confirmation built from what it confirms.
    `builtFrom s i` lists the ids that signer `s`'s corroboration of part
    `i` read. Only presumptions count: a formal given read by the
    confirmation is not accommodation. -/
def accommodatedPart (builtFrom : Signer → Nat → List Nat) (σ : EvidenceRecord Signer Label) :
    Node Payload → Bool
  | .ground .. => false
  | .derived i p xs => defeasibleStep p && σ.any fun e => match e with
      | .corroboration s t => P.admittedCorroborator s && t == i &&
          (builtFrom s i).any fun j =>
            (parts xs).any fun n => defeasiblePart defeasibleStep n && n.id == j
      | .vouch .. => false

/-- **Accommodation endures**: an accommodation on record stays on record
    as the evidence record grows. -/
theorem accommodated_mono (builtFrom : Signer → Nat → List Nat) {σ σ' : EvidenceRecord Signer Label}
    (hg : Incl σ σ') (m : Node Payload)
    (h : accommodatedPart (Label := Label) defeasibleStep P builtFrom σ m = true) :
    accommodatedPart (Label := Label) defeasibleStep P builtFrom σ' m = true := by
  cases m with
  | ground => simp [accommodatedPart] at h
  | derived i p xs =>
    simp only [accommodatedPart, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, any_persists hg h.2⟩

/-- `accommodatedPart` depends only on the set of policy-admitted items in `σ`. -/
theorem accommodatedPart_eq_of_admitted_iff (builtFrom : Signer → Nat → List Nat)
    {σ₁ σ₂ : EvidenceRecord Signer Label}
    (h : ∀ e, e.admitted P = true → (e ∈ σ₁ ↔ e ∈ σ₂)) (m : Node Payload) :
    accommodatedPart (Label := Label) defeasibleStep P builtFrom σ₁ m =
      accommodatedPart (Label := Label) defeasibleStep P builtFrom σ₂ m := by
  cases m with
  | ground => rfl
  | derived i p xs =>
      simp only [accommodatedPart]
      congr 1
      exact any_eq_of_admitted_iff h fun e he => by
        cases e with
        | corroboration s t =>
            simp only [Bool.and_eq_true] at he
            exact he.1.1
        | vouch => simp at he

/-- **Sealed, decided**: a presumption whose label the domain's channel
    decider `open_` reports closed to refutation. It decides `sealedPart`
    once `open_` agrees with `refutes` (`sealedB_iff`). -/
def sealedB (open_ : Label → Bool) : Node Payload → Bool
  | .ground .. => false
  | .derived _ p _ => defeasibleStep p && !open_ (labelOf p)

/-- `sealedB` agrees with `sealedPart`, identified relative to the
    domain's decider `open_`, whose coherence the domain proves
    (`hopen`). -/
theorem sealedB_iff (open_ : Label → Bool) (hopen : ∀ x, open_ x = true ↔ ∃ l, refutes l x = true)
    (m : Node Payload) :
    sealedB defeasibleStep labelOf open_ m = true ↔ sealedPart defeasibleStep labelOf refutes m := by
  cases m with
  | ground => simp [sealedB, sealedPart]
  | derived i p xs =>
    simp only [sealedB, sealedPart, Bool.and_eq_true, Bool.not_eq_true']
    refine and_congr Iff.rfl ⟨fun h l => ?_, fun h => ?_⟩
    · cases hr : refutes l (labelOf p)
      · rfl
      · have := (hopen _).mpr ⟨l, hr⟩; rw [h] at this; exact absurd this Bool.false_ne_true
    · cases ho : open_ (labelOf p)
      · rfl
      · obtain ⟨l, hl⟩ := (hopen _).mp ho; rw [h l] at hl; exact absurd hl Bool.false_ne_true

/-- Collisions are not local: two clean root sets whose union is
    shadowed. -/
theorem collision_not_union_closed :
    shadowed [Node.ground (Payload := Bool) 1 true] = false ∧
    shadowed [Node.derived 1 false []] = false ∧
    shadowed [Node.ground 1 true, Node.derived 1 false []] = true := by decide +kernel

end Evidence

/-! ## The core: for local tests

A greatest fault-free sub-list of roots exists for the local conditions
only; the collision faults are not local (`collision_not_union_closed`,
above). -/

namespace Evidence

variable {Payload : Type}

/-- **The core**: the greatest sub-list of `as`'s roots every part of
    whose closure passes the local test `ok`. -/
def core (ok : Node Payload → Bool) (as : List (Node Payload)) : List (Node Payload) :=
  as.filter fun a => (parts [a]).all ok

/-- Every part the core stands on passes `ok` — the core is fault-free. -/
theorem core_faultFree (ok : Node Payload → Bool) (as : List (Node Payload)) :
    AllParts (fun m => ok m = true) (core ok as) := by
  intro m hm
  obtain ⟨a, ha, hma⟩ := mem_parts.mp hm
  simp only [core, List.mem_filter, List.all_eq_true] at ha
  exact ha.2 m (by rw [parts_singleton]; exact hma)

/-- The core is the *greatest* fault-free sub-list of roots: any sub-list
    of `as` every part of whose closure passes `ok` is already inside it. -/
theorem core_greatest (ok : Node Payload → Bool) {as bs : List (Node Payload)} (hsub : bs ⊆ as)
    (hb : AllParts (fun m => ok m = true) bs) : bs ⊆ core ok as := by
  intro b hbm
  simp only [core, List.mem_filter, List.all_eq_true]
  refine ⟨hsub hbm, fun m hm => hb m (?_)⟩
  rw [parts_singleton] at hm
  exact mem_parts.mpr ⟨b, hbm, hm⟩

end Evidence

/-! ## Examples: one worked instance per fault -/

namespace Evidence.Gallery

open Evidence Evidence.Worked

/-- Circular: stands on its seeds, and circular. -/
def loop : Node Bool := .derived 3 false [.derived 3 false []]
theorem circular_example :
    StandsOnSeeds wf id ok P [.vouch () 3 false, .corroboration () 3] [loop] ∧
      SomePart (fun m => circularPart m = true) [loop] := by
  refine ⟨fun m hm => ?_, ⟨loop, by decide +kernel, by decide +kernel⟩⟩
  have : openSurface wf id ok P [.vouch () 3 false, .corroboration () 3] [loop] = [] := by
    decide +kernel
  rw [this] at hm; simp at hm

/-- Shadowed: the seed `1` shares its id with a built part. -/
theorem shadowed_example :
    shadowed [Node.derived 5 false [.ground 1 true, .derived 1 false []]] = true := by decide +kernel

/-- Equivocal: one id, two payloads. -/
theorem equivocal_example :
    equivocal [Node.derived 5 false [.derived 2 false [], .derived 2 true []]] = true := by
  decide +kernel

/-- Same id, same payload, different inputs: alternative support. No
    fault flags it, though the list is not `Identified`. -/
theorem alternative_not_fault :
    let as := [Node.derived 5 false [.derived 2 false [], .derived 2 false [axiom0]]]
    ¬ Identified as ∧ equivocal as = false ∧ shadowed as = false ∧
      (parts as).any circularPart = false := by
  decide +kernel

/-- Unentailed, with a toy step check: a strict step needs some input. -/
def toyEntails : Bool → List (Node Bool) → Bool := fun _ xs => !xs.isEmpty
theorem unentailed_example :
    unentailedPart id toyEntails (Node.derived 7 false []) = true ∧
      unentailedPart id toyEntails proof = false := by decide +kernel

/-- Authority: closed asserted for `obs` at σ₁, where it is only
    vouched. -/
def assertClosed : Nat → Option Bucket := fun i => if i = 1 then some .closed else none
theorem authority_example :
    inflatedPart id P wf ok assertClosed σ₁ obs = true ∧
      classify wf id ok P σ₁ obs = .vouched := by decide +kernel

/-- Accommodation: a confirmation of `rep` that read `obs`, a presumption,
    is flagged; one that read only the axiom is not. -/
def rep : Node Bool := .derived 4 true [obs, axiom0]
def Pb : Policy Bool := ⟨fun _ => true, fun _ => true⟩
def builtFrom : Bool → Nat → List Nat := fun s _ => if s then [1] else [0]
theorem accommodation_example :
    accommodatedPart (Label := Bool) id Pb builtFrom [.corroboration true 4] rep = true ∧
      accommodatedPart (Label := Bool) id Pb builtFrom [.corroboration false 4] rep = false := by
  decide +kernel

/-- Sealed: a channel with no refuter, and its coherent decider. -/
theorem sealed_example :
    sealedPart id id (fun _ _ => false) obs := by
  exact (sealedB_iff id id (fun _ _ => false) (fun _ => false) (by simp) obs).mp (by decide +kernel)

end Evidence.Gallery
