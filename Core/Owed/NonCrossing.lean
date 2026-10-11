import Core.Owed.Owes

/-!
# Part 4: the representation theorem

The model has three free settings, each with a trivial value: the context
hidden or recorded, the stratum `S` or the oracle, the growth `G` or
equality. At each of the eight settings, verification is exactly the
conjunction of the conditions whose coordinate is live there, and no failure
of one condition is repaired by a change of another's coordinate
(`non_crossing`, the representation theorem).

Recording the context is a record of its own: the record is `R × X`, growth
moves only the `R` part (`withCtx`), the claim is read there with no context
left (`recorded`), and a commitment to `G` gives one to that growth
(`Commitment.withCtx`). A recorded claim is determined (`recorded_determined`)
and is monotone exactly when the claim is (`monotone_recorded_iff`).

## The eight settings, each with only its own premises

| Context | Stratum | Growth | Verification is | Premises |
|:--|:--|:--|:--|:--|
| hidden | `S` | `G` | certifiable ∧ monotone | `S.Closed`, `Fn C`, `VC ∈ Dec` |
| hidden | `S` | equality | certifiable | `S.Closed`, `Fn C`, injective `C`, equality on `Comm` decided |
| hidden | oracle | `G` | determined ∧ monotone | none |
| hidden | oracle | equality | determined | injective `C` |
| recorded | `S` | `G` | certifiable given the context ∧ monotone | `S.Closed`, `Fn C`, `VC ∈ Dec`, equality on `X` decided |
| recorded | `S` | equality | certifiable given the context | `S.Closed`, `Fn C`, injective `C`, equality on `Comm` and on `X` decided |
| recorded | oracle | `G` | monotone | none |
| recorded | oracle | equality | always | injective `C` |

Each line is its own lemma (`non_crossing_<hidden|recorded>_<S|oracle>_<G|eq>`),
and `non_crossing` is their conjunction, each line carrying only its own
premises. They hold for any commitment to a reflexive growth; the four lines
along equality ask only for the commitment function, since no growth enters
them.

## The two faces

* **The hidden face** reads `Certifiable` over the record alone. Its four
  lines take exactly five verdict patterns
  (`Effective.Profiles.hidden_patterns`): determination, then certifiability
  given the context or monotonicity, then both. Determination reappears on
  its oracle lines.
* **The recorded face** reads `CertifiableGiven`. Through `owes_iff_setting`
  each party owed is the failure of verification at the setting that
  trivializes the other two coordinates, so trust owed ranges over the
  complements of the eight profiles over determination, certifiability
  given the context and monotonicity (`Profile`, the conditions met). The
  statement is made at the bare record, which every design reduces to
  (`Core.Owed.DesignReduction`).

Read setting by setting, the eight lines are one law: a claim verifies at a
setting (`verdictAt`) exactly when it meets every condition live there
(`verdictAt_iff_live`), each setting carrying only its line's premises
(`Setting.Premises`). That right side names no commitment, so two
commitments admissible at a setting give every claim the same verdict there
(`verdictAt_commitment_invariant`). The three conditions are then a sufficient statistic of
verification: two claims receive the same verdict at all eight settings
exactly when they have the same profile (`verdicts_iff_profile`). That every profile occurs, so that
none of the three can be dropped, is a fact of the computable stratum
(`Effective.Profiles.cube_realized`).

## Duality, locality, and rank three

Read through `Factor`, the law says that verification at a setting is the absence of owed trust whose condition is live there (`verdictAt_iff_nothing_owed`): each party is owed exactly where its own single-condition setting fails (`owes_iff_only_fails`), and verifying at a setting is verifying at each of its live single-condition settings (`verdictAt_iff_each_only`). That last form is an instance of a fact about any relation between sets of limitations and claims: such a relation is *local* exactly when it is disjointness from an assignment of owed limitations, and that assignment is unique (`Local.represents`, `Local.of_represents`, `Local.represents_unique`); the model's verdicts are local once every setting's premises hold (`verdictAt_local`). On one claim's eight verdicts, read as a vector, locality picks out exactly the eight live patterns of the profiles (`LocalVector`, `localVector_iff`), and at every fully admissible instance each claim's verdict vector is one of them (`verdicts_local_sound`). Read as a table of claims against settings, the failure relation is covered by the three condition rectangles, by no two once every single-condition failure occurs, and by no other three (`three_cover`, `no_two_cover`, `three_cover_unique`): its Boolean rank is three.

## The faces of a failure

A failure of one condition blocks verification at every setting where that
condition's coordinate is live, whatever the other two coordinates are, and
at any commitment function and reflexive reach (`determination_face`,
`stratum_face`, `growth_face`). These are the three
pick-two impossibilities as the cube's three directions: an undetermined claim has no
verifier with the context hidden, at any stratum, commitment or reflexive
reach (the reading behind CAP); a claim not certifiable given the context has
none at the stratum (the reading behind Rice's theorem); a claim that
is not monotone has none along the growth (EON).
-/

namespace Factoring

universe u

variable {R X : Type} {S : Stratum.{u}}

/-! ## The context recorded -/

/-- Growth with the context recorded: the record is `R × X`, and growth moves
    only the `R` part. -/
def withCtx (G : Growth R) : Growth (R × X) :=
  ⟨fun p q => G.grow p.1 q.1 ∧ p.2 = q.2, fun p => ⟨G.refl p.1, rfl⟩⟩

/-- A claim read over the record with the context recorded; its own context is
    `Unit`. -/
def recorded (φ : R → X → Prop) : R × X → Unit → Prop := fun p _ => φ p.1 p.2

/-- A commitment to `G` gives one to the recorded growth: the committed value
    carries the context beside the record's. -/
def Commitment.withCtx {G : Growth R} {Comm : Type} (Γ : Commitment G Comm) :
    Commitment (withCtx (X := X) G) (Comm × X) where
  C p := (Γ.C p.1, p.2)
  VCProof := Γ.VCProof
  VC h₀ h π := Γ.VC h₀.1 h.1 π ∧ h₀.2 = h.2
  sound _ _ π h := ⟨Γ.sound _ _ π h.1, h.2⟩
  complete _ _ h := let ⟨π, hπ⟩ := Γ.complete _ _ h.1; ⟨π, hπ, h.2⟩

theorem monotone_recorded_iff {G : Growth R} {φ : R → X → Prop} :
    Monotone (withCtx G) (recorded φ) ↔ Monotone G φ :=
  ⟨fun h w w' ξ hφ hg => h (w, ξ) (w', ξ) () hφ ⟨hg, rfl⟩,
   fun h p q _ hφ ⟨hg, he⟩ => by
     obtain ⟨w, ξ⟩ := p; obtain ⟨w', ξ'⟩ := q; cases he; exact h w w' ξ hφ hg⟩

/-- A recorded claim is determined: its only context is `Unit`. -/
theorem recorded_determined (φ : R → X → Prop) : Determined (recorded φ) :=
  fun _ u u' => by cases u; cases u'; exact Iff.rfl

/-- An injective commitment function stays injective with the context
    recorded. -/
private theorem withCtx_injective {Comm : Type} {C : R → Comm}
    (hbind : ∀ w w', C w = C w' → w = w') :
    ∀ p q : R × X, (C p.1, p.2) = (C q.1, q.2) → p = q :=
  fun _ _ h => by
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    exact Prod.ext (hbind _ _ h1) h2

/-! ## The eight settings -/

section Lines

variable {G : Growth R} {Comm : Type} {eR : S.Enc R} {eX : S.Enc X} {eC : S.Enc Comm}

/-- Context hidden, stratum `S`, growth `G`: certifiable and monotone. -/
theorem non_crossing_hidden_S_G (hS : S.Closed) (Γ : Commitment G Comm)
    (eπ : S.Enc Γ.VCProof) (hC : S.Fn eR eC Γ.C)
    (hVC : S.Dec (S.prod eC (S.prod eC eπ)) (fun p => Γ.VC p.1 p.2.1 p.2.2))
    (φ : R → X → Prop) :
    Verifiable S eC Γ.C G.grow φ ↔ Certifiable S eR φ ∧ Monotone G φ :=
  characterization hS Γ eπ hC hVC φ

/-- Context hidden, stratum `S`, equality: certifiable. Along equality no
    growth enters, so the line asks only for the commitment function. -/
theorem non_crossing_hidden_S_eq (hS : S.Closed) (C : R → Comm)
    (hC : S.Fn eR eC C) (hbind : Binding C)
    (hEq : S.Dec (S.prod eC eC) (fun p => p.1 = p.2)) (φ : R → X → Prop) :
    Verifiable S eC C Eq φ ↔ Certifiable S eR φ :=
  snapshot hS C hbind hC hEq φ

/-- `oracle_certifiable_iff`, at the oracle's own universe `Stratum.{u}`
    rather than the pinned flagship's `Stratum.{0}`: the same proof, since
    nothing in it reads the oracle's universe. Kept private and local, so
    the shared flagship (and the libraries that cite it) need no change. -/
private theorem oracle_certifiable_iff' (φ : R → X → Prop) :
    Certifiable (oracle : Stratum.{u}) ⟨⟩ φ ↔ Determined φ :=
  ⟨Certifiable.determined, fun hd => ⟨X, ⟨⟩, φ, trivial,
    fun w ξ => ⟨fun h => ⟨ξ, h⟩, fun ⟨ξ', h⟩ => (hd w ξ' ξ).mp h⟩⟩⟩

/-- Context hidden, the oracle, growth `G`: determined and monotone. -/
theorem non_crossing_hidden_oracle_G (Γ : Commitment G Comm) (φ : R → X → Prop) :
    Verifiable (oracle : Stratum.{u}) ⟨⟩ Γ.C G.grow φ ↔ Determined φ ∧ Monotone G φ :=
  (characterization (eR := ⟨⟩) oracle_closed Γ ⟨⟩ trivial trivial φ).trans
    (and_congr_left' (oracle_certifiable_iff' φ))

/-- Context hidden, the oracle, equality: determined. -/
theorem non_crossing_hidden_oracle_eq (C : R → Comm)
    (hbind : Binding C) (φ : R → X → Prop) :
    Verifiable (oracle : Stratum.{u}) ⟨⟩ C Eq φ ↔ Determined φ :=
  (snapshot (eR := ⟨⟩) oracle_closed C hbind trivial trivial φ).trans
    (oracle_certifiable_iff' φ)

/-- Context recorded, stratum `S`, growth `G`: certifiable given the context,
    and monotone. -/
theorem non_crossing_recorded_S_G (hS : S.Closed) (Γ : Commitment G Comm)
    (eπ : S.Enc Γ.VCProof) (hC : S.Fn eR eC Γ.C)
    (hVC : S.Dec (S.prod eC (S.prod eC eπ)) (fun p => Γ.VC p.1 p.2.1 p.2.2))
    (hEqX : S.Dec (S.prod eX eX) (fun p => p.1 = p.2)) (φ : R → X → Prop) :
    Verifiable S (S.prod eC eX) (Γ.withCtx (X := X)).C (withCtx G).grow (recorded φ) ↔
      CertifiableGiven S eR eX φ ∧ Monotone G φ := by
  have hC' : S.Fn (S.prod eR eX) (S.prod eC eX) (Γ.withCtx (X := X)).C :=
    hS.fn_pair (hS.fn_comp hC hS.fn_fst) hS.fn_snd
  have hVC' : S.Dec (S.prod (S.prod eC eX) (S.prod (S.prod eC eX) eπ))
      (fun p => (Γ.withCtx (X := X)).VC p.1 p.2.1 p.2.2) :=
    hS.dec_and
      (hS.dec_comp (f := fun p : (Comm × X) × ((Comm × X) × Γ.VCProof) =>
          (p.1.1, p.2.1.1, p.2.2)) hVC
        (hS.fn_pair (hS.fn_comp hS.fn_fst hS.fn_fst)
          (hS.fn_pair (hS.fn_comp hS.fn_fst (hS.fn_comp hS.fn_fst hS.fn_snd))
            (hS.fn_comp hS.fn_snd hS.fn_snd))))
      (hS.dec_comp (f := fun p : (Comm × X) × ((Comm × X) × Γ.VCProof) =>
          (p.1.2, p.2.1.2)) hEqX
        (hS.fn_pair (hS.fn_comp hS.fn_snd hS.fn_fst)
          (hS.fn_comp hS.fn_snd (hS.fn_comp hS.fn_fst hS.fn_snd))))
  exact (characterization hS (Γ.withCtx (X := X)) eπ hC' hVC' (recorded φ)).trans
    (and_congr Iff.rfl monotone_recorded_iff)

/-- Context recorded, stratum `S`, equality: certifiable given the context. -/
theorem non_crossing_recorded_S_eq (hS : S.Closed) (C : R → Comm)
    (hC : S.Fn eR eC C) (hbind : Binding C)
    (hEq : S.Dec (S.prod eC eC) (fun p => p.1 = p.2))
    (hEqX : S.Dec (S.prod eX eX) (fun p => p.1 = p.2)) (φ : R → X → Prop) :
    Verifiable S (S.prod eC eX) (fun p : R × X => (C p.1, p.2)) Eq (recorded φ) ↔
      CertifiableGiven S eR eX φ := by
  have hC' : S.Fn (S.prod eR eX) (S.prod eC eX) (fun p : R × X => (C p.1, p.2)) :=
    hS.fn_pair (hS.fn_comp hC hS.fn_fst) hS.fn_snd
  have hEq' : S.Dec (S.prod (S.prod eC eX) (S.prod eC eX)) (fun p => p.1 = p.2) := by
    have h := hS.dec_and
      (hS.dec_comp (f := fun p : (Comm × X) × (Comm × X) => (p.1.1, p.2.1)) hEq
        (hS.fn_pair (hS.fn_comp hS.fn_fst hS.fn_fst) (hS.fn_comp hS.fn_fst hS.fn_snd)))
      (hS.dec_comp (f := fun p : (Comm × X) × (Comm × X) => (p.1.2, p.2.2)) hEqX
        (hS.fn_pair (hS.fn_comp hS.fn_snd hS.fn_fst) (hS.fn_comp hS.fn_snd hS.fn_snd)))
    exact (congrArg (S.Dec _) (funext fun p => propext Prod.ext_iff.symm)) ▸ h
  exact snapshot hS _ (withCtx_injective hbind) hC' hEq' (recorded φ)

/-- Context recorded, the oracle, growth `G`: monotone. -/
theorem non_crossing_recorded_oracle_G (Γ : Commitment G Comm) (φ : R → X → Prop) :
    Verifiable (oracle : Stratum.{u}) ⟨⟩ (Γ.withCtx (X := X)).C (withCtx G).grow (recorded φ) ↔
      Monotone G φ :=
  (characterization (eR := ⟨⟩) oracle_closed (Γ.withCtx (X := X)) ⟨⟩ trivial trivial
    (recorded φ)).trans
    ⟨fun h => monotone_recorded_iff.mp h.2,
      fun h => ⟨(oracle_certifiable_iff' _).mpr (recorded_determined φ),
        monotone_recorded_iff.mpr h⟩⟩

/-- Context recorded, the oracle, equality: every claim. -/
theorem non_crossing_recorded_oracle_eq (C : R → Comm)
    (hbind : Binding C) (φ : R → X → Prop) :
    Verifiable (oracle : Stratum.{u}) ⟨⟩ (fun p : R × X => (C p.1, p.2)) Eq (recorded φ) ↔ True :=
  ((snapshot (eR := ⟨⟩) oracle_closed _ (withCtx_injective hbind) trivial trivial
    (recorded φ)).trans (oracle_certifiable_iff' _)).trans
    ⟨fun _ => trivial, fun _ => recorded_determined φ⟩

/-- **The representation theorem.** At each of the eight settings,
    verification is exactly the conjunction of the conditions whose
    coordinate is live there; each line carries only its own premises. -/
theorem non_crossing (Γ : Commitment G Comm) (eπ : S.Enc Γ.VCProof) (φ : R → X → Prop) :
    (S.Closed → S.Fn eR eC Γ.C →
      S.Dec (S.prod eC (S.prod eC eπ)) (fun p => Γ.VC p.1 p.2.1 p.2.2) →
      (Verifiable S eC Γ.C G.grow φ ↔ Certifiable S eR φ ∧ Monotone G φ)) ∧
    (S.Closed → S.Fn eR eC Γ.C → (∀ w w', Γ.C w = Γ.C w' → w = w') →
      S.Dec (S.prod eC eC) (fun p => p.1 = p.2) →
      (Verifiable S eC Γ.C Eq φ ↔ Certifiable S eR φ)) ∧
    (Verifiable oracle () Γ.C G.grow φ ↔ Determined φ ∧ Monotone G φ) ∧
    ((∀ w w', Γ.C w = Γ.C w' → w = w') → (Verifiable oracle () Γ.C Eq φ ↔ Determined φ)) ∧
    (S.Closed → S.Fn eR eC Γ.C →
      S.Dec (S.prod eC (S.prod eC eπ)) (fun p => Γ.VC p.1 p.2.1 p.2.2) →
      S.Dec (S.prod eX eX) (fun p => p.1 = p.2) →
      (Verifiable S (S.prod eC eX) (Γ.withCtx (X := X)).C (withCtx G).grow (recorded φ) ↔
        CertifiableGiven S eR eX φ ∧ Monotone G φ)) ∧
    (S.Closed → S.Fn eR eC Γ.C → (∀ w w', Γ.C w = Γ.C w' → w = w') →
      S.Dec (S.prod eC eC) (fun p => p.1 = p.2) → S.Dec (S.prod eX eX) (fun p => p.1 = p.2) →
      (Verifiable S (S.prod eC eX) (Γ.withCtx (X := X)).C Eq (recorded φ) ↔
        CertifiableGiven S eR eX φ)) ∧
    (Verifiable oracle () (Γ.withCtx (X := X)).C (withCtx G).grow (recorded φ) ↔ Monotone G φ) ∧
    ((∀ w w', Γ.C w = Γ.C w' → w = w') →
      (Verifiable oracle () (Γ.withCtx (X := X)).C Eq (recorded φ) ↔ True)) :=
  ⟨fun hS hC hVC => non_crossing_hidden_S_G hS Γ eπ hC hVC φ,
    fun hS hC hbind hEq => non_crossing_hidden_S_eq hS Γ.C hC hbind hEq φ,
    non_crossing_hidden_oracle_G Γ φ,
    fun hbind => non_crossing_hidden_oracle_eq Γ.C hbind φ,
    fun hS hC hVC hEqX => non_crossing_recorded_S_G hS Γ eπ hC hVC hEqX φ,
    fun hS hC hbind hEq hEqX => non_crossing_recorded_S_eq hS Γ.C hC hbind hEq hEqX φ,
    non_crossing_recorded_oracle_G Γ φ,
    fun hbind => non_crossing_recorded_oracle_eq Γ.C hbind φ⟩

/-! ## The verdict form of the representation theorem -/

/-- A setting of the representation theorem: the context hidden or recorded, the
    verifier's stratum or the oracle, growth or equality. -/
structure Setting where
  hidden : Bool
  stratum : Bool
  growth : Bool

/-- The verdict a profile gives at a setting: the conjunction of the
    conditions live there. -/
def Setting.live (s : Setting) (p : Profile) : Bool :=
  (!s.hidden || p.det) && (!s.stratum || p.given) && (!s.growth || p.mono)

/-- The verdict on `φ` at a setting: the claim at that line's stratum and
    reach, over the commitment, with the context recorded where it is not
    hidden. -/
def verdictAt (Γ : Commitment G Comm) (eC : S.Enc Comm) (eX : S.Enc X) (s : Setting)
    (φ : R → X → Prop) : Prop :=
  match s.hidden, s.stratum, s.growth with
  | true, true, true => Verifiable S eC Γ.C G.grow φ
  | true, true, false => Verifiable S eC Γ.C Eq φ
  | true, false, true => Verifiable (oracle : Stratum.{u}) ⟨⟩ Γ.C G.grow φ
  | true, false, false => Verifiable (oracle : Stratum.{u}) ⟨⟩ Γ.C Eq φ
  | false, true, true =>
      Verifiable S (S.prod eC eX) (Γ.withCtx (X := X)).C (withCtx G).grow (recorded φ)
  | false, true, false => Verifiable S (S.prod eC eX) (Γ.withCtx (X := X)).C Eq (recorded φ)
  | false, false, true =>
      Verifiable (oracle : Stratum.{u}) ⟨⟩ (Γ.withCtx (X := X)).C (withCtx G).grow (recorded φ)
  | false, false, false =>
      Verifiable (oracle : Stratum.{u}) ⟨⟩ (Γ.withCtx (X := X)).C Eq (recorded φ)

/-! ## ⊩ is a composite of three coordinate operations

`verdictAt`'s eight-line table is not a primitive case split: each line is
one value of a composite of three independent operations on the
verification problem, one per coordinate — record the context (`RecAt`,
`CtxAt`, `CommAt`, `claimAt`, `growAt`, `commitAt`), take the oracle
(`stratAt`, `encAt`), freeze the record (`reachAt`) — applied in whichever
order the setting's three booleans choose. `verdictC` is that composite,
and `verdictC_iff` shows it is `verdictAt`'s table, by `Iff.rfl` in every
one of the eight cases, at the verifier's own stratum's universe: the
oracle is kept universe-polymorphic so `stratAt`'s two branches live in
that one universe. -/

section Compose

/-- The record a setting's line reads: the bare record hidden, or the record
    paired with the context once it is recorded. -/
def RecAt (R X : Type) : Bool → Type
  | true => R
  | false => R × X

/-- The verifier's own context at a setting's line: `X` hidden, none once
    the context is recorded into the record. -/
def CtxAt (X : Type) : Bool → Type
  | true => X
  | false => Unit

/-- The commitment's type at a setting's line: `Comm`, or paired with the
    context once it travels with the record. -/
def CommAt (Comm X : Type) : Bool → Type
  | true => Comm
  | false => Comm × X

/-- The claim read at a setting's line: `φ` itself, or `φ` with no context
    of its own left (`recorded`). -/
def claimAt (φ : R → X → Prop) : (h : Bool) → RecAt R X h → CtxAt X h → Prop
  | true => φ
  | false => recorded φ

/-- The growth at a setting's line: `G`, or `G` carried to the recorded
    record (`withCtx`). -/
def growAt (G : Growth R) : (h : Bool) → Growth (RecAt R X h)
  | true => G
  | false => withCtx G

/-- The commitment at a setting's line: `Γ`, or `Γ` carried to the recorded
    record (`Commitment.withCtx`). -/
def commitAt (Γ : Commitment G Comm) : (h : Bool) → Commitment (growAt (X := X) G h) (CommAt Comm X h)
  | true => Γ
  | false => Γ.withCtx

/-- The power a setting's line runs at: the verifier's own stratum, or the
    oracle. -/
def stratAt (S : Stratum.{u}) : Bool → Stratum.{u}
  | true => S
  | false => oracle

/-- The encoding of the commitment type at a setting's line, read at that
    line's power. -/
def encAt (eC : S.Enc Comm) (eX : S.Enc X) : (h st : Bool) → (stratAt S st).Enc (CommAt Comm X h)
  | true, true => eC
  | false, true => S.prod eC eX
  | true, false => PUnit.unit
  | false, false => PUnit.unit

/-- The reach at a setting's line: the growth, or equality once it is
    frozen. -/
def reachAt {U : Type} (G' : Growth U) : Bool → U → U → Prop
  | true => G'.grow
  | false => Eq

/-- **⊩, composed.** Each coordinate is one independent operation on the
    verification problem, applied in the order the setting's three booleans
    choose: record the context, take the oracle, freeze the record. -/
def verdictC (Γ : Commitment G Comm) (eC : S.Enc Comm) (eX : S.Enc X) (s : Setting)
    (φ : R → X → Prop) : Prop :=
  Verifiable (stratAt S s.stratum) (encAt eC eX s.hidden s.stratum) (commitAt Γ s.hidden).C
    (reachAt (growAt (X := X) G s.hidden) s.growth) (claimAt φ s.hidden)

/-- **The composite is the eight-line table, definitionally.** -/
theorem verdictC_iff (Γ : Commitment G Comm) (eC : S.Enc Comm) (eX : S.Enc X) (s : Setting)
    (φ : R → X → Prop) : verdictC Γ eC eX s φ ↔ verdictAt Γ eC eX s φ := by
  obtain ⟨h, st, g⟩ := s
  cases h <;> cases st <;> cases g <;> exact Iff.rfl

end Compose

/-- The premises of a setting's line, and no others, each guarded by the
    coordinates that need it: the stratum needs closure and an admissible
    commitment function; the stratum along the growth, the extension check
    decided; equality, an injective commitment function; the stratum along
    equality, decided equality of commitments; the stratum with the context
    recorded, decided equality of contexts. -/
def Setting.Premises (Γ : Commitment G Comm) (eR : S.Enc R) (eC : S.Enc Comm) (eX : S.Enc X)
    (eπ : S.Enc Γ.VCProof) (s : Setting) : Prop :=
  (s.stratum = true → S.Closed ∧ S.Fn eR eC Γ.C) ∧
  (s.stratum = true → s.growth = true →
    S.Dec (S.prod eC (S.prod eC eπ)) (fun p => Γ.VC p.1 p.2.1 p.2.2)) ∧
  (s.growth = false → ∀ w w', Γ.C w = Γ.C w' → w = w') ∧
  (s.stratum = true → s.growth = false → S.Dec (S.prod eC eC) (fun p => p.1 = p.2)) ∧
  (s.stratum = true → s.hidden = false → S.Dec (S.prod eX eX) (fun p => p.1 = p.2))

/-- **The verdict form of the representation theorem.** At every setting
    whose line's premises hold, a claim verifies exactly when it meets every
    condition live there: `non_crossing`'s line, with certifiability on the
    hidden lines at the stratum read as determination and certifiability
    given the context (`certifiable_iff_det_given_at`). -/
theorem verdictAt_iff_live (Γ : Commitment G Comm) (eR : S.Enc R) (eC : S.Enc Comm)
    (eX : S.Enc X) (eπ : S.Enc Γ.VCProof) (s : Setting) (hp : Setting.Premises Γ eR eC eX eπ s)
    (φ : R → X → Prop) :
    verdictAt Γ eC eX s φ ↔
      ((s.hidden = true → Determined φ) ∧
        (s.stratum = true → CertifiableGiven S eR eX φ) ∧
        (s.growth = true → Monotone G φ)) := by
  obtain ⟨h, st, gr⟩ := s
  obtain ⟨p1, p2, p3, p4, p5⟩ := hp
  cases h <;> cases st <;> cases gr <;> simp only [verdictAt]
  · exact (non_crossing_recorded_oracle_eq Γ.C (p3 rfl) φ).trans (by simp)
  · exact (non_crossing_recorded_oracle_G Γ φ).trans (by simp)
  · obtain ⟨hS, hC⟩ := p1 rfl
    exact (non_crossing_recorded_S_eq hS Γ.C hC (p3 rfl) (p4 rfl rfl) (p5 rfl rfl) φ).trans
      (by simp)
  · obtain ⟨hS, hC⟩ := p1 rfl
    exact (non_crossing_recorded_S_G hS Γ eπ hC (p2 rfl rfl) (p5 rfl rfl) φ).trans (by simp)
  · exact (non_crossing_hidden_oracle_eq Γ.C (p3 rfl) φ).trans (by simp)
  · exact (non_crossing_hidden_oracle_G Γ φ).trans (by simp)
  · obtain ⟨hS, hC⟩ := p1 rfl
    exact ((non_crossing_hidden_S_eq hS Γ.C hC (p3 rfl) (p4 rfl rfl) φ).trans
      (certifiable_iff_det_given_at hS eX)).trans (by simp)
  · obtain ⟨hS, hC⟩ := p1 rfl
    exact ((non_crossing_hidden_S_G hS Γ eπ hC (p2 rfl rfl) φ).trans
      (and_congr_left' (certifiable_iff_det_given_at hS eX))).trans (by simp [and_assoc])

/-- **The commitment is not a parameter, at every setting.** Two commitments
    to the same growth `G`, each admissible at the setting `s` (each meets
    `s`'s premises, with its own encodings), give every claim the same
    verdict there. The verdict form (`verdictAt_iff_live`) rewrites each
    side to the conditions live at `s`, and that right side reads the claim,
    the stratum, the encodings of the record and the context, and the
    growth, never the commitment. With the stratum, the encodings and the
    growth fixed, the verdict among admissible commitments is therefore a
    function of the claim and the setting alone, at the recorded-context
    lines as at the hidden ones. A commitment the stratum does not admit
    can change the verdict, so the scope is the admission. -/
theorem verdictAt_commitment_invariant {Comm₁ Comm₂ : Type}
    (Γ₁ : Commitment G Comm₁) (Γ₂ : Commitment G Comm₂) (eR : S.Enc R)
    (e₁ : S.Enc Comm₁) (e₂ : S.Enc Comm₂) (eX : S.Enc X)
    (eπ₁ : S.Enc Γ₁.VCProof) (eπ₂ : S.Enc Γ₂.VCProof) (s : Setting)
    (hp₁ : Setting.Premises Γ₁ eR e₁ eX eπ₁ s) (hp₂ : Setting.Premises Γ₂ eR e₂ eX eπ₂ s)
    (φ : R → X → Prop) :
    verdictAt Γ₁ e₁ eX s φ ↔ verdictAt Γ₂ e₂ eX s φ :=
  (verdictAt_iff_live Γ₁ eR e₁ eX eπ₁ s hp₁ φ).trans
    (verdictAt_iff_live Γ₂ eR e₂ eX eπ₂ s hp₂ φ).symm

/-! ## Admissibility: the verifier runs, and every trivialization it applies
    is available

`Setting.Premises` is the conjunction of three named conditions, each
naming what it supplies: the verifier can run at the stratum
(`Setting.Runs`), the freezing trivialization is available once growth is
frozen (`Setting.Freezes`), and the recording trivialization is available
once the context is recorded (`Setting.Records`). This is the gloss
`premises_iff` makes a theorem: a setting is admissible exactly when its
verifier can run and every trivialization its line applies is available —
why `∅` and `{D}` both still ask for an encoding of extension proofs: both
freeze. -/

/-- At the stratum, the verifier runs: closed, computes the commitment, and
    decides the extension check along growth. -/
def Setting.Runs (Γ : Commitment G Comm) (eR : S.Enc R) (eC : S.Enc Comm) (eπ : S.Enc Γ.VCProof)
    (s : Setting) : Prop :=
  (s.stratum = true → S.Closed ∧ S.Fn eR eC Γ.C) ∧
  (s.stratum = true → s.growth = true →
    S.Dec (S.prod eC (S.prod eC eπ)) (fun p => Γ.VC p.1 p.2.1 p.2.2))

/-- Freezing the record is available: the commitment binds, and at the
    stratum its equality is decided. -/
def Setting.Freezes (Γ : Commitment G Comm) (eC : S.Enc Comm) (s : Setting) : Prop :=
  (s.growth = false → ∀ w w', Γ.C w = Γ.C w' → w = w') ∧
  (s.stratum = true → s.growth = false → S.Dec (S.prod eC eC) (fun p => p.1 = p.2))

/-- Recording the context is available: at the stratum, its equality is
    decided. -/
def Setting.Records (eX : S.Enc X) (s : Setting) : Prop :=
  s.stratum = true → s.hidden = false → S.Dec (S.prod eX eX) (fun p => p.1 = p.2)

/-- **Admissibility, glossed truly: a setting is admissible exactly when its
    verifier can run and every trivialization it applies is available.** -/
theorem premises_iff (Γ : Commitment G Comm) (eR : S.Enc R) (eC : S.Enc Comm) (eX : S.Enc X)
    (eπ : S.Enc Γ.VCProof) (s : Setting) :
    Setting.Premises Γ eR eC eX eπ s ↔
      Setting.Runs Γ eR eC eπ s ∧ Setting.Freezes Γ eC s ∧ Setting.Records eX s := by
  unfold Setting.Premises Setting.Runs Setting.Freezes Setting.Records
  constructor
  · rintro ⟨a, b, c, d, e⟩; exact ⟨⟨a, b⟩, ⟨c, d⟩, e⟩
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩, e⟩; exact ⟨a, b, c, d, e⟩

/-! ### Binding is necessary at the frozen settings

`Setting.Freezes`' binding conjunct is not free: at (context hidden, the
oracle, equality) it is the one live premise, and dropping it breaks the
law — a witness whose record is constant forgets everything, so even a
determined claim, the only condition live there, has no verifier. -/

/-- Records `Bool`, every pair related by growth. -/
def allGrowth : Growth Bool := ⟨fun _ _ => True, fun _ => trivial⟩

/-- A commitment that forgets the record: constant. -/
def constCommit : Commitment allGrowth Unit where
  C := fun _ => ()
  VCProof := Unit
  VC := fun _ _ _ => True
  sound := fun _ _ _ _ => trivial
  complete := fun _ _ _ => ⟨(), trivial⟩

/-- The claim "the record is `true`": determined. -/
def isTrue : Bool → Unit → Prop := fun w _ => w = true

/-- **Binding cannot be dropped.** At (hidden, oracle, equality) every
    premise but binding holds vacuously, binding fails, and the law fails:
    the claim is determined (the only live condition), yet it does not
    verify. -/
theorem binding_needed :
    Determined isTrue ∧
      ¬ Setting.Freezes (S := oracle.{0}) constCommit (PUnit.unit) ⟨true, false, false⟩ ∧
      ¬ verdictAt (S := oracle.{0}) constCommit PUnit.unit PUnit.unit ⟨true, false, false⟩
        isTrue := by
  refine ⟨fun _ _ _ => Iff.rfl, fun ⟨hb, _⟩ => ?_, ?_⟩
  · exact Bool.noConfusion (hb rfl true false rfl)
  · rintro ⟨s, hs⟩
    obtain ⟨c, hc⟩ := s.complete true () rfl
    exact Bool.noConfusion (hs false c hc false () rfl)

/-! ## Trust owed, read off the settings -/

/-- **Each party owed is the failure of verification at the setting that
    trivializes the other two coordinates**, at the bare record, which every
    design reduces to (`Core.Owed.DesignReduction`): the witness at the
    oracle with the context hidden and equality; the voucher at the stratum
    with the context recorded and equality; the watcher at the oracle with the
    context recorded and growth. Each line carries only its own premises.

    Each line is the single-condition case of `owes_iff_only_fails` below,
    stated here with fewer hypotheses: `owes_iff_only_fails` takes
    `Setting.Premises`, and so an encoding of extension proofs, even at
    the two lines where no certificate enters. -/
theorem owes_iff_setting (Γ : Commitment G Comm) (φ : R → X → Prop) :
    ((∀ w w', Γ.C w = Γ.C w' → w = w') →
      (Owes S eR eX G (fun _ _ => ()) φ .determination ↔ ¬ Verifiable oracle () Γ.C Eq φ)) ∧
    (S.Closed → S.Fn eR eC Γ.C → (∀ w w', Γ.C w = Γ.C w' → w = w') →
      S.Dec (S.prod eC eC) (fun p => p.1 = p.2) → S.Dec (S.prod eX eX) (fun p => p.1 = p.2) →
      (Owes S eR eX G (fun _ _ => ()) φ .certifiability ↔
        ¬ Verifiable S (S.prod eC eX) (Γ.withCtx (X := X)).C Eq (recorded φ))) ∧
    (Owes S eR eX G (fun _ _ => ()) φ .monotonicity ↔
      ¬ Verifiable oracle () (Γ.withCtx (X := X)).C (withCtx G).grow (recorded φ)) :=
  ⟨fun hbind => (not_congr determinedUnder_const_iff).trans
      (not_congr (non_crossing_hidden_oracle_eq Γ.C hbind φ)).symm,
    fun hS hC hbind hEq hEqX =>
      (not_congr (non_crossing_recorded_S_eq hS Γ.C hC hbind hEq hEqX φ)).symm,
    (not_congr (non_crossing_recorded_oracle_G Γ φ)).symm⟩

/-- **The three conditions are a sufficient statistic of verification.** Two
    claims receive the same verdict at all eight settings exactly when they
    agree on determination, certifiability given the context and
    monotonicity. Forward, the three are read off three lines (the oracle with
    the context hidden and equality; the stratum with the context recorded and
    equality; the oracle with the context recorded and growth). Back, every
    line is a function of the three, the hidden lines at the stratum through
    certifiability as determination with certifiability given the context
    (`certifiable_iff_det_given_at`). -/
theorem verdicts_iff_profile (hS : S.Closed) (Γ : Commitment G Comm) (eπ : S.Enc Γ.VCProof)
    (hC : S.Fn eR eC Γ.C)
    (hVC : S.Dec (S.prod eC (S.prod eC eπ)) (fun p => Γ.VC p.1 p.2.1 p.2.2))
    (hbind : Binding Γ.C)
    (hEq : S.Dec (S.prod eC eC) (fun p => p.1 = p.2))
    (hEqX : S.Dec (S.prod eX eX) (fun p => p.1 = p.2)) (φ ψ : R → X → Prop) :
    ((Verifiable S eC Γ.C G.grow φ ↔ Verifiable S eC Γ.C G.grow ψ) ∧
      (Verifiable S eC Γ.C Eq φ ↔ Verifiable S eC Γ.C Eq ψ) ∧
      (Verifiable oracle () Γ.C G.grow φ ↔ Verifiable oracle () Γ.C G.grow ψ) ∧
      (Verifiable oracle () Γ.C Eq φ ↔ Verifiable oracle () Γ.C Eq ψ) ∧
      (Verifiable S (S.prod eC eX) (Γ.withCtx (X := X)).C (withCtx G).grow (recorded φ) ↔
        Verifiable S (S.prod eC eX) (Γ.withCtx (X := X)).C (withCtx G).grow (recorded ψ)) ∧
      (Verifiable S (S.prod eC eX) (Γ.withCtx (X := X)).C Eq (recorded φ) ↔
        Verifiable S (S.prod eC eX) (Γ.withCtx (X := X)).C Eq (recorded ψ)) ∧
      (Verifiable oracle () (Γ.withCtx (X := X)).C (withCtx G).grow (recorded φ) ↔
        Verifiable oracle () (Γ.withCtx (X := X)).C (withCtx G).grow (recorded ψ)) ∧
      (Verifiable oracle () (Γ.withCtx (X := X)).C Eq (recorded φ) ↔
        Verifiable oracle () (Γ.withCtx (X := X)).C Eq (recorded ψ))) ↔
    ((Determined φ ↔ Determined ψ) ∧
      (CertifiableGiven S eR eX φ ↔ CertifiableGiven S eR eX ψ) ∧
      (Monotone G φ ↔ Monotone G ψ)) := by
  have l1 := fun χ => (non_crossing_hidden_S_G hS Γ eπ hC hVC χ).trans
    (and_congr_left' (certifiable_iff_det_given_at (eR := eR) hS eX))
  have l2 := fun χ => (non_crossing_hidden_S_eq hS Γ.C hC hbind hEq χ).trans
    (certifiable_iff_det_given_at (eR := eR) hS eX)
  have l3 := non_crossing_hidden_oracle_G (X := X) Γ
  have l4 := non_crossing_hidden_oracle_eq (X := X) Γ.C hbind
  have l5 := non_crossing_recorded_S_G hS Γ eπ hC hVC hEqX
  have l6 := non_crossing_recorded_S_eq hS Γ.C hC hbind hEq hEqX
  have l7 := non_crossing_recorded_oracle_G (X := X) Γ
  have l8 := non_crossing_recorded_oracle_eq (X := X) Γ.C hbind
  constructor
  · rintro ⟨-, -, -, h4, -, h6, h7, -⟩
    exact ⟨(l4 φ).symm.trans (h4.trans (l4 ψ)), (l6 φ).symm.trans (h6.trans (l6 ψ)),
      (l7 φ).symm.trans (h7.trans (l7 ψ))⟩
  · rintro ⟨hd, hg, hm⟩
    exact ⟨(l1 φ).trans ((and_congr (and_congr hd hg) hm).trans (l1 ψ).symm),
      (l2 φ).trans ((and_congr hd hg).trans (l2 ψ).symm),
      (l3 φ).trans ((and_congr hd hm).trans (l3 ψ).symm),
      (l4 φ).trans (hd.trans (l4 ψ).symm),
      (l5 φ).trans ((and_congr hg hm).trans (l5 ψ).symm),
      (l6 φ).trans (hg.trans (l6 ψ).symm),
      (l7 φ).trans (hm.trans (l7 ψ).symm),
      (l8 φ).trans (l8 ψ).symm⟩

/-! ## Duality: verification as the absence of owed trust

The verdict form of the representation theorem reads a setting's live
conditions off its three booleans; read through `Factor` instead, the same three booleans say which
conditions are live, and so which parties can be owed there.
`Setting.liveAt` is that reading, `Setting.only` the
setting at which a single party's trust is the only one live, and `OwedAt`
the trust owed whose condition is live at a setting and fails. Verification
is then exactly the absence of such owed trust (`verdictAt_iff_nothing_owed`),
each party owed exactly where its own single-condition setting fails
(`owes_iff_only_fails`), and verifying at a setting is verifying at each of
its live single-condition settings (`verdictAt_iff_each_only`) — the
representation theorem read the other way round. -/

/-- Whether a condition is live at a setting, `Factor` read off `Setting`'s
    three booleans. -/
def Setting.liveAt (s : Setting) : Factor → Bool
  | .determination => s.hidden
  | .certifiability => s.stratum
  | .monotonicity => s.growth

/-- The setting at which only `k` is live. -/
def Setting.only : Factor → Setting
  | .determination => ⟨true, false, false⟩
  | .certifiability => ⟨false, true, false⟩
  | .monotonicity => ⟨false, false, true⟩

/-- **Trust owed at a setting**: the parties whose condition is live there
    and fails, at the bare record. -/
def OwedAt (eR : S.Enc R) (eX : S.Enc X) (G : Growth R) (s : Setting) (φ : R → X → Prop)
    (k : Factor) : Prop :=
  s.liveAt k = true ∧ Owes S eR eX G (fun _ _ => ()) φ k

/-- **Verification is the absence of owed trust.** At every setting whose
    line's premises hold, a claim verifies exactly when it owes no party
    whose condition is live there. -/
theorem verdictAt_iff_nothing_owed (Γ : Commitment G Comm) (eR : S.Enc R) (eC : S.Enc Comm)
    (eX : S.Enc X) (eπ : S.Enc Γ.VCProof) (s : Setting) (hp : Setting.Premises Γ eR eC eX eπ s)
    (φ : R → X → Prop) :
    verdictAt Γ eC eX s φ ↔ ∀ k, ¬ OwedAt eR eX G s φ k := by
  rw [verdictAt_iff_live Γ eR eC eX eπ s hp φ]
  obtain ⟨h, st, gr⟩ := s
  constructor
  · rintro ⟨hd, hg, hm⟩ k ⟨hl, ho⟩
    cases k
    · exact ho (determinedUnder_const_iff.mpr (hd hl))
    · exact ho (hg hl)
    · exact ho (hm hl)
  · intro h
    refine ⟨fun hl => ?_, fun hl => ?_, fun hl => ?_⟩
    · exact determinedUnder_const_iff.mp
        (Classical.byContradiction fun hn => h .determination ⟨hl, hn⟩)
    · exact Classical.byContradiction fun hn => h .certifiability ⟨hl, hn⟩
    · exact Classical.byContradiction fun hn => h .monotonicity ⟨hl, hn⟩

/-- **A party is owed exactly where its own setting fails.** At the setting
    where only `k` is live, failure is owing `k`. -/
theorem owes_iff_only_fails (Γ : Commitment G Comm) (eR : S.Enc R) (eC : S.Enc Comm)
    (eX : S.Enc X) (eπ : S.Enc Γ.VCProof) (k : Factor)
    (hp : Setting.Premises Γ eR eC eX eπ (Setting.only k)) (φ : R → X → Prop) :
    Owes S eR eX G (fun _ _ => ()) φ k ↔ ¬ verdictAt Γ eC eX (Setting.only k) φ := by
  rw [verdictAt_iff_nothing_owed Γ eR eC eX eπ _ hp φ]
  constructor
  · intro ho h; exact h k ⟨by cases k <;> rfl, ho⟩
  · intro h; refine Classical.byContradiction fun hn => h fun j ⟨hl, hj⟩ => ?_
    cases k <;> cases j <;> simp [Setting.only, Setting.liveAt] at hl <;> exact hn hj

/-- **Verifying at a setting is verifying at each of its live single-condition
    settings**, in verification's own terms. -/
theorem verdictAt_iff_each_only (Γ : Commitment G Comm) (eR : S.Enc R) (eC : S.Enc Comm)
    (eX : S.Enc X) (eπ : S.Enc Γ.VCProof) (s : Setting) (hp : Setting.Premises Γ eR eC eX eπ s)
    (hk : ∀ k, s.liveAt k = true → Setting.Premises Γ eR eC eX eπ (Setting.only k))
    (φ : R → X → Prop) :
    verdictAt Γ eC eX s φ ↔ ∀ k, s.liveAt k = true → verdictAt Γ eC eX (Setting.only k) φ := by
  rw [verdictAt_iff_nothing_owed Γ eR eC eX eπ s hp φ]
  constructor
  · intro h k hl
    exact Classical.byContradiction fun hn =>
      h k ⟨hl, (owes_iff_only_fails Γ eR eC eX eπ k (hk k hl) φ).mpr hn⟩
  · rintro h k ⟨hl, ho⟩
    exact (owes_iff_only_fails Γ eR eC eX eπ k (hk k hl) φ).mp ho (h k hl)

/-! ## Locality: a verdict relation as the meet of single-limitation verdicts

`verdictAt_iff_each_only` is an instance of a fact with nothing to do with
verification. A relation between a set of limitations in force and a
claim is **local** when it holds at a set exactly when it holds at each
member alone. A local relation is exactly one representable by
disjointness from an assignment of owed limitations (`Local.represents`,
`Local.of_represents`); that assignment is unique
(`Local.represents_unique`); and persistence and the empty setting follow
(`Local.antitone`, `Local.top`). The model's `verdictAt` is local once
every setting's premises hold (`verdictAt_local`), read through the
setting to which a predicate on `Factor` classically collapses
(`Setting.ofPred`). -/

section Locality

variable {Φ K : Type} (V : (K → Prop) → Φ → Prop)

/-- **Locality.** A verdict relation is local when it holds at a set of
    limitations in force exactly when it holds at each one alone. -/
def Local : Prop := ∀ S φ, V S φ ↔ ∀ k, S k → V (· = k) φ

/-- Trust owed, read off the single-limitation verdicts: `k` is owed when
    the relation fails with `k` alone in force. For the model's verdicts
    this is `Owes` at the bare record (`owes_iff_only_fails`). -/
def Local.owed (φ : Φ) (k : K) : Prop := ¬ V (· = k) φ

/-- **Representation.** A local verdict relation holds at a set of
    limitations exactly when it owes nothing live there. -/
theorem Local.represents (h : Local V) (S : K → Prop) (φ : Φ) :
    V S φ ↔ ∀ k, S k → ¬ Local.owed V φ k := by
  rw [h S φ]; exact forall_congr' fun k => imp_congr_right fun _ => Classical.not_not.symm

/-- **Uniqueness.** Any representation by some `τ` is trust owed. -/
theorem Local.represents_unique (τ : Φ → K → Prop)
    (hτ : ∀ S φ, V S φ ↔ ∀ k, S k → ¬ τ φ k) (φ : Φ) (k : K) :
    τ φ k ↔ Local.owed V φ k := by
  unfold Local.owed
  rw [hτ (· = k) φ]
  constructor
  · intro ht h; exact h k rfl ht
  · intro h; exact Classical.byContradiction fun ht => h fun k' hk' => hk' ▸ ht

/-- **Converse.** Every such representation is local. -/
theorem Local.of_represents (τ : Φ → K → Prop)
    (hτ : ∀ S φ, V S φ ↔ ∀ k, S k → ¬ τ φ k) : Local V := by
  intro S φ
  rw [hτ S φ]
  refine ⟨fun h k hk => (hτ _ φ).mpr fun k' hk' => hk' ▸ h k hk, fun h k hk => ?_⟩
  exact (hτ _ φ).mp (h k hk) k rfl

/-- **Persistence**: a local verdict relation that holds with some
    limitations in force holds with any fewer. -/
theorem Local.antitone (h : Local V) {S S' : K → Prop} (hs : ∀ k, S k → S' k) {φ : Φ}
    (hv : V S' φ) : V S φ :=
  (h S φ).mpr fun k hk => (h S' φ).mp hv k (hs k hk)

/-- A local verdict relation holds of every claim with no limitation in
    force. -/
theorem Local.top (h : Local V) (φ : Φ) : V (fun _ => False) φ :=
  (h _ φ).mpr fun _ hk => hk.elim

/-! ### Locality on a family

`Local` asks representation of every set of limitations at once. `LocalOn`
asks it only on an admissible family `A`: no premise is placed on any set
outside it, which is what `verdictAt_localOn` needs — the model's verdicts
are not local at every set (admissibility fails off the family), only on
one closed under singletons. -/

/-- **Locality on a family.** A verdict relation is local on `A` when it
    holds at every admissible set of limitations exactly when it holds at
    each one alone. -/
def LocalOn (A : (K → Prop) → Prop) (V : (K → Prop) → Φ → Prop) : Prop :=
  ∀ S', A S' → ∀ φ, V S' φ ↔ ∀ k, S' k → V (· = k) φ

/-- **Representation, on the family.** -/
theorem LocalOn.represents {A : (K → Prop) → Prop} {V : (K → Prop) → Φ → Prop}
    (h : LocalOn A V) {S' : K → Prop} (hA : A S') (φ : Φ) :
    V S' φ ↔ ∀ k, S' k → ¬ ¬ V (· = k) φ := by
  rw [h S' hA φ]
  exact forall_congr' fun k => imp_congr_right fun _ => Classical.not_not.symm

/-- **Uniqueness, on the family.** Any representation by some `τ`, admissible
    at every singleton, is trust owed — `Local.represents_unique`'s proof,
    asked only of the family. -/
theorem LocalOn.represents_unique {A : (K → Prop) → Prop} {V : (K → Prop) → Φ → Prop}
    (τ : Φ → K → Prop) (hA : ∀ k, A (· = k))
    (hτ : ∀ S', A S' → ∀ φ, V S' φ ↔ ∀ k, S' k → ¬ τ φ k) (φ : Φ) (k : K) :
    τ φ k ↔ ¬ V (· = k) φ := by
  rw [hτ (· = k) (hA k) φ]
  constructor
  · intro ht h; exact h k rfl ht
  · intro h; exact Classical.byContradiction fun ht => h fun k' hk' => hk' ▸ ht

end Locality

/-- Classically, the setting whose live conditions are exactly a predicate
    `S` on `Factor`: excluded middle collapses `S` to the boolean pattern of
    some setting. -/
noncomputable def Setting.ofPred (S : Factor → Prop) : Setting :=
  ⟨@Decidable.decide _ (Classical.propDecidable (S .determination)),
   @Decidable.decide _ (Classical.propDecidable (S .certifiability)),
   @Decidable.decide _ (Classical.propDecidable (S .monotonicity))⟩

/-- `Setting.ofPred S` is live exactly where `S` holds. -/
theorem Setting.liveAt_ofPred (S : Factor → Prop) (k : Factor) :
    S k ↔ (Setting.ofPred S).liveAt k = true := by
  cases k <;> simp [Setting.ofPred, Setting.liveAt]

/-- The setting at which only `k` is live is `Setting.ofPred` of equality
    with `k`. -/
theorem Setting.only_eq_ofPred (k : Factor) : Setting.only k = Setting.ofPred (· = k) := by
  cases k <;> simp [Setting.ofPred, Setting.only]

/-- **Full admissibility meets every setting's premises.** The six
    hypotheses (the stratum closed; the stratum computing the commitment;
    the extension check, equality of commitments and equality of contexts
    decided; the commitment binding) are the union of what the eight lines
    ask, so with all of them in hand `Setting.Premises` holds at every
    setting at once. This is the form in which locality, which quantifies
    over every setting, asks for admissibility (`verdictAt_local`,
    `verdicts_local_sound`). -/
theorem Setting.premises_of_full (Γ : Commitment G Comm) (eR : S.Enc R) (eC : S.Enc Comm)
    (eX : S.Enc X) (eπ : S.Enc Γ.VCProof) (hS : S.Closed) (hC : S.Fn eR eC Γ.C)
    (hVC : S.Dec (S.prod eC (S.prod eC eπ)) (fun p => Γ.VC p.1 p.2.1 p.2.2))
    (hbind : Binding Γ.C)
    (hEq : S.Dec (S.prod eC eC) (fun p => p.1 = p.2))
    (hEqX : S.Dec (S.prod eX eX) (fun p => p.1 = p.2)) (s : Setting) :
    Setting.Premises Γ eR eC eX eπ s :=
  ⟨fun _ => ⟨hS, hC⟩, fun _ _ => hVC, fun _ => hbind, fun _ _ => hEq, fun _ _ => hEqX⟩

/-- **The model's verdict relation is local.** Read as a function of an
    arbitrary set of limitations in force, classically collapsed to its
    setting (`Setting.ofPred`), `verdictAt` holds at a set exactly when it
    holds at each one alone (`verdictAt_iff_each_only`) — once every line's
    premises hold unconditionally, since locality quantifies over every
    setting at once and not only the one in play. -/
theorem verdictAt_local (Γ : Commitment G Comm) (eR : S.Enc R) (eC : S.Enc Comm) (eX : S.Enc X)
    (eπ : S.Enc Γ.VCProof) (hS : S.Closed) (hC : S.Fn eR eC Γ.C)
    (hVC : S.Dec (S.prod eC (S.prod eC eπ)) (fun p => Γ.VC p.1 p.2.1 p.2.2))
    (hbind : Binding Γ.C)
    (hEq : S.Dec (S.prod eC eC) (fun p => p.1 = p.2))
    (hEqX : S.Dec (S.prod eX eX) (fun p => p.1 = p.2)) :
    Local (fun (S' : Factor → Prop) (φ : R → X → Prop) =>
      verdictAt Γ eC eX (Setting.ofPred S') φ) := by
  have hfull := Setting.premises_of_full Γ eR eC eX eπ hS hC hVC hbind hEq hEqX
  intro S' φ
  show verdictAt Γ eC eX (Setting.ofPred S') φ ↔
    ∀ k, S' k → verdictAt Γ eC eX (Setting.ofPred (· = k)) φ
  rw [verdictAt_iff_each_only Γ eR eC eX eπ (Setting.ofPred S') (hfull _) (fun k _ => hfull _) φ]
  refine forall_congr' fun k => ?_
  rw [← Setting.liveAt_ofPred S' k, Setting.only_eq_ofPred k]

/-- **The model is local on the admissible sets whose single-condition
    settings are admissible too** — no premise asked of any other set of
    limitations: unlike `verdictAt_local`, every setting's premises need not
    hold unconditionally. -/
theorem verdictAt_localOn (Γ : Commitment G Comm) (eR : S.Enc R) (eC : S.Enc Comm) (eX : S.Enc X)
    (eπ : S.Enc Γ.VCProof) :
    LocalOn (fun S' : Factor → Prop => Setting.Premises Γ eR eC eX eπ (Setting.ofPred S') ∧
        ∀ k, S' k → Setting.Premises Γ eR eC eX eπ (Setting.only k))
      (fun (S' : Factor → Prop) (φ : R → X → Prop) => verdictAt Γ eC eX (Setting.ofPred S') φ) := by
  intro S' ⟨hp, hk⟩ φ
  show verdictAt Γ eC eX (Setting.ofPred S') φ ↔
    ∀ k, S' k → verdictAt Γ eC eX (Setting.ofPred (· = k)) φ
  rw [verdictAt_iff_each_only Γ eR eC eX eπ (Setting.ofPred S') hp
    (fun k hl => hk k ((Setting.liveAt_ofPred S' k).mpr hl)) φ]
  refine forall_congr' fun k => ?_
  rw [← Setting.liveAt_ofPred S' k, Setting.only_eq_ofPred k]

/-! ### Local vectors

`Local` is locality of a relation between sets of limitations and claims.
One claim's verdicts, read at the eight settings, are a vector
`v : Setting → Bool`, and locality reads on it directly: `v` is local when
its value at each setting is the meet of its values at that setting's live
single-condition settings, the empty meet true (`LocalVector`).
Equivalently, `v` is true at the setting with nothing live and turns a union
of settings (`Setting.union`) into a conjunction; and the local vectors are
exactly the eight live patterns `s ↦ s.live p`, one per profile `p`, the
profile read off `v` at the three single-condition settings
(`localVector_iff`). A profile is the set of conditions met, so `s.live p`
is true exactly when no condition `p` fails is live at `s`: it is the
vector `[T ∩ s = ∅]` for `T` the trust owed, the complement of `p`.

At every fully admissible instance each claim's verdict vector is local, so
a Boolean statement about the eight verdicts that holds at every live
pattern holds of every claim (`verdicts_local_sound`). At the computable
stratum over the log every live pattern is some claim's, so the converse
holds there too (`Effective.Profiles.verdicts_complete`): a Boolean law
holds of every claim's verdicts exactly when it follows from locality. -/

/-- The union of two settings: a coordinate is live in `s.union s'` when it
    is live in `s` or in `s'`. -/
def Setting.union (s s' : Setting) : Setting :=
  ⟨s.hidden || s'.hidden, s.stratum || s'.stratum, s.growth || s'.growth⟩

/-- **A local verdict vector, the law of the cube**: at every setting, `v`
    is true exactly when it is true at each of that setting's live
    single-condition settings, so `v` at `s` is the meet of `v` at
    `Setting.only k` over the conditions `k` live at `s`. At the setting
    with nothing live the meet is empty, so a local vector is true there. -/
def LocalVector (v : Setting → Bool) : Prop :=
  ∀ s, v s = true ↔ ∀ k, s.liveAt k = true → v (Setting.only k) = true

/-- **The local vectors are the eight live patterns.** (i) A vector is local
    exactly when it is true at the setting with nothing live and takes the
    union of two settings to the conjunction of its values at them. (ii) It
    is local exactly when it is some profile's live pattern `s ↦ s.live p`,
    true at `s` exactly when no condition `p` fails is live at `s`: the
    vector `[T ∩ s = ∅]` for `T` the conditions `p` fails. (iii) A profile
    whose live pattern is `v` is the one `v` reads at the three
    single-condition settings, so `T` is the set of conditions whose
    single-condition setting `v` fails, the profile is unique, and the local
    vectors are exactly eight, one per profile. Each part is a finite check:
    a vector is its eight values. -/
theorem localVector_iff (v : Setting → Bool) :
    (LocalVector v ↔
      v ⟨false, false, false⟩ = true ∧ ∀ s s', v (s.union s') = (v s && v s')) ∧
    (LocalVector v ↔ ∃ p : Profile, v = fun s => s.live p) ∧
    (∀ p : Profile, (v = fun s => s.live p) →
      p = ⟨v (Setting.only .determination), v (Setting.only .certifiability),
        v (Setting.only .monotonicity)⟩) := by
  have hF : ∀ P : Factor → Prop,
      (∀ k, P k) ↔ P .determination ∧ P .certifiability ∧ P .monotonicity :=
    fun P => ⟨fun h => ⟨h _, h _, h _⟩, fun ⟨a, b, c⟩ k => by cases k <;> assumption⟩
  have live_local : ∀ p : Profile, LocalVector fun s => s.live p := by
    intro p s
    obtain ⟨h, st, g⟩ := s
    obtain ⟨d, c, m⟩ := p
    cases h <;> cases st <;> cases g <;> cases d <;> cases c <;> cases m <;>
      simp [Setting.live, Setting.liveAt, Setting.only, hF]
  have ii : LocalVector v ↔ ∃ p : Profile, v = fun s => s.live p := by
    refine ⟨fun hv => ⟨⟨v (Setting.only .determination), v (Setting.only .certifiability),
      v (Setting.only .monotonicity)⟩, funext fun s => ?_⟩, fun ⟨p, hp⟩ => hp ▸ live_local p⟩
    obtain ⟨h, st, g⟩ := s
    have := hv ⟨h, st, g⟩
    refine Bool.eq_iff_iff.2 ?_
    cases h <;> cases st <;> cases g <;>
      simp_all [Setting.live, Setting.liveAt, Setting.only, and_assoc]
  refine ⟨⟨fun hv => ?_, fun ⟨hz, hu⟩ => ?_⟩, ii, fun p hp => ?_⟩
  · obtain ⟨p, rfl⟩ := ii.1 hv
    refine ⟨by simp [Setting.live], fun s s' => ?_⟩
    obtain ⟨h, st, g⟩ := s
    obtain ⟨h', st', g'⟩ := s'
    obtain ⟨d, c, m⟩ := p
    cases h <;> cases st <;> cases g <;> cases h' <;> cases st' <;> cases g' <;> cases d <;>
      cases c <;> cases m <;> simp [Setting.live, Setting.union]
  · refine ii.2 ⟨⟨v (Setting.only .determination), v (Setting.only .certifiability),
      v (Setting.only .monotonicity)⟩, funext fun s => ?_⟩
    have h1 := hu ⟨true, false, false⟩ ⟨false, true, false⟩
    have h2 := hu ⟨true, false, false⟩ ⟨false, false, true⟩
    have h3 := hu ⟨false, true, false⟩ ⟨false, false, true⟩
    have h4 := hu ⟨true, true, false⟩ ⟨false, false, true⟩
    obtain ⟨h, st, g⟩ := s
    cases h <;> cases st <;> cases g <;>
      simp_all [Setting.live, Setting.only, Setting.union]
  · subst hp
    obtain ⟨d, c, m⟩ := p
    simp [Setting.only, Setting.live]

open Classical in
/-- **Every claim's verdict vector is local, at every fully admissible
    instance.** Once every setting's premises hold (the stratum closed,
    computing the commitment and deciding its extension check, the
    commitment binding, and equality of commitments and of contexts
    decided), a claim's eight verdicts, read as Booleans, form a local
    vector: by the verdict form (`verdictAt_iff_live`) the verdict at a
    setting is the meet of the conditions live there, and the verdict at
    `Setting.only k` is condition `k`. So a Boolean statement about the
    eight verdicts that holds at every profile's live pattern holds of every
    claim's verdicts (`localVector_iff`). This is the soundness half of
    completeness, at an arbitrary fully admissible instance; its converse,
    at the computable stratum over the log where every live pattern occurs,
    is `Effective.Profiles.verdicts_complete`. -/
theorem verdicts_local_sound (Γ : Commitment G Comm) (eR : S.Enc R) (eC : S.Enc Comm)
    (eX : S.Enc X) (eπ : S.Enc Γ.VCProof) (hS : S.Closed) (hC : S.Fn eR eC Γ.C)
    (hVC : S.Dec (S.prod eC (S.prod eC eπ)) (fun p => Γ.VC p.1 p.2.1 p.2.2))
    (hbind : Binding Γ.C)
    (hEq : S.Dec (S.prod eC eC) (fun p => p.1 = p.2))
    (hEqX : S.Dec (S.prod eX eX) (fun p => p.1 = p.2)) :
    (∀ φ : R → X → Prop, LocalVector (fun s => decide (verdictAt Γ eC eX s φ))) ∧
    ∀ f : (Setting → Bool) → Bool, (∀ p : Profile, f (fun s => s.live p) = true) →
      ∀ φ : R → X → Prop, f (fun s => decide (verdictAt Γ eC eX s φ)) = true := by
  have hfull := Setting.premises_of_full Γ eR eC eX eπ hS hC hVC hbind hEq hEqX
  have hloc : ∀ φ : R → X → Prop, LocalVector (fun s => decide (verdictAt Γ eC eX s φ)) :=
    fun φ s => by
      simpa using verdictAt_iff_each_only Γ eR eC eX eπ s (hfull _) (fun k _ => hfull _) φ
  refine ⟨hloc, fun f hf φ => ?_⟩
  obtain ⟨p, hp⟩ := (localVector_iff _).2.1.1 (hloc φ)
  rw [hp]
  exact hf p

/-! ## Boolean rank three: the failure relation's cover

Read a claim as a row and a setting as a column of a table, with `φ`
failing at `s` when some condition it owes (`τ φ k`, an assignment of
owed conditions) is live at `s` (`Setting.liveAt`). For the model's own
trust owed this is verification's failure: at a setting whose premises
hold, `φ` fails there exactly when it does not verify
(`verdictAt_iff_nothing_owed`). The table is covered by the three
condition rectangles, one per party (`three_cover`). It is covered by no
two once every single-condition failure occurs among the claims
(`no_two_cover`), and so by no fewer, since a cover by fewer pads with
empty rectangles. That three-cover is the only one, up to relabelling
(`three_cover_unique`). The single-condition failures occur at the
computable stratum (`Effective.Profiles.owedBits_only`). -/

/-- `Setting.only k` is live at `j` exactly when `j = k`. -/
theorem Setting.liveAt_only (k j : Factor) : (Setting.only k).liveAt j = decide (j = k) := by
  cases k <;> cases j <;> rfl

section BooleanRank

variable {Φ : Type} (τ : Φ → Factor → Bool)

/-- `φ` fails at `s`: some condition it owes is live at `s`. -/
def Fails (φ : Φ) (s : Setting) : Prop := ∃ k, τ φ k = true ∧ s.liveAt k = true

/-- A cover of the failure relation by rectangles indexed by `ι`: pairs of a
    predicate on claims and a predicate on settings whose disjunction
    reconstructs `Fails`. -/
def Cover (ι : Type) (A : ι → Φ → Prop) (B : ι → Setting → Prop) : Prop :=
  ∀ φ s, Fails τ φ s ↔ ∃ i, A i φ ∧ B i s

/-- **The three condition rectangles cover it: rank at most three.** -/
theorem three_cover : Cover τ Factor (fun k φ => τ φ k = true) (fun k s => s.liveAt k = true) :=
  fun _ _ => Iff.rfl

/-- The fooling pairs: a claim owing only `k` fails at the single setting of
    the same condition only. -/
theorem fails_only {k j : Factor} {φ : Φ} (hφ : τ φ = (Setting.only k).liveAt) :
    Fails τ φ (Setting.only j) ↔ k = j := by
  constructor
  · rintro ⟨i, h1, h2⟩
    rw [hφ, Setting.liveAt_only] at h1
    rw [Setting.liveAt_only] at h2
    exact (of_decide_eq_true h1).symm.trans (of_decide_eq_true h2)
  · rintro rfl
    refine ⟨k, ?_, ?_⟩
    · rw [hφ, Setting.liveAt_only]; simp
    · rw [Setting.liveAt_only]; simp

/-- **No cover by two rectangles.** Once each condition has a claim owing it
    alone, two rectangles cannot separate the three fooling pairs: two of
    the three must share a rectangle, and then a non-failure is covered. -/
theorem no_two_cover (hs : ∀ k, ∃ φ, τ φ = (Setting.only k).liveAt)
    (A : Bool → Φ → Prop) (B : Bool → Setting → Prop) : ¬ Cover τ Bool A B := by
  intro hcov
  obtain ⟨φd, hd⟩ := hs .determination
  obtain ⟨φc, hc⟩ := hs .certifiability
  obtain ⟨φm, hm⟩ := hs .monotonicity
  obtain ⟨i, hAd, hBd⟩ := (hcov φd (Setting.only .determination)).mp ((fails_only τ hd).mpr rfl)
  obtain ⟨j, hAc, hBc⟩ := (hcov φc (Setting.only .certifiability)).mp ((fails_only τ hc).mpr rfl)
  obtain ⟨l, hAm, hBm⟩ := (hcov φm (Setting.only .monotonicity)).mp ((fails_only τ hm).mpr rfl)
  have cross : ∀ {k k' : Factor} {φ φ' : Φ} (r : Bool), τ φ = (Setting.only k).liveAt →
      τ φ' = (Setting.only k').liveAt → k ≠ k' → A r φ → B r (Setting.only k') → False :=
    fun r h _ hne hA hB => hne ((fails_only τ h).mp ((hcov _ _).mpr ⟨r, hA, hB⟩))
  cases i <;> cases j <;> cases l <;> first
    | exact cross _ hd hc (by decide) hAd hBc
    | exact cross _ hd hm (by decide) hAd hBm
    | exact cross _ hc hm (by decide) hAc hBm

/-- An injective self-map of the three conditions is onto. -/
theorem Factor.surjective_of_injective (f : Factor → Factor) (hf : ∀ a b, f a = f b → a = b) :
    ∀ r, ∃ k, f k = r := by
  intro r
  refine Classical.byContradiction fun hn => ?_
  have hr : ∀ k, f k ≠ r := fun k h => hn ⟨k, h⟩
  have hd := hf .determination .certifiability
  have hc := hf .certifiability .monotonicity
  have hm := hf .determination .monotonicity
  cases e1 : f .determination <;> cases e2 : f .certifiability <;> cases e3 : f .monotonicity <;>
    cases r <;> simp_all

/-- **The cover by three is unique.** Index any three rectangles by the
    conditions, in any order. If they cover the failure relation, each is
    exactly one condition's rectangle, a different one for each. -/
theorem three_cover_unique (hs : ∀ k, ∃ φ, τ φ = (Setting.only k).liveAt)
    (A : Factor → Φ → Prop) (B : Factor → Setting → Prop) (hcov : Cover τ Factor A B) :
    ∀ k, ∃ i, (∀ φ, A i φ ↔ τ φ k = true) ∧ (∀ s : Setting, B i s ↔ s.liveAt k = true) := by
  have pick : ∀ k, ∃ i, ∃ φ, τ φ = (Setting.only k).liveAt ∧ A i φ ∧ B i (Setting.only k) :=
    fun k => by
      obtain ⟨φ, h⟩ := hs k
      obtain ⟨i, hA, hB⟩ := (hcov φ (Setting.only k)).mp ((fails_only τ h).mpr rfl)
      exact ⟨i, φ, h, hA, hB⟩
  let ix : Factor → Factor := fun k => Classical.choose (pick k)
  have ixs : ∀ k, ∃ φ, τ φ = (Setting.only k).liveAt ∧ A (ix k) φ ∧ B (ix k) (Setting.only k) :=
    fun k => Classical.choose_spec (pick k)
  have inside : ∀ k, (∀ ψ, A (ix k) ψ → τ ψ k = true) ∧
      (∀ s : Setting, B (ix k) s → s.liveAt k = true) := by
    intro k
    obtain ⟨φ, h, hA, hB⟩ := ixs k
    refine ⟨fun ψ hψ => ?_, fun s hs' => ?_⟩
    · obtain ⟨j, h1, h2⟩ := (hcov ψ (Setting.only k)).mpr ⟨ix k, hψ, hB⟩
      by_cases hj : j = k
      · exact hj ▸ h1
      · rw [Setting.liveAt_only] at h2; exact absurd (of_decide_eq_true h2) hj
    · obtain ⟨j, h1, h2⟩ := (hcov φ s).mpr ⟨ix k, hA, hs'⟩
      by_cases hj : j = k
      · exact hj ▸ h2
      · rw [h, Setting.liveAt_only] at h1; exact absurd (of_decide_eq_true h1) hj
  have inj : ∀ a b, ix a = ix b → a = b := by
    intro a b he
    obtain ⟨_, _, _, hB⟩ := ixs b
    have := (inside a).2 _ (he ▸ hB)
    by_cases e : a = b
    · exact e
    · rw [Setting.liveAt_only] at this; exact absurd (of_decide_eq_true this) e
  have onto := Factor.surjective_of_injective ix inj
  intro k
  refine ⟨ix k, fun ψ => ⟨(inside k).1 ψ, fun hk => ?_⟩, fun s => ⟨(inside k).2 s, fun hk => ?_⟩⟩
  · obtain ⟨j, hA, hB⟩ :=
      (hcov ψ (Setting.only k)).mp ⟨k, hk, by rw [Setting.liveAt_only]; simp⟩
    obtain ⟨k', rfl⟩ := onto j
    have := (inside k').2 _ hB
    have e : k' = k := by
      by_cases e : k' = k
      · exact e
      · rw [Setting.liveAt_only] at this; exact absurd (of_decide_eq_true this) e
    exact e ▸ hA
  · obtain ⟨φ, h, -, -⟩ := ixs k
    obtain ⟨j, hA, hB⟩ := (hcov φ s).mp ⟨k, by rw [h, Setting.liveAt_only]; simp, hk⟩
    obtain ⟨k', rfl⟩ := onto j
    have := (inside k').1 _ hA
    have e : k' = k := by
      rw [h] at this
      by_cases e : k' = k
      · exact e
      · rw [Setting.liveAt_only] at this; exact absurd (of_decide_eq_true this) e
    exact e ▸ hB

end BooleanRank

/-! ## The faces of a failure -/

/-- **The determination face (CAP).** An undetermined claim has no verifier
    with the context hidden: at any stratum, commitment function and reflexive
    reach. No other hypothesis. -/
theorem determination_face {φ : R → X → Prop} (hnd : ¬ Determined φ) {T : Stratum.{u}}
    {Comm' : Type} {e : T.Enc Comm'} (C : R → Comm') {reach : R → R → Prop}
    (hrefl : Reflexive reach) : ¬ Verifiable T e C reach φ :=
  fun h => hnd (h.determined hrefl)

end Lines

/-- **The growth face (EON).** A claim that is not monotone has no verifier
    along the growth `G`, the context hidden or recorded: at any stratum and
    any commitment function. No other hypothesis. -/
theorem growth_face {G : Growth R} {φ : R → X → Prop} (hnm : ¬ Monotone G φ) :
    (∀ {T : Stratum.{u}} {Comm : Type} (e : T.Enc Comm) (C : R → Comm),
      ¬ Verifiable T e C G.grow φ) ∧
    (∀ {T : Stratum.{u}} {Comm : Type} (e : T.Enc Comm) (C : R × X → Comm),
      ¬ Verifiable T e C (withCtx G).grow (recorded φ)) :=
  ⟨fun _ _ h => hnm h.monotone, fun _ _ h => hnm (monotone_recorded_iff.mp h.monotone)⟩

/-- **The stratum face (the reading behind Rice's theorem).** At a closed
    stratum, a claim not certifiable has no verifier with the context hidden,
    and a claim not certifiable given the context has none with the context
    recorded: at any admissible commitment function and any reflexive reach,
    the growth or equality. A claim not certifiable given the context is not
    certifiable either (`certifiable_iff_det_given_at`), so it fails at all
    four settings at the stratum. -/
theorem stratum_face (hS : S.Closed) {eR : S.Enc R} {φ : R → X → Prop} :
    (¬ Certifiable S eR φ → ∀ {Comm : Type} (e : S.Enc Comm) (C : R → Comm)
      {reach : R → R → Prop}, S.Fn eR e C → (∀ w, reach w w) →
        ¬ Verifiable S e C reach φ) ∧
    (∀ eX : S.Enc X, ¬ CertifiableGiven S eR eX φ → ∀ {Comm : Type} (e : S.Enc Comm)
      (C : R × X → Comm) {reach : R × X → R × X → Prop}, S.Fn (S.prod eR eX) e C →
        (∀ p, reach p p) → ¬ Verifiable S e C reach (recorded φ)) :=
  ⟨fun hnc {_} _ _ {_} hC hrefl h => hnc (h.certifiable hS hC hrefl),
    fun _ hng {_} _ _ {_} hC hrefl h => hng (h.certifiable hS hC hrefl)⟩


end Factoring
