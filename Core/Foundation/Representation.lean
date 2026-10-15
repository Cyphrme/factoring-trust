import Core.Foundation.Characterization

/-!
# Core.Foundation.Representation — trust owed and the representation theorem

**Rank: the foundation (0).** It reads the model and the characterization
(`Core.Foundation.Model`, `Core.Foundation.Characterization`) and nothing
above them. Where the characterization says when a claim verifies, this
module says what a failure to verify is, trust owed (`Owes`), and that the
trust owed represents the verdicts: at each of the eight settings a claim
verifies exactly when it owes nothing live there. It is the foundation's
second theorem. Its roles: the representation theorem, its verdict form,
admissibility, faithfulness, the count, locality, the local vectors, rank
three and the three faces are theorems; `verdictAt_forced` and
`verdictAt_localOn` are corollaries (of `owes_iff_only_fails` and
`verdictAt_iff_each_only`); `grant_needed` is a necessity witness.

The model has three parameters, each with a trivial value: the split (the
context hidden or recorded), the power (the stratum `S` or the oracle), the
reach (the growth `G` or equality). A setting is a choice of value for each,
so there are eight. At each of the eight settings, verification is exactly the
conjunction of the conditions whose coordinate is live there, and no failure
of one condition is repaired by a change of another's coordinate
(`non_crossing`, the representation theorem).

## Trust owed

`Owes S eR eX G φ f` says the claim `φ` owes the party of the condition `f`
(`Factor`), at the bare record:

* a **witness** (`Factor.determination`) where the record does not fix `φ`;
* a **voucher** (`Factor.certifiability`) where no checker in `S` decides `φ`
  even given the context, which is what is left to check once a witness has
  supplied it (`CertifiableGiven`);
* a **watcher** (`Factor.monotonicity`) where growth can revoke `φ`.

The module forces the three parties owed: each is the failure of
verification at the setting that trivializes the other two coordinates
(`owes_iff_only_fails`). It takes nothing new, its eight settings being the
model's three parameters at their trivial values. Designs are read one
rank up (`Core.Maps.Design`): what a domain records beside the record
reduces to the bare record over its designed record
(`Core.Maps.DesignReduction`), and the design-indexed trust owed, `OwesUnder`,
lives there, so every statement here is made at the bare record.

Recording the context is a record of its own: the record is `R × X`, growth
moves only the `R` part (`withCtx`), the claim is read there with no context
left (`recorded`), and the commitment function carries the context beside
its value, `κ × id`, which stays cohesive (`Cohesive.withCtx`, and back over
a context with a value, `cohesive_withCtx_iff`) and whose values a closed
stratum compares from their parts (`Stratum.Closed.dec_eq_prod`). A recorded
claim is determined (`recorded_determined`) and is monotone exactly when the
claim is (`monotone_recorded_iff`).

## The eight settings, each with only its own premises

| Context | Stratum | Growth | Verification is | Premises |
|:--|:--|:--|:--|:--|
| hidden | `S` | `G` | certifiable ∧ monotone | `S.Closed`, `Fn κ`, equality on `Comm` decided, `κ` cohesive |
| hidden | `S` | equality | certifiable | `S.Closed`, `Fn κ`, equality on `Comm` decided, `κ` binds |
| hidden | oracle | `G` | determined ∧ monotone | `κ` cohesive |
| hidden | oracle | equality | determined | `κ` binds |
| recorded | `S` | `G` | certifiable given the context ∧ monotone | `S.Closed`, `Fn κ`, equality on `Comm` and on `X` decided, `κ` cohesive |
| recorded | `S` | equality | certifiable given the context | `S.Closed`, `Fn κ`, equality on `Comm` and on `X` decided, `κ` binds |
| recorded | oracle | `G` | monotone | `κ` cohesive |
| recorded | oracle | equality | always | `κ` binds |

Each line is its own lemma (`non_crossing_<hidden|recorded>_<S|oracle>_<G|eq>`),
except the hidden line at the stratum along the growth, which is the
characterization itself (`verifiable_iff_certifiable_monotone`,
`Core.Foundation.Characterization`); `non_crossing` is their conjunction,
each line carrying only its own premises. They hold for any commitment
function `κ`: the grant is that `κ` is cohesive along the line's reach,
which along equality is binding (`cohesive_discrete_iff_binding`), and at
the stratum the stratum computes `κ` and compares its values. No line reads
an extension check; the deployed verifier, which does, is placed in the
model by `deployed_instance` (`Core.Given.Deployed`).

## The context hidden and recorded

* **The hidden side** reads `Certifiable` over the record alone. Its four
  lines take exactly five verdict patterns
  (`Effective.Profiles.hidden_patterns`): determination, then certifiability
  given the context or monotonicity, then both. Determination reappears on
  its oracle lines.
* **The recorded side** reads `CertifiableGiven`. Through `owes_iff_only_fails`
  each party owed is the failure of verification at the setting that
  trivializes the other two coordinates, so trust owed ranges over the
  complements of the eight profiles over determination, certifiability
  given the context and monotonicity (`Profile`, the conditions met). The
  statement is made at the bare record, which every design reduces to
  (`Core.Maps.DesignReduction`).

Read setting by setting, the eight lines are one law: a claim verifies at a
setting (`verdictAt`) exactly when it meets every condition live there
(`verdictAt_iff_live`), each setting carrying only its line's premises
(`Setting.Premises`, the grant and the verifier running, `premises_iff`).
That right side names no commitment function, so two commitment functions
admissible at a setting give every claim the same verdict there
(`verdictAt_commitment_invariant`). At a fully admissible instance a claim's
verdict vector is the live pattern of its profile, the complement of the
trust it owes (`verdictVector_eq_live`, `profileOf`), so two claims receive
the same verdict at all eight settings exactly when they have the same
profile (`verdicts_iff_profile`): faithfulness, a fact of the map from
claims to verdict vectors. Its image is a fact of the computable stratum:
there every live pattern is some claim's, so the verdict vectors are
exactly the local vectors and none of the three conditions can be dropped
(`Effective.Profiles.completeness`).

## Duality, locality, and rank three

Read through `Factor`, the law says that verification at a setting is the
absence of owed trust whose condition is live there
(`verdictAt_iff_nothing_owed`): each party is owed exactly where its own
single-condition setting fails (`owes_iff_only_fails`), and verifying at a
setting is verifying at each of its live single-condition settings
(`verdictAt_iff_each_only`). That last form is an instance of a fact about
any relation between sets of limitations and claims: such a relation is
*local* exactly when it is disjointness from an assignment of owed
limitations, and that assignment is unique (`Local.represents`,
`Local.of_represents`, `Local.represents_unique`); the model's verdicts are
local once every setting's premises hold (`verdictAt_local`). On one
claim's eight verdicts, read as a vector, locality picks out exactly the
eight live patterns of the profiles (`LocalVector`, `localVector_iff`), and
at every fully admissible instance each claim's verdict vector is the live
pattern of its profile (`verdictVector_eq_live`). Read as a table of claims
against settings, the failure relation is covered by the three condition
rectangles, by no two once every single-condition failure occurs, and by no
other three (`three_cover`, `no_two_cover`, `three_cover_unique`): its
Boolean rank is three.

## The faces of a failure

A face is the four settings that ask one condition. A failure of that
condition blocks verification at every setting of its face, whatever the
other two coordinates are, and at any commitment function and reflexive
reach (`determination_face`, `stratum_face`, `growth_face`). The cube has
three directions, one face per condition, and the impossibilities at the
faces are: an undetermined claim has no verifier with
the context hidden, at any stratum, commitment or reflexive reach (the
reading behind CAP); a claim not certifiable given the context has none at
the stratum (the reading behind Rice's theorem); a claim that is not
monotone has none along the growth (EON).
-/

namespace Factoring

universe u

variable {R X : Type} {S : Stratum.{u}}

/-- The trust `φ` owes at the stratum `S` and over the growth `G`, one party
    per condition: a witness if the record does not fix `φ`; a voucher if no
    checker in `S` decides `φ` even given the context; a watcher if `φ` is
    not monotone. Where the record leaves `φ` undetermined, a witness
    supplies the context, and what is left to check is `CertifiableGiven`. -/
def Owes (S : Stratum.{u}) (eR : S.Enc R) (eX : S.Enc X) (G : Growth R)
    (φ : R → X → Prop) : Factor → Prop
  | .determination => ¬ Determined φ
  | .certifiability => ¬ CertifiableGiven S eR eX φ
  | .monotonicity => ¬ Monotone G φ

/-! ## The context recorded -/

/-- Growth with the context recorded: the record is `R × X`, and growth moves
    only the `R` part. -/
def withCtx (G : Growth R) : Growth (R × X) :=
  ⟨fun p q => G.grow p.1 q.1 ∧ p.2 = q.2, fun p => ⟨G.refl p.1, rfl⟩⟩

/-- A claim read over the record with the context recorded; its own context is
    `Unit`. -/
def recorded (φ : R → X → Prop) : R × X → Unit → Prop := fun p _ => φ p.1 p.2

/-- A commitment to `G` gives one to the recorded growth: the committed value
    carries the context beside the record's. The lines read only its
    function, `κ × id`; the structure serves the instances stated over a
    deployed commitment. -/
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

/-- **Recording keeps cohesion.** If the closure of `G` joins records `κ`
    identifies, the closure of the recorded growth joins pairs the recorded
    function `κ × id` identifies: equal values carry equal contexts, and the
    records' chain of growth steps, with that context held fixed, is a chain
    of recorded growth steps. No context value is needed. -/
theorem Cohesive.withCtx {G : Growth R} {Comm : Type} {κ : R → Comm}
    (h : Cohesive G κ) :
    Cohesive (withCtx (X := X) G) (fun p : R × X => (κ p.1, p.2)) := by
  have hlift : ∀ {w w' : R} (ξ : X), G.star w w' →
      (Factoring.withCtx G).star (w, ξ) (w', ξ) := by
    intro w w' ξ hs
    induction hs with
    | refl => exact .refl _
    | tail _ hg ih => exact ih.tail ⟨hg, rfl⟩
  rintro ⟨w, ξ⟩ ⟨w', ξ'⟩ e
  obtain ⟨hκ, rfl⟩ := Prod.mk.inj e
  exact hlift ξ (h w w' hκ)

/-- **Recording reflects cohesion, over a context with a value.** The
    recorded function `κ × id` is cohesive along the recorded growth exactly
    when `κ` is cohesive along `G`: forward is `Cohesive.withCtx`; back, read
    two records `κ` identifies at one context value, and the recorded
    chain's first coordinates are a chain of growth. With no context value
    every recorded function is cohesive vacuously, so recording needs only
    the forward direction. -/
theorem cohesive_withCtx_iff [Nonempty X] {G : Growth R} {Comm : Type}
    (κ : R → Comm) :
    Cohesive (withCtx (X := X) G) (fun p : R × X => (κ p.1, p.2)) ↔
        Cohesive G κ := by
  have hdrop : ∀ {p q : R × X}, (withCtx G).star p q → G.star p.1 q.1 := by
    intro p q hs
    induction hs with
    | refl => exact .refl _
    | tail _ hg ih => exact ih.tail hg.1
  refine ⟨fun h w w' e => ?_, Cohesive.withCtx⟩
  obtain ⟨ξ⟩ := ‹Nonempty X›
  exact hdrop (h (w, ξ) (w', ξ) (by simp [e]))

/-- **Equality on pairs is decided from its parts** at a closed stratum:
    two pairs are equal exactly when their first parts are and their second
    parts are, and a closed stratum decides that conjunction by reindexing
    each part's decided equality. This is how the stratum compares the
    recorded commitment function's values, a commitment beside a context. -/
theorem Stratum.Closed.dec_eq_prod (hS : S.Closed) {A B : Type} {eA : S.Enc A}
    {eB : S.Enc B} (hA : S.Dec (S.prod eA eA) (fun p => p.1 = p.2))
    (hB : S.Dec (S.prod eB eB) (fun p => p.1 = p.2)) :
    S.Dec (S.prod (S.prod eA eB) (S.prod eA eB)) (fun p => p.1 = p.2) := by
  have h := hS.dec_and
    (hS.dec_comp (f := fun p : (A × B) × (A × B) => (p.1.1, p.2.1)) hA
      (hS.fn_pair (hS.fn_comp hS.fn_fst hS.fn_fst)
          (hS.fn_comp hS.fn_fst hS.fn_snd)))
    (hS.dec_comp (f := fun p : (A × B) × (A × B) => (p.1.2, p.2.2)) hB
      (hS.fn_pair (hS.fn_comp hS.fn_snd hS.fn_fst)
          (hS.fn_comp hS.fn_snd hS.fn_snd)))
  exact (congrArg (S.Dec _) (funext fun p => propext Prod.ext_iff.symm)) ▸ h

/-! ## The eight settings -/

section Lines

variable {G : Growth R} {Comm : Type} {eR : S.Enc R} {eX : S.Enc X} {eC : S.Enc Comm}

/-- Context hidden, stratum `S`, equality: certifiable. Along equality no
    growth enters, so the grant is cohesion along equality, which is binding
    (`cohesive_discrete_iff_binding`): the snapshot leg (`snapshot`). -/
theorem non_crossing_hidden_S_eq (hS : S.Closed) (C : R → Comm)
    (hC : S.Fn eR eC C) (hcoh : Cohesive (discrete R) C)
    (hEq : S.Dec (S.prod eC eC) (fun p => p.1 = p.2)) (φ : R → X → Prop) :
    Verifiable S eC C Eq φ ↔ Certifiable S eR φ :=
  snapshot hS C hcoh hC hEq φ

/-- `oracle_certifiable_iff`, at the oracle's own universe `Stratum.{u}`
    rather than the pinned flagship's `Stratum.{0}`: the same proof, since
    nothing in it reads the oracle's universe. Kept private and local, so
    the shared flagship (and the libraries that cite it) need no change. -/
private theorem oracle_certifiable_iff' (φ : R → X → Prop) :
    Certifiable (oracle : Stratum.{u}) ⟨⟩ φ ↔ Determined φ :=
  ⟨Certifiable.determined, fun hd => ⟨X, ⟨⟩, φ, trivial,
    fun w ξ => ⟨fun h => ⟨ξ, h⟩, fun ⟨ξ', h⟩ => (hd w ξ' ξ).mp h⟩⟩⟩

/-- Context hidden, the oracle, growth `G`: determined and monotone, over a
    commitment function cohesive along `G`. -/
theorem non_crossing_hidden_oracle_G (κ : R → Comm) (hcoh : Cohesive G κ)
    (φ : R → X → Prop) :
    Verifiable (oracle : Stratum.{u}) ⟨⟩ κ G.grow φ ↔ Determined φ ∧
        Monotone G φ :=
  ⟨fun h => ⟨h.determined G.refl, h.monotone⟩, fun ⟨hd, hm⟩ =>
    (verifiable_iff_certifiable_monotone (eR := ⟨⟩) (eC := ⟨⟩) oracle_closed κ
      trivial trivial hcoh φ).mpr ⟨(oracle_certifiable_iff' φ).mpr hd, hm⟩⟩

/-- Context hidden, the oracle, equality: determined, over a commitment
    function cohesive along equality. -/
theorem non_crossing_hidden_oracle_eq (C : R → Comm)
    (hcoh : Cohesive (discrete R) C) (φ : R → X → Prop) :
    Verifiable (oracle : Stratum.{u}) ⟨⟩ C Eq φ ↔ Determined φ :=
  (snapshot (eR := ⟨⟩) oracle_closed C hcoh trivial trivial φ).trans
    (oracle_certifiable_iff' φ)

/-- Context recorded, stratum `S`, growth `G`: certifiable given the context,
    and monotone, over a commitment function cohesive along `G`. Recording
    keeps cohesion (`Cohesive.withCtx`), the stratum computes the recorded
    function by pairing and compares its values from their two parts
    (`Stratum.Closed.dec_eq_prod`), so this is `characterization_cohesive`
    over the recorded record, read through `monotone_recorded_iff`. -/
theorem non_crossing_recorded_S_G (hS : S.Closed) (κ : R → Comm)
    (hC : S.Fn eR eC κ) (hEq : S.Dec (S.prod eC eC) (fun p => p.1 = p.2))
    (hEqX : S.Dec (S.prod eX eX) (fun p => p.1 = p.2)) (hcoh : Cohesive G κ)
    (φ : R → X → Prop) :
    Verifiable S (S.prod eC eX) (fun p : R × X => (κ p.1, p.2)) (withCtx G).grow
        (recorded φ) ↔
      CertifiableGiven S eR eX φ ∧ Monotone G φ :=
  (verifiable_iff_certifiable_monotone hS _
      (hS.fn_pair (hS.fn_comp hC hS.fn_fst) hS.fn_snd) (hS.dec_eq_prod hEq hEqX)
      hcoh.withCtx (recorded φ)).trans
    (and_congr Iff.rfl monotone_recorded_iff)

/-- Recording keeps cohesion along equality: the recorded function `κ × id`
    identifies only equal recorded records when `κ` identifies only equal
    records (`discrete_star_iff`). -/
private theorem cohesive_discrete_withCtx {C : R → Comm}
    (hcoh : Cohesive (discrete R) C) :
    Cohesive (discrete (R × X)) (fun p : R × X => (C p.1, p.2)) :=
  fun ⟨a, b⟩ ⟨c, d⟩ h => discrete_star_iff.mpr <|
    (Prod.mk.inj h).elim fun h1 h2 => by
      subst h2
      exact congrArg (·, b) (discrete_star_iff.mp (hcoh a c h1))

/-- Context recorded, stratum `S`, equality: certifiable given the context,
    over a commitment function cohesive along equality. The recorded
    function `κ × id` is then cohesive along equality on the recorded
    record, and the snapshot leg there reads the recorded claim. -/
theorem non_crossing_recorded_S_eq (hS : S.Closed) (C : R → Comm)
    (hC : S.Fn eR eC C) (hcoh : Cohesive (discrete R) C)
    (hEq : S.Dec (S.prod eC eC) (fun p => p.1 = p.2))
    (hEqX : S.Dec (S.prod eX eX) (fun p => p.1 = p.2)) (φ : R → X → Prop) :
    Verifiable S (S.prod eC eX) (fun p : R × X => (C p.1, p.2)) Eq (recorded φ) ↔
      CertifiableGiven S eR eX φ :=
  snapshot hS _ (cohesive_discrete_withCtx hcoh)
    (hS.fn_pair (hS.fn_comp hC hS.fn_fst) hS.fn_snd) (hS.dec_eq_prod hEq hEqX)
    (recorded φ)

/-- Context recorded, the oracle, growth `G`: monotone, over a commitment
    function cohesive along `G`. -/
theorem non_crossing_recorded_oracle_G (κ : R → Comm) (hcoh : Cohesive G κ)
    (φ : R → X → Prop) :
    Verifiable (oracle : Stratum.{u}) ⟨⟩ (fun p : R × X => (κ p.1, p.2))
        (withCtx G).grow (recorded φ) ↔
      Monotone G φ :=
  (verifiable_iff_certifiable_monotone (eR := ⟨⟩) (eC := ⟨⟩) oracle_closed _
    trivial trivial hcoh.withCtx (recorded φ)).trans
    ⟨fun h => monotone_recorded_iff.mp h.2,
      fun h => ⟨(oracle_certifiable_iff' _).mpr (recorded_determined φ),
        monotone_recorded_iff.mpr h⟩⟩

/-- Context recorded, the oracle, equality: every claim, over a commitment
    function cohesive along equality. -/
theorem non_crossing_recorded_oracle_eq (C : R → Comm)
    (hcoh : Cohesive (discrete R) C) (φ : R → X → Prop) :
    Verifiable (oracle : Stratum.{u}) ⟨⟩ (fun p : R × X => (C p.1, p.2)) Eq
        (recorded φ) ↔ True :=
  ((snapshot (eR := ⟨⟩) oracle_closed _ (cohesive_discrete_withCtx hcoh) trivial
    trivial (recorded φ)).trans (oracle_certifiable_iff' _)).trans
    ⟨fun _ => trivial, fun _ => recorded_determined φ⟩

/-- **The representation theorem.** At each of the eight settings,
    verification over a commitment function `κ` is exactly the conjunction
    of the conditions whose coordinate is live there; each line carries only
    its own premises. Along growth the grant is cohesion along `G`, along
    equality it is binding, and at the stratum the stratum computes `κ` and
    compares its values (and, with the context recorded, compares contexts).
    No extension check enters any line. -/
theorem non_crossing (κ : R → Comm) (φ : R → X → Prop) :
    (S.Closed → S.Fn eR eC κ → S.Dec (S.prod eC eC) (fun p => p.1 = p.2) →
      Cohesive G κ →
      (Verifiable S eC κ G.grow φ ↔ Certifiable S eR φ ∧ Monotone G φ)) ∧
    (S.Closed → S.Fn eR eC κ → Cohesive (discrete R) κ →
      S.Dec (S.prod eC eC) (fun p => p.1 = p.2) →
      (Verifiable S eC κ Eq φ ↔ Certifiable S eR φ)) ∧
    (Cohesive G κ →
      (Verifiable oracle () κ G.grow φ ↔ Determined φ ∧ Monotone G φ)) ∧
    (Cohesive (discrete R) κ →
      (Verifiable oracle () κ Eq φ ↔ Determined φ)) ∧
    (S.Closed → S.Fn eR eC κ → S.Dec (S.prod eC eC) (fun p => p.1 = p.2) →
      S.Dec (S.prod eX eX) (fun p => p.1 = p.2) → Cohesive G κ →
      (Verifiable S (S.prod eC eX) (fun p : R × X => (κ p.1, p.2))
          (withCtx G).grow (recorded φ) ↔
        CertifiableGiven S eR eX φ ∧ Monotone G φ)) ∧
    (S.Closed → S.Fn eR eC κ → Cohesive (discrete R) κ →
      S.Dec (S.prod eC eC) (fun p => p.1 = p.2) → S.Dec (S.prod eX eX) (fun p => p.1 = p.2) →
      (Verifiable S (S.prod eC eX) (fun p : R × X => (κ p.1, p.2)) Eq
          (recorded φ) ↔
        CertifiableGiven S eR eX φ)) ∧
    (Cohesive G κ →
      (Verifiable oracle () (fun p : R × X => (κ p.1, p.2)) (withCtx G).grow
          (recorded φ) ↔
        Monotone G φ)) ∧
    (Cohesive (discrete R) κ →
      (Verifiable oracle () (fun p : R × X => (κ p.1, p.2)) Eq (recorded φ) ↔
          True)) :=
  ⟨fun hS hC hEq hcoh => verifiable_iff_certifiable_monotone hS κ hC hEq hcoh φ,
    fun hS hC hcoh hEq => non_crossing_hidden_S_eq hS κ hC hcoh hEq φ,
    fun hcoh => non_crossing_hidden_oracle_G κ hcoh φ,
    fun hcoh => non_crossing_hidden_oracle_eq κ hcoh φ,
    fun hS hC hEq hEqX hcoh =>
        non_crossing_recorded_S_G hS κ hC hEq hEqX hcoh φ,
    fun hS hC hcoh hEq hEqX =>
        non_crossing_recorded_S_eq hS κ hC hcoh hEq hEqX φ,
    fun hcoh => non_crossing_recorded_oracle_G κ hcoh φ,
    fun hcoh => non_crossing_recorded_oracle_eq κ hcoh φ⟩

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
    reach, over the commitment function `κ`, with the context recorded
    beside the record where it is not hidden. -/
def verdictAt (G : Growth R) (κ : R → Comm) (eC : S.Enc Comm) (eX : S.Enc X)
    (s : Setting) (φ : R → X → Prop) : Prop :=
  match s.hidden, s.stratum, s.growth with
  | true, true, true => Verifiable S eC κ G.grow φ
  | true, true, false => Verifiable S eC κ Eq φ
  | true, false, true => Verifiable (oracle : Stratum.{u}) ⟨⟩ κ G.grow φ
  | true, false, false => Verifiable (oracle : Stratum.{u}) ⟨⟩ κ Eq φ
  | false, true, true =>
      Verifiable S (S.prod eC eX) (fun p : R × X => (κ p.1, p.2))
          (withCtx G).grow (recorded φ)
  | false, true, false =>
      Verifiable S (S.prod eC eX) (fun p : R × X => (κ p.1, p.2)) Eq
          (recorded φ)
  | false, false, true =>
      Verifiable (oracle : Stratum.{u}) ⟨⟩ (fun p : R × X => (κ p.1, p.2))
          (withCtx G).grow (recorded φ)
  | false, false, false =>
      Verifiable (oracle : Stratum.{u}) ⟨⟩ (fun p : R × X => (κ p.1, p.2)) Eq
          (recorded φ)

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

/-- The commitment function at a setting's line: `κ`, or `κ` beside the
    context once the context is recorded. -/
def commitAt (κ : R → Comm) : (h : Bool) → RecAt R X h → CommAt Comm X h
  | true => κ
  | false => fun p : R × X => (κ p.1, p.2)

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
def verdictC (G : Growth R) (κ : R → Comm) (eC : S.Enc Comm) (eX : S.Enc X)
    (s : Setting) (φ : R → X → Prop) : Prop :=
  Verifiable (stratAt S s.stratum) (encAt eC eX s.hidden s.stratum)
      (commitAt (X := X) κ s.hidden)
    (reachAt (growAt (X := X) G s.hidden) s.growth) (claimAt φ s.hidden)

/-- **The composite is the eight-line table, definitionally.** -/
theorem verdictC_iff (G : Growth R) (κ : R → Comm) (eC : S.Enc Comm)
    (eX : S.Enc X) (s : Setting) (φ : R → X → Prop) : verdictC G κ eC eX s φ ↔
        verdictAt G κ eC eX s φ := by
  obtain ⟨h, st, g⟩ := s
  cases h <;> cases st <;> cases g <;> exact Iff.rfl

end Compose

/-- The reach a setting's line verifies along, as a growth: `G`, or the
    discrete growth once the record is frozen. -/
def Setting.reach (s : Setting) (G : Growth R) : Growth R :=
  match s.growth with
  | true => G
  | false => discrete R

/-- The premises of a setting's line, and no others: the commitment function
    is cohesive along the line's reach, which along equality is binding
    (`cohesive_discrete_iff_binding`); at the stratum, the stratum is closed,
    computes the commitment function and decides equality of its values;
    and at the stratum with the context recorded, it decides equality of
    contexts. -/
def Setting.Premises (G : Growth R) (κ : R → Comm) (eR : S.Enc R)
    (eC : S.Enc Comm) (eX : S.Enc X) (s : Setting) : Prop :=
  Cohesive (s.reach G) κ ∧
  (s.stratum = true → S.Closed ∧ S.Fn eR eC κ ∧ S.Dec (S.prod eC eC)
      (fun p => p.1 = p.2)) ∧
  (s.stratum = true → s.hidden = false →
    S.Dec (S.prod eX eX) (fun p => p.1 = p.2))

/-- **The verdict form of the representation theorem.** At every setting
    whose line's premises hold, a claim verifies exactly when it meets every
    condition live there: `non_crossing`'s line, with cohesion along the
    growth read off the grant, binding along equality read off it through
    `cohesive_discrete_iff_binding`, and certifiability on the hidden lines
    at the stratum read as determination and certifiability given the
    context (`certifiable_iff_det_given_at`). -/
theorem verdictAt_iff_live (G : Growth R) (κ : R → Comm) (eR : S.Enc R)
    (eC : S.Enc Comm)
    (eX : S.Enc X) (s : Setting) (hp : Setting.Premises G κ eR eC eX s)
    (φ : R → X → Prop) :
    verdictAt G κ eC eX s φ ↔
      ((s.hidden = true → Determined φ) ∧
        (s.stratum = true → CertifiableGiven S eR eX φ) ∧
        (s.growth = true → Monotone G φ)) := by
  obtain ⟨h, st, gr⟩ := s
  obtain ⟨hcoh, p1, p2⟩ := hp
  cases h <;> cases st <;> cases gr <;> simp only [verdictAt]
  · exact (non_crossing_recorded_oracle_eq κ hcoh φ).trans (by simp)
  · exact (non_crossing_recorded_oracle_G (G := G) κ hcoh φ).trans (by simp)
  · obtain ⟨hS, hC, hEq⟩ := p1 rfl
    exact (non_crossing_recorded_S_eq hS κ hC hcoh hEq (p2 rfl rfl) φ).trans
      (by simp)
  · obtain ⟨hS, hC, hEq⟩ := p1 rfl
    exact (non_crossing_recorded_S_G (G := G) hS κ hC hEq (p2 rfl rfl) hcoh
      φ).trans (by simp)
  · exact (non_crossing_hidden_oracle_eq κ hcoh φ).trans (by simp)
  · exact (non_crossing_hidden_oracle_G (G := G) κ hcoh φ).trans (by simp)
  · obtain ⟨hS, hC, hEq⟩ := p1 rfl
    exact ((non_crossing_hidden_S_eq hS κ hC hcoh hEq φ).trans
      (certifiable_iff_det_given_at hS eX)).trans (by simp)
  · obtain ⟨hS, hC, hEq⟩ := p1 rfl
    exact ((verifiable_iff_certifiable_monotone (G := G) hS κ hC hEq hcoh
      φ).trans (and_congr_left' (certifiable_iff_det_given_at hS eX))).trans
      (by simp [and_assoc])

/-- **The commitment function is not a parameter, at every setting.** Two
    commitment functions, each admissible at the setting `s` (each meets
    `s`'s premises, with its own encodings), give every claim the same
    verdict there. The verdict form (`verdictAt_iff_live`) rewrites each
    side to the conditions live at `s`, and that right side reads the claim,
    the stratum, the encodings of the record and the context, and the
    growth, never the commitment function. With the stratum, the encodings
    and the growth fixed, the verdict among admissible commitment functions
    is therefore a function of the claim and the setting alone, at the
    recorded-context lines as at the hidden ones. A function that is not
    cohesive along the reach, or that the stratum does not compute or
    compare, can change the verdict, so the scope is the admission. -/
theorem verdictAt_commitment_invariant {Comm₁ Comm₂ : Type}
    (κ₁ : R → Comm₁) (κ₂ : R → Comm₂) (eR : S.Enc R)
    (e₁ : S.Enc Comm₁) (e₂ : S.Enc Comm₂) (eX : S.Enc X) (s : Setting)
    (hp₁ : Setting.Premises G κ₁ eR e₁ eX s)
    (hp₂ : Setting.Premises G κ₂ eR e₂ eX s) (φ : R → X → Prop) :
    verdictAt G κ₁ e₁ eX s φ ↔ verdictAt G κ₂ e₂ eX s φ :=
  (verdictAt_iff_live G κ₁ eR e₁ eX s hp₁ φ).trans
    (verdictAt_iff_live G κ₂ eR e₂ eX s hp₂ φ).symm

/-! ## Admissibility: the grant, and the verifier runs

`Setting.Premises` is the conjunction of two named conditions. The grant
(`Setting.Grant`) is the one premise on the commitment function: it is
cohesive along the setting's reach, which along equality is binding. The
verifier runs (`Setting.Runs`) is the one premise on the stratum, asked only
where the setting runs at the stratum: it is closed, computes the commitment
function and compares its values, and compares contexts once they are
recorded. Neither clause names an extension check. `premises_iff` states the
split. -/

/-- The grant: the commitment function is cohesive along the setting's
    reach. -/
def Setting.Grant (G : Growth R) (κ : R → Comm) (s : Setting) : Prop :=
  Cohesive (s.reach G) κ

/-- At the stratum, the verifier runs: closed, computes the commitment
    function, decides equality of its values, and with the context recorded
    decides equality of contexts. -/
def Setting.Runs (κ : R → Comm) (eR : S.Enc R) (eC : S.Enc Comm) (eX : S.Enc X)
    (s : Setting) : Prop :=
  (s.stratum = true → S.Closed ∧ S.Fn eR eC κ ∧ S.Dec (S.prod eC eC)
      (fun p => p.1 = p.2)) ∧
  (s.stratum = true → s.hidden = false →
    S.Dec (S.prod eX eX) (fun p => p.1 = p.2))

/-- **Admissibility is the grant and the verifier running.** -/
theorem premises_iff (G : Growth R) (κ : R → Comm) (eR : S.Enc R)
    (eC : S.Enc Comm) (eX : S.Enc X) (s : Setting) :
    Setting.Premises G κ eR eC eX s ↔ Setting.Grant G κ s ∧
        Setting.Runs κ eR eC eX s :=
  Iff.rfl

/-! ### Binding is necessary at the frozen settings

The grant at a frozen setting is binding, and it is not free: at (context
hidden, the oracle, equality) it is the one live premise, and dropping it
breaks the law — a commitment function that is constant forgets
everything, so even a determined claim, the only condition live there, has
no verifier. -/

/-- Records `Bool`, every pair related by growth. -/
def allGrowth : Growth Bool := ⟨fun _ _ => True, fun _ => trivial⟩

/-- The claim "the record is `true`": determined. -/
def isTrue : Bool → Unit → Prop := fun w _ => w = true

/-- **The grant cannot be dropped.** At (hidden, oracle, equality) every
    premise but the grant holds vacuously, the grant, cohesion along
    equality, fails for the constant commitment function, since the closure
    of the discrete growth is equality (`discrete_star_iff`), and the law
    fails: the claim is determined (the only live condition), yet it does
    not verify. -/
theorem grant_needed :
    Determined isTrue ∧
      ¬ Setting.Grant allGrowth (fun _ : Bool => ()) ⟨true, false, false⟩ ∧
      ¬ verdictAt (S := oracle.{0}) allGrowth
          (fun _ : Bool => ()) PUnit.unit PUnit.unit
        ⟨true, false, false⟩ isTrue := by
  refine ⟨fun _ _ _ => Iff.rfl, fun h => ?_, fun ⟨s, hs⟩ => ?_⟩
  · exact Bool.noConfusion (discrete_star_iff.mp (h false true rfl))
  · obtain ⟨c, hc⟩ := s.complete true () rfl
    exact Bool.noConfusion (hs false c hc false () rfl)

/-! ## Trust owed, read off the settings -/

/-! ## Duality: verification as the absence of owed trust

The verdict form of the representation theorem reads a setting's live
conditions off its three booleans; read through `Factor` instead, the same
three booleans say which conditions are live, and so which parties can be
owed there. `Setting.liveAt` is that reading, `Setting.only` the setting at
which a single party's trust is the only one live, and `OwedAt` the trust
owed whose condition is live at a setting and fails. Verification is then
exactly the absence of such owed trust (`verdictAt_iff_nothing_owed`), each
party owed exactly where its own single-condition setting fails
(`owes_iff_only_fails`), and verifying at a setting is verifying at each of
its live single-condition settings (`verdictAt_iff_each_only`) — the
representation theorem read the other way round. A verdict persists to
every setting whose live conditions it contains, once that setting is
admissible (`verdictAt_antitone`). -/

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
  s.liveAt k = true ∧ Owes S eR eX G φ k

open Classical in
/-- **A claim's profile at an instance**: the conditions it meets, read as
    the complement of the trust it owes at the bare record. A condition is
    met exactly when its party is not owed. -/
noncomputable def profileOf (S : Stratum.{u}) (eR : S.Enc R) (eX : S.Enc X)
    (G : Growth R) (φ : R → X → Prop) : Profile :=
  ⟨!decide (Owes S eR eX G φ .determination),
   !decide (Owes S eR eX G φ .certifiability),
   !decide (Owes S eR eX G φ .monotonicity)⟩

/-- **Verification is the absence of owed trust.** At every setting whose
    line's premises hold, a claim verifies exactly when it owes no party
    whose condition is live there. -/
theorem verdictAt_iff_nothing_owed (G : Growth R) (κ : R → Comm) (eR : S.Enc R)
    (eC : S.Enc Comm) (eX : S.Enc X) (s : Setting)
    (hp : Setting.Premises G κ eR eC eX s) (φ : R → X → Prop) :
    verdictAt G κ eC eX s φ ↔ ∀ k, ¬ OwedAt eR eX G s φ k := by
  rw [verdictAt_iff_live G κ eR eC eX s hp φ]
  obtain ⟨h, st, gr⟩ := s
  constructor
  · rintro ⟨hd, hg, hm⟩ k ⟨hl, ho⟩
    cases k
    · exact ho (hd hl)
    · exact ho (hg hl)
    · exact ho (hm hl)
  · intro h
    refine ⟨fun hl => ?_, fun hl => ?_, fun hl => ?_⟩
    · exact Classical.byContradiction fun hn => h .determination ⟨hl, hn⟩
    · exact Classical.byContradiction fun hn => h .certifiability ⟨hl, hn⟩
    · exact Classical.byContradiction fun hn => h .monotonicity ⟨hl, hn⟩

/-- **A party is owed exactly where its own setting fails.** At the setting
    where only `k` is live, failure is owing `k`. -/
theorem owes_iff_only_fails (G : Growth R) (κ : R → Comm) (eR : S.Enc R)
    (eC : S.Enc Comm) (eX : S.Enc X) (k : Factor)
    (hp : Setting.Premises G κ eR eC eX (Setting.only k)) (φ : R → X → Prop) :
    Owes S eR eX G φ k ↔ ¬ verdictAt G κ eC eX
        (Setting.only k) φ := by
  rw [verdictAt_iff_nothing_owed G κ eR eC eX _ hp φ]
  constructor
  · intro ho h; exact h k ⟨by cases k <;> rfl, ho⟩
  · intro h; refine Classical.byContradiction fun hn => h fun j ⟨hl, hj⟩ => ?_
    cases k <;> cases j <;> simp [Setting.only, Setting.liveAt] at hl <;> exact hn hj

/-- **Verifying at a setting is verifying at each of its live single-condition
    settings**, in verification's own terms. -/
theorem verdictAt_iff_each_only (G : Growth R) (κ : R → Comm) (eR : S.Enc R)
    (eC : S.Enc Comm) (eX : S.Enc X) (s : Setting)
    (hp : Setting.Premises G κ eR eC eX s)
    (hk : ∀ k, s.liveAt k = true →
      Setting.Premises G κ eR eC eX (Setting.only k))
    (φ : R → X → Prop) :
    verdictAt G κ eC eX s φ ↔
      ∀ k, s.liveAt k = true → verdictAt G κ eC eX (Setting.only k) φ := by
  rw [verdictAt_iff_nothing_owed G κ eR eC eX s hp φ]
  constructor
  · intro h k hl
    exact Classical.byContradiction fun hn =>
      h k ⟨hl, (owes_iff_only_fails G κ eR eC eX k (hk k hl) φ).mpr hn⟩
  · rintro h k ⟨hl, ho⟩
    exact (owes_iff_only_fails G κ eR eC eX k (hk k hl) φ).mp ho (h k hl)

/-- **Verdicts persist to settings with fewer live conditions.** If every
    condition live at `s` is live at `s'`, the premises hold at `s`, and
    `φ` verifies at `s'`, then `φ` verifies at `s`. Only `s` need be
    admissible: a verdict at `s'` meets each condition live there with no
    premise beyond the stratum's own (`Verifiable.determined`,
    `Verifiable.monotone`, and `Verifiable.certifiable`, whose closure and
    computable commitment function `s`'s premises supply, since a stratum
    live at `s` is live at `s'`), and `verdictAt_iff_live` at `s` reads
    the verdict off those conditions. -/
theorem verdictAt_antitone (G : Growth R) (κ : R → Comm) (eR : S.Enc R)
    (eC : S.Enc Comm) (eX : S.Enc X) {s s' : Setting}
    (hp : Setting.Premises G κ eR eC eX s)
    (hle : ∀ k, s.liveAt k = true → s'.liveAt k = true)
    (φ : R → X → Prop) :
    verdictAt G κ eC eX s' φ → verdictAt G κ eC eX s φ := by
  intro hv
  rw [verdictAt_iff_live G κ eR eC eX s hp φ]
  have e1 := hle .determination
  have e2 := hle .certifiability
  have e3 := hle .monotonicity
  obtain ⟨hcoh, p1, -⟩ := hp
  obtain ⟨h, st, gr⟩ := s
  obtain ⟨h', st', gr'⟩ := s'
  simp only [Setting.liveAt] at e1 e2 e3
  refine ⟨fun hh => ?_, fun hs => ?_, fun hg => ?_⟩
  · obtain rfl : h = true := hh
    obtain rfl : h' = true := e1 rfl
    cases st' <;> cases gr' <;> simp only [verdictAt] at hv <;>
      first | exact hv.determined G.refl | exact hv.determined fun _ => rfl
  · obtain rfl : st = true := hs
    obtain rfl : st' = true := e2 rfl
    obtain ⟨hS, hC, -⟩ := p1 rfl
    have hC' : S.Fn (S.prod eR eX) (S.prod eC eX)
        fun p : R × X => (κ p.1, p.2) :=
      hS.fn_pair (hS.fn_comp hC hS.fn_fst) hS.fn_snd
    cases h' <;> cases gr' <;> simp only [verdictAt] at hv
    · exact hv.certifiable hS hC' fun _ => rfl
    · exact hv.certifiable hS hC' (withCtx G).refl
    · exact (certifiable_iff_det_given_at hS eX).mp
        (hv.certifiable hS hC fun _ => rfl) |>.2
    · exact (certifiable_iff_det_given_at hS eX).mp
        (hv.certifiable hS hC G.refl) |>.2
  · obtain rfl : gr = true := hg
    obtain rfl : gr' = true := e3 rfl
    cases h' <;> cases st' <;> simp only [verdictAt] at hv
    all_goals first
      | exact hv.monotone
      | exact monotone_recorded_iff.mp hv.monotone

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

/-- **Full admissibility meets every setting's premises.** The five
    hypotheses (the stratum closed; the stratum computing the commitment
    function; equality of its values and of contexts decided; the commitment
    function cohesive along equality, which is binding) are the union of
    what the eight lines ask, cohesion along equality giving cohesion along
    every reach (`Cohesive.mono`), so with all of them in hand
    `Setting.Premises` holds at every setting at once. This is
    the form in which locality, which quantifies over every setting, asks for
    admissibility (`verdictAt_local`, `verdictVector_eq_live`). -/
theorem Setting.premises_of_full (G : Growth R) (κ : R → Comm) (eR : S.Enc R)
    (eC : S.Enc Comm) (eX : S.Enc X) (hS : S.Closed) (hC : S.Fn eR eC κ)
    (hcoh : Cohesive (discrete R) κ)
    (hEq : S.Dec (S.prod eC eC) (fun p => p.1 = p.2))
    (hEqX : S.Dec (S.prod eX eX) (fun p => p.1 = p.2)) (s : Setting) :
    Setting.Premises G κ eR eC eX s :=
  ⟨Cohesive.mono (fun _ _ h => discrete_star_iff.mp h ▸ .refl _) hcoh,
    fun _ => ⟨hS, hC, hEq⟩, fun _ _ => hEqX⟩

/-- **The model's verdict relation is local.** Read as a function of an
    arbitrary set of limitations in force, classically collapsed to its
    setting (`Setting.ofPred`), `verdictAt` holds at a set exactly when it
    holds at each one alone (`verdictAt_iff_each_only`) — once every line's
    premises hold unconditionally, since locality quantifies over every
    setting at once and not only the one in play. -/
theorem verdictAt_local (G : Growth R) (κ : R → Comm) (eR : S.Enc R)
    (eC : S.Enc Comm) (eX : S.Enc X) (hS : S.Closed) (hC : S.Fn eR eC κ)
    (hcoh : Cohesive (discrete R) κ)
    (hEq : S.Dec (S.prod eC eC) (fun p => p.1 = p.2))
    (hEqX : S.Dec (S.prod eX eX) (fun p => p.1 = p.2)) :
    Local (fun (S' : Factor → Prop) (φ : R → X → Prop) =>
      verdictAt G κ eC eX (Setting.ofPred S') φ) := by
  have hfull := Setting.premises_of_full G κ eR eC eX hS hC hcoh hEq hEqX
  intro S' φ
  show verdictAt G κ eC eX (Setting.ofPred S') φ ↔
    ∀ k, S' k → verdictAt G κ eC eX (Setting.ofPred (· = k)) φ
  rw [verdictAt_iff_each_only G κ eR eC eX (Setting.ofPred S') (hfull _)
    (fun k _ => hfull _) φ]
  refine forall_congr' fun k => ?_
  rw [← Setting.liveAt_ofPred S' k, Setting.only_eq_ofPred k]

/-- **The model is local on the admissible sets whose single-condition
    settings are admissible too** — no premise asked of any other set of
    limitations: unlike `verdictAt_local`, every setting's premises need not
    hold unconditionally. -/
theorem verdictAt_localOn (G : Growth R) (κ : R → Comm) (eR : S.Enc R)
    (eC : S.Enc Comm) (eX : S.Enc X) :
    LocalOn (fun S' : Factor → Prop =>
        Setting.Premises G κ eR eC eX (Setting.ofPred S') ∧
        ∀ k, S' k → Setting.Premises G κ eR eC eX (Setting.only k))
      (fun (S' : Factor → Prop) (φ : R → X → Prop) =>
        verdictAt G κ eC eX (Setting.ofPred S') φ) := by
  intro S' ⟨hp, hk⟩ φ
  show verdictAt G κ eC eX (Setting.ofPred S') φ ↔
    ∀ k, S' k → verdictAt G κ eC eX (Setting.ofPred (· = k)) φ
  rw [verdictAt_iff_each_only G κ eR eC eX (Setting.ofPred S') hp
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

At every fully admissible instance each claim's verdict vector is the live
pattern of its profile (`verdictVector_eq_live`), so it is local, and a
Boolean statement about the eight verdicts that holds at every live pattern
holds of every claim. At the computable stratum over the log every live
pattern is some claim's, so the verdict vectors are exactly the local
vectors (`Effective.Profiles.completeness`), and a Boolean law holds of
every claim's verdicts exactly when it follows from locality
(`Effective.Profiles.verdicts_complete`). -/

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
/-- **The representation as an equation of vectors.** At every fully
    admissible instance (the stratum closed, computing the commitment
    function and deciding equality of its values and of contexts, and the
    commitment function cohesive along equality), a claim's verdict vector
    is the live pattern of its profile: the verdict at each setting is true
    exactly when no party the claim owes is live there. This is
    `verdictAt_iff_nothing_owed` at every setting at once, with the trust
    owed read as the profile's complement (`profileOf`). Every verdict
    vector is therefore local (`localVector_iff`), and the verdicts factor
    through the trust owed. -/
theorem verdictVector_eq_live (G : Growth R) (κ : R → Comm) (eR : S.Enc R)
    (eC : S.Enc Comm)
    (eX : S.Enc X) (hS : S.Closed) (hC : S.Fn eR eC κ)
    (hcoh : Cohesive (discrete R) κ)
    (hEq : S.Dec (S.prod eC eC) (fun p => p.1 = p.2))
    (hEqX : S.Dec (S.prod eX eX) (fun p => p.1 = p.2)) (φ : R → X → Prop)
    (s : Setting) :
    decide (verdictAt G κ eC eX s φ) = s.live (profileOf S eR eX G φ) := by
  have hF : ∀ P : Factor → Prop,
      (∀ k, P k) ↔ P .determination ∧ P .certifiability ∧ P .monotonicity :=
    fun P => ⟨fun h => ⟨h _, h _, h _⟩, fun ⟨a, b, c⟩ k => by
      cases k <;> assumption⟩
  have hp := Setting.premises_of_full G κ eR eC eX hS hC hcoh hEq hEqX s
  rw [Bool.eq_iff_iff, decide_eq_true_iff,
    verdictAt_iff_nothing_owed G κ eR eC eX s hp φ, hF]
  obtain ⟨h, st, g⟩ := s
  cases h <;> cases st <;> cases g <;>
    simp [Setting.live, profileOf, OwedAt, Setting.liveAt, and_assoc]

/-- **Faithfulness: the trust owed is a sufficient statistic of
    verification, and a minimal one.** At every fully admissible instance,
    two claims receive the same verdict at all eight settings exactly when
    they owe the same trust, that is, have the same profile. Forward, each
    verdict vector is its profile's live pattern (`verdictVector_eq_live`),
    and the live pattern determines the profile, read at the three
    single-condition settings (`localVector_iff`, part (iii)); back, equal
    profiles have equal live patterns. No instance realizing every profile is
    needed: this is a fact about the map from claims to verdict vectors, not
    about its image. -/
theorem verdicts_iff_profile (G : Growth R) (κ : R → Comm) (eR : S.Enc R)
    (eC : S.Enc Comm)
    (eX : S.Enc X) (hS : S.Closed) (hC : S.Fn eR eC κ)
    (hcoh : Cohesive (discrete R) κ)
    (hEq : S.Dec (S.prod eC eC) (fun p => p.1 = p.2))
    (hEqX : S.Dec (S.prod eX eX) (fun p => p.1 = p.2)) (φ ψ : R → X → Prop) :
    (∀ s, verdictAt G κ eC eX s φ ↔ verdictAt G κ eC eX s ψ) ↔
      profileOf S eR eX G φ = profileOf S eR eX G ψ := by
  classical
  have vφ := funext (verdictVector_eq_live G κ eR eC eX hS hC hcoh hEq hEqX φ)
  have vψ := funext (verdictVector_eq_live G κ eR eC eX hS hC hcoh hEq hEqX ψ)
  refine ⟨fun h => ?_, fun h s => ?_⟩
  · refine ((localVector_iff _).2.2 _ vφ).trans
      (Eq.trans ?_ ((localVector_iff _).2.2 _ vψ).symm)
    simp only [decide_eq_decide.mpr (h _)]
  · exact decide_eq_decide.mp
      ((congrFun vφ s).trans
        ((congrArg (s.live ·) h).trans (congrFun vψ s).symm))

open Classical in
/-- **The verdict laws of an instance are its image.** At every fully
    admissible instance, a Boolean statement about a claim's eight verdicts
    holds of every claim exactly when it holds at the live pattern of every
    profile some claim has there: each verdict vector is its profile's live
    pattern (`verdictVector_eq_live`), so the vectors the claims realize are
    exactly the live patterns of the realized profiles. On one claim's
    verdicts the laws are therefore closed: they are the law of the cube
    (`localVector_iff`) restricted to the values of trust owed that the
    instance realizes, and where every profile is realized
    (`Effective.Profiles.completeness`) they are the law of the cube. -/
theorem verdict_laws_iff_image (G : Growth R) (κ : R → Comm) (eR : S.Enc R)
    (eC : S.Enc Comm) (eX : S.Enc X) (hS : S.Closed) (hC : S.Fn eR eC κ)
    (hcoh : Cohesive (discrete R) κ)
    (hEq : S.Dec (S.prod eC eC) (fun p => p.1 = p.2))
    (hEqX : S.Dec (S.prod eX eX) (fun p => p.1 = p.2))
    (f : (Setting → Bool) → Bool) :
    (∀ φ : R → X → Prop, f (fun s => decide (verdictAt G κ eC eX s φ)) = true) ↔
      ∀ p : Profile, (∃ φ : R → X → Prop, profileOf S eR eX G φ = p) →
        f (fun s => s.live p) = true := by
  have hv : ∀ φ : R → X → Prop,
      (fun s => decide (verdictAt G κ eC eX s φ)) =
        fun s => s.live (profileOf S eR eX G φ) := fun φ =>
    funext (verdictVector_eq_live G κ eR eC eX hS hC hcoh hEq hEqX φ)
  refine ⟨fun H p ⟨φ, hp⟩ => ?_, fun K φ => ?_⟩
  · rw [← hp, ← hv φ]
    exact H φ
  · rw [hv φ]
    exact K _ ⟨φ, rfl⟩

/-- **The factoring is forced.** At every fully admissible instance, any
    assignment `τ'` of owed conditions to claims that represents the
    verdicts, a claim verifying at a setting exactly when it owes nothing
    live there, is the trust owed: the verdicts, read through the setting a
    set of limitations collapses to, are such a representation, and
    locality's uniqueness (`Local.represents_unique`) makes `τ'` the failure
    at the setting where only `k` is live (admissible, by
    `Setting.premises_of_full`); `owes_iff_only_fails` reads the trust owed
    off the same setting. So the
    three conditions are the only classes whose meets give the verdicts at
    the model's settings. -/
theorem verdictAt_forced (G : Growth R) (κ : R → Comm) (eR : S.Enc R)
    (eC : S.Enc Comm) (eX : S.Enc X) (hS : S.Closed) (hC : S.Fn eR eC κ)
    (hcoh : Cohesive (discrete R) κ)
    (hEq : S.Dec (S.prod eC eC) (fun p => p.1 = p.2))
    (hEqX : S.Dec (S.prod eX eX) (fun p => p.1 = p.2))
    (τ' : (R → X → Prop) → Factor → Prop)
    (hτ : ∀ s φ, verdictAt G κ eC eX s φ ↔ ∀ k, s.liveAt k = true → ¬ τ' φ k)
    (φ : R → X → Prop) (k : Factor) :
    τ' φ k ↔ Owes S eR eX G φ k :=
  (Local.represents_unique
      (fun (S' : Factor → Prop) (φ : R → X → Prop) =>
        verdictAt G κ eC eX (Setting.ofPred S') φ) τ'
      (fun S' φ => (hτ (Setting.ofPred S') φ).trans
        ⟨fun h j hj => h j ((Setting.liveAt_ofPred S' j).mp hj),
          fun h j hj => h j ((Setting.liveAt_ofPred S' j).mpr hj)⟩) φ k).trans
    ((show ¬ verdictAt G κ eC eX (Setting.ofPred (· = k)) φ ↔
          ¬ verdictAt G κ eC eX (Setting.only k) φ by
        rw [Setting.only_eq_ofPred]).trans
      (owes_iff_only_fails G κ eR eC eX k
        (Setting.premises_of_full G κ eR eC eX hS hC hcoh hEq hEqX
          (Setting.only k)) φ).symm)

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
    recorded: at any commitment function the stratum computes and any
    reflexive reach, the growth or equality. A claim not certifiable given
    the context is not certifiable either (`certifiable_iff_det_given_at`),
    so it fails at all four settings at the stratum. -/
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
