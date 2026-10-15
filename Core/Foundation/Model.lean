/-!
# Core.Foundation.Model — the model: when is a claim enduring?

**Rank: the foundation (0).** The model reads nothing, and every rank above
it reads this one. It contributes the problem and its vocabulary: the
objects (records, growth, strata, commitments, claims, schemes), the three
conditions on a claim, and verifiability along a reach. The problem is
stated once, at its weakest, and answered by
`Core.Foundation.Characterization`; `Core.Foundation.Representation` then
reads the answer as trust owed.

A verifier holds a committed value of a record and a certificate, and decides
a claim about the record and a context the record does not carry. The claim
is **enduring**, that is, it verifies for good, when acceptance at a record's
commitment forces it at every record the record grows into.

**What the model takes as given, and what it forces.** It takes the three
parameters as given: the split (the context type `X`, what the verifier
cannot see), the reach (the growth relation, whether and how the record
changes), and the power (the stratum `S`, what the verifier can compute). It
forces one component: the split of the world into the record the verifier
holds and a context it does not, by `Certifiable.determined` and
`Verifiable.collapse`. The
other components are forced or absorbed in `Core.Given.Signature`, which
also names, once, what the characterization's sufficiency asks: the first
grant, that the commitment function is cohesive along the reach, and that
the verifier runs, the stratum being closed, computing the commitment
function and comparing its values.

* **Records** are any type `R` with a reflexive growth relation (`Growth`).
  Growth carries only reflexivity, which is all the characterization uses;
  results that need transitivity or linearity take it as a hypothesis.
* **The commitment function** is any map `C : R → Comm`; a verifier reads
  the record only through its value. A deployment holds more, a commitment
  (`Commitment`): the function with an extension check `VC` sound and
  complete for the growth. The foundation uses it only for the deployed
  verifier; `Core.Given.Deployed` places it in the model
  (`deployed_instance`).
* **The stratum** (`Stratum`) fixes what a verifier may compute: an encoding
  for each type, a class of verifier predicates, and a class of admissible
  maps. `Stratum.Closed` asks both classes to be closed under the operations
  the proofs perform. The oracle (`oracle`) is its trivial value.
* **A claim** is any predicate `φ : R → X → Prop` on a record and a context.

The three conditions are stated on the claim itself:

* `Determined φ`: its truth does not depend on the context;
* `Certifiable S eR φ`: a checker in the stratum that reads the record alone
  decides it, at every context;
* `Monotone G φ`: true at a record, it stays true at every record grown from
  it, in the same context.

`CertifiableGiven` is the second coordinate's trust-side reading: a checker
that reads the record and the context together. It is stated here so that
the three coordinates of what is owed, determination, certifiability given
the context and monotonicity, are stated together; `Profile` is a point of
that cube, and `Factor` names its three directions.

A **scheme** (`Scheme`) is a verifier's data: a certificate type with its
encoding, a verifier `V` in the stratum that reads only a committed value
and a certificate, never the record, the context or a clock, and
completeness, a certificate it accepts at every record where `φ` holds.
Completeness is a certificate's existence, never a bundled prover: a bundled
efficient prover, composed with an efficient commitment and verifier, would
itself decide the claim's record projection efficiently. Soundness is a
predicate on a scheme, along a relation `reach` on records (`Scheme.Sound`):
acceptance at a record's commitment forces `φ` at every record `reach`ed
from it, in every context. Along the growth it is enduring soundness
(`EnduringSound`), along equality snapshot soundness (`SnapshotSound`).
`Verifiable S eC C reach φ` says some scheme for `φ` is sound along `reach`.
Soundness is what makes it a condition: a complete scheme always exists, the
one that accepts everything.

## The polynomial stratum

A polynomial instance needs two things beyond the fields here. First,
certificates polynomially bounded in the record: `Certifiable` would bound the
checker's certificates, `Verifiable` the certificates completeness supplies, and
the deployed commitment its extension proofs. Without the bound the ∃-closure
of polynomial-time checkers is exactly the recursively enumerable sets, which
is the computable stratum again: by Kleene's normal form every such set is the
projection of a T-predicate, and that predicate is decidable in polynomial
time. Second, the closure lemmas for Mathlib's `Turing.TM2ComputableInPolyTime`:
its composition lemma is stated there as `proof_wanted`, and machines for
projection, pairing, and `∧` over `finEncodingPair` would be needed alongside
it. `Stratum.Enc` is universe-polymorphic because Mathlib's `FinEncoding`
lives in `Type 1`.
-/

namespace Factoring

universe u

/-- A stratum: encodings, a class `Dec` of verifier predicates, and a class `Fn` of
    admissible maps. The closure the characterization needs is `Stratum.Closed`,
    kept apart so that what holds at every stratum can be stated without it. -/
structure Stratum : Type (u + 1) where
  /-- An encoding of `α`, or `Unit`-like data where the stratum needs none. -/
  Enc : Type → Type u
  /-- The encoding of pairs. -/
  prod : ∀ {α β : Type}, Enc α → Enc β → Enc (α × β)
  /-- The verifier predicates over an encoded type. -/
  Dec : ∀ {α : Type}, Enc α → (α → Prop) → Prop
  /-- The admissible maps between encoded types. -/
  Fn : ∀ {α β : Type}, Enc α → Enc β → (α → β) → Prop

/-- The closure the characterization's certifiability leg and its converse use:
    verifier predicates are closed under reindexing along admissible maps and
    under `∧`; admissible maps are closed under composition and contain the
    projections and pairing. In categorical terms these are the parts of a
    cartesian category, with a primary doctrine over it, that the proofs use;
    identities, a terminal object and a top predicate are not asked. -/
structure Stratum.Closed (S : Stratum.{u}) : Prop where
  dec_comp : ∀ {α β : Type} {ea : S.Enc α} {eb : S.Enc β} {p : β → Prop} {f : α → β},
    S.Dec eb p → S.Fn ea eb f → S.Dec ea (fun a => p (f a))
  dec_and : ∀ {α : Type} {ea : S.Enc α} {p q : α → Prop},
    S.Dec ea p → S.Dec ea q → S.Dec ea (fun a => p a ∧ q a)
  fn_comp : ∀ {α β γ : Type} {ea : S.Enc α} {eb : S.Enc β} {ec : S.Enc γ}
    {f : α → β} {g : β → γ}, S.Fn eb ec g → S.Fn ea eb f → S.Fn ea ec (fun a => g (f a))
  fn_fst : ∀ {α β : Type} {ea : S.Enc α} {eb : S.Enc β}, S.Fn (S.prod ea eb) ea Prod.fst
  fn_snd : ∀ {α β : Type} {ea : S.Enc α} {eb : S.Enc β}, S.Fn (S.prod ea eb) eb Prod.snd
  fn_pair : ∀ {α β γ : Type} {ea : S.Enc α} {eb : S.Enc β} {ec : S.Enc γ}
    {f : α → β} {g : α → γ},
    S.Fn ea eb f → S.Fn ea ec g → S.Fn ea (S.prod eb ec) (fun a => (f a, g a))

/-- The stratum's verifier predicates are closed under `∨`. Kept apart from
    `Stratum.Closed`: `Stratum` encodes pairs but not sums, so no general
    stratum meets this from `Closed` alone (`CertifiableOr`,
    `Core.Maps.Formers`, is the record-level question this
    answers at the verifier-predicate level), and the characterization never
    needs it — only the calculus's `∨` rule does
    (`certifiableOr_of_decOr`). -/
def Stratum.DecOr (S : Stratum.{u}) : Prop :=
  ∀ {α : Type} {ea : S.Enc α} {p q : α → Prop},
    S.Dec ea p → S.Dec ea q → S.Dec ea (fun a => p a ∨ q a)

/-- The oracle stratum: every predicate is a verifier and every map admissible.
    Universe-polymorphic so it can stand at any stratum's own universe
    (`Factoring.stratAt`). -/
def oracle : Stratum.{u} where
  Enc _ := PUnit
  prod _ _ := PUnit.unit
  Dec _ _ := True
  Fn _ _ _ := True

theorem oracle_closed : oracle.Closed :=
  ⟨fun _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial, trivial, trivial,
    fun _ _ => trivial⟩

/-- `r` is reflexive: every record reaches itself. Named so that a theorem's
    reflexivity hypothesis has a head to register, instead of standing as a
    bare `∀ w, r w w`. -/
def Reflexive {R : Type} (r : R → R → Prop) : Prop := ∀ w, r w w

/-- `r` is transitive. Named for the same reason as `Reflexive`. -/
def Transitive {R : Type} (r : R → R → Prop) : Prop := ∀ a b c, r a b → r b c → r a c

/-- Records of type `R` with a reflexive growth relation: `grow w w'` says `w'`
    is a later state of `w`. -/
structure Growth (R : Type) where
  /-- The growth relation. -/
  grow : R → R → Prop
  /-- Every record is a growth of itself. -/
  refl : ∀ w, grow w w

/-- A commitment to records growing by `G`, the deployed verifier's object:
    a commitment function `C` and an extension check `VC h₀ h π`, read "`π`
    certifies that the record committed by `h` grew from the one committed
    by `h₀`", sound and complete for `G`. A verdict reads only `C`; a
    commitment meets the first grant (`Commitment.cohesive`). -/
structure Commitment {R : Type} (G : Growth R) (Comm : Type) where
  /-- The commitment function. -/
  C : R → Comm
  /-- The type of extension proofs. -/
  VCProof : Type
  /-- The extension check. -/
  VC : Comm → Comm → VCProof → Prop
  /-- An accepted extension proof forces growth. -/
  sound : ∀ w₀ w π, VC (C w₀) (C w) π → G.grow w₀ w
  /-- Every growth has an extension proof. -/
  complete : ∀ w₀ w, G.grow w₀ w → ∃ π, VC (C w₀) (C w) π

variable {R X : Type}

/-- `φ` is determined: its truth at a record does not depend on the context. -/
def Determined (φ : R → X → Prop) : Prop := ∀ w ξ ξ', φ w ξ ↔ φ w ξ'

/-- `Determined` is a genuine restriction, not vacuous: some claim fails it.
    Witness: `φ := fun _ ξ => ξ = ξ₁` for a separating pair `ξ₁ ≠ ξ₂` —
    determination at `(ξ₁, ξ₂)` would force `ξ₂ = ξ₁`, contradicting the pair.
    A record is needed to read the claim at; any one serves. -/
theorem exists_undetermined_claim (w₀ : R) (hnt : ∃ ξ ξ' : X, ξ ≠ ξ') :
    ∃ φ : R → X → Prop, ¬ Determined φ := by
  obtain ⟨ξ₁, ξ₂, hne⟩ := hnt
  refine ⟨fun _ ξ => ξ = ξ₁, fun hdet => hne ?_⟩
  exact ((hdet w₀ ξ₁ ξ₂).mp rfl).symm

/-- Why the context needs two values: a subsingleton context makes every
    claim determined. -/
theorem subsingleton_context_trivializes (hsub : ∀ ξ ξ' : X, ξ = ξ') :
    ∀ φ : R → X → Prop, Determined φ :=
  fun _ _ ξ ξ' => by rw [hsub ξ ξ']

/-- `φ` is monotone over `G`: true at a record in a context, it stays true at
    every record grown from it, in the same context. -/
def Monotone (G : Growth R) (φ : R → X → Prop) : Prop :=
  ∀ w w' ξ, φ w ξ → G.grow w w' → φ w' ξ

/-! ### The closure of growth

Growth need not be transitive. Its reflexive-transitive closure has the same
monotone claims, so a claim monotone along growth is monotone along any
chain of growth steps. -/

/-- The reflexive-transitive closure of a growth relation. -/
inductive Growth.star (G : Growth R) : R → R → Prop
  | refl (w : R) : Growth.star G w w
  | tail {w w' w'' : R} :
      Growth.star G w w' → G.grow w' w'' → Growth.star G w w''

/-- A monotone claim stays true along the closure of growth. -/
theorem mono_closure {G : Growth R} {ψ : R → X → Prop} (h : Monotone G ψ) :
    ∀ w w' ξ, ψ w ξ → G.star w w' → ψ w' ξ := by
  intro w w' ξ hψ hr
  induction hr with
  | refl => exact hψ
  | tail _ hg ih => exact h _ _ ξ ih hg

/-- The closure is transitive, with no transitivity assumed of `G` itself:
    reflexive-transitive closure is its own closure. -/
theorem star_trans {G : Growth R} {a b c : R} (h₁ : G.star a b)
    (h₂ : G.star b c) :
    G.star a c := by
  induction h₂ with
  | refl => exact h₁
  | tail _ hg ih => exact ih.tail hg

/-- `φ` is certifiable at `S`: a checker in `S`, over an encoded certificate
    type, reads the record alone and decides `φ` at every context. -/
def Certifiable (S : Stratum.{u}) (eR : S.Enc R) (φ : R → X → Prop) : Prop :=
  ∃ (W : Type) (eW : S.Enc W) (Chk : R → W → Prop),
    S.Dec (S.prod eR eW) (fun p => Chk p.1 p.2) ∧ ∀ w ξ, φ w ξ ↔ ∃ t, Chk w t

/-- `φ` is certifiable given the context at `S`: a checker in `S` reading the
    record and the context together decides `φ`. This is what is left to check
    once a witness has supplied the context, and no design enters it. -/
def CertifiableGiven (S : Stratum.{u}) (eR : S.Enc R) (eX : S.Enc X) (φ : R → X → Prop) :
    Prop :=
  Certifiable S (S.prod eR eX) (fun (p : R × X) (_ : Unit) => φ p.1 p.2)

/-! ## Records of entries

A record whose contents are entries is a list of them (`Record`). The general
results never ask that a record be a list. Those that quantify over entries
do: that an entry is present in the record (`present`), what growth may erase
(`Core.Given.Erasure`), Refutation's fact half (`Core.Maps.Exits`), and
the lift, which reads a carried commitment's presence in a record
(`Core.Maps.Image`). They read the record's entries and nothing else of
the list, and each holds over any growth of such records. -/

section Records

variable {Entry Context : Type}

/-- Records over an entry alphabet `Entry`: finite lists of entries. How a
    record grows is a separate choice (`Growth`): by appending at the log
    (`Core.Foundation.AtTheLog`), by inclusion (`inclGrowth`), or any other
    reflexive relation. -/
abbrev Record (Entry : Type) := List Entry

/-- A claim about a record of entries, in a context. -/
abbrev Claim (Entry Context : Type) := Record Entry → Context → Prop

/-- The claim that the entry `e` is present in the record. -/
def present (Context : Type) (e : Entry) : Claim Entry Context := fun w _ => e ∈ w

/-- A presence claim reads only the record. -/
theorem present_determined (e : Entry) : Determined (present Context e) :=
  fun _ _ _ => Iff.rfl

end Records

/-- A scheme for `φ` at `S`, over the commitment function `C`: a certificate
    type and its encoding, a verifier in `S` reading a committed value and a
    certificate, and completeness, stated as a certificate's existence, never as
    a bundled prover. Soundness is a separate predicate, `Scheme.Sound`. -/
structure Scheme (S : Stratum.{u}) {Comm : Type} (eC : S.Enc Comm) (C : R → Comm)
    (φ : R → X → Prop) where
  /-- The certificate type. -/
  Proof : Type
  /-- The certificates' encoding. -/
  eP : S.Enc Proof
  /-- The verifier: it reads a committed value and a certificate. -/
  V : Comm → Proof → Prop
  /-- The verifier is a verifier predicate of `S`. -/
  dec : S.Dec (S.prod eC eP) (fun p => V p.1 p.2)
  /-- An accepted certificate exists at every record where `φ` holds. -/
  complete : ∀ w ξ, φ w ξ → ∃ c, V (C w) c

section Soundness

variable {S : Stratum.{u}} {Comm : Type} {eC : S.Enc Comm} {C : R → Comm} {φ : R → X → Prop}

/-- The scheme is sound along `reach`: accepting at a record's commitment
    forces `φ` at every record `reach`ed from it, in every context. -/
def Scheme.Sound (s : Scheme S eC C φ) (reach : R → R → Prop) : Prop :=
  ∀ w c, s.V (C w) c → ∀ w' ξ, reach w w' → φ w' ξ

/-- Enduring soundness: soundness along the growth. The paper writes it ⊢⁺. -/
abbrev EnduringSound (G : Growth R) (s : Scheme S eC C φ) : Prop := s.Sound G.grow

/-- Snapshot soundness: soundness along equality, at the committed record
    alone. The paper writes it ⊢. -/
abbrev SnapshotSound (s : Scheme S eC C φ) : Prop := s.Sound Eq

end Soundness

/-- `φ` is verifiable at `S` over the commitment function `C`, along `reach`:
    some scheme for `φ` in `S` is sound along `reach`. Along the growth this is
    enduring verification; along equality, snapshot verification. -/
def Verifiable (S : Stratum.{u}) {Comm : Type} (eC : S.Enc Comm) (C : R → Comm)
    (reach : R → R → Prop) (φ : R → X → Prop) : Prop :=
  ∃ s : Scheme S eC C φ, s.Sound reach

/-! ## The three conditions as one index -/

/-- The three conditions, as the directions in which verification fails and
    in which trust is owed. -/
inductive Factor where
  /-- Determination. Its failure owes a **witness**, who supplies the
      context the record does not carry. -/
  | determination
  /-- Certifiability. Its failure owes a **voucher**, who stands for a check
      the stratum cannot run. -/
  | certifiability
  /-- Monotonicity. Its failure owes a **watcher**, who re-checks the claim
      as the record grows. -/
  | monotonicity
  deriving DecidableEq, Repr

/-- A profile: a point of the cube of what a claim is, over determination,
    certifiability given the context and monotonicity. It records the
    conditions met, so it is the complement of the trust owed (`Owes`): a
    claim owes exactly where its profile is false. Its eight members are
    unconstrained. -/
structure Profile where
  /-- Determined. -/
  det : Bool
  /-- Certifiable given the context. -/
  given : Bool
  /-- Monotone. -/
  mono : Bool
  deriving DecidableEq

/-- The full profile: every condition holds, nothing owed. -/
abbrev Profile.full : Profile := ⟨true, true, true⟩

/-- The profile of a conjunction or a disjunction: the coordinatewise meet. -/
def Profile.meet (a b : Profile) : Profile := ⟨a.det && b.det, a.given && b.given, a.mono && b.mono⟩

/-- The profile of a negation: determination survives, the other two are lost. -/
def Profile.neg (a : Profile) : Profile := ⟨a.det, false, false⟩

/-- The coordinatewise order: every condition `a` holds, `b` holds. -/
def Profile.le (a b : Profile) : Prop :=
  (a.det = true → b.det = true) ∧ (a.given = true → b.given = true) ∧
    (a.mono = true → b.mono = true)

end Factoring

/-! ## An instance

At a two-valued context and any record type, determination is a genuine
restriction. -/

/-- Some claim over a two-valued context is not determined: the claim that
    the context is `true`. -/
example {Entry : Type} : ∃ φ : Factoring.Claim Entry Bool, ¬ Factoring.Determined φ :=
  Factoring.exists_undetermined_claim [] ⟨true, false, by decide⟩
