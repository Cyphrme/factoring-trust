/-!
# Factoring — the model stated once, and the characterization proved once

The model has three parts: records that grow, a context the records do not
carry, and a verifier of bounded power. This module states each part once, at
its weakest, and proves the characterization and its snapshot leg once over
them. Every other form in the development is an instance. Of the records:
the append-only log (growth by prefix, `prefixGrowth`), the flagship; and the
fact base (growth by inclusion, `inclGrowth`), of which an artifact's
evidence record is one, the second instance (`Docimastic`). Of the stratum:
the oracle and the computable one.

* **Records** are any type `R` with a reflexive growth relation (`Growth`).
  Reflexivity is the only property of growth the proofs use.
* **The commitment** (`Commitment`) is a function `C : R → Comm` with an
  extension proof `VC` that is sound and complete for that growth. The
  enduring leg never asks it to be injective; the snapshot leg asks exactly
  that (`snapshot`).
* **The stratum** (`Stratum`) fixes what a verifier may compute: an
  encoding for each type, a class of verifier predicates, and a class of
  admissible maps. `Stratum.Closed` asks both classes to be closed under the
  operations the proofs perform.
* **A claim** is any predicate `φ : R → X → Prop` on a record and a context.

The three conditions are stated on the claim itself:

* `Determined φ`: its truth does not depend on the context;
* `Certifiable S eR φ`: a checker in the stratum that reads the record alone
  decides it, at every context;
* `Monotone G φ`: true at a record, it stays true at every record grown from
  it, in the same context.

A **scheme** (`Scheme`) is a verifier's data: a certificate type with its
encoding, a verifier `V` in the stratum that reads only a committed value
and a certificate, never the record, the context or a clock, and
completeness, a certificate it accepts at every record where `φ` holds.
Soundness is a predicate on a scheme, along a relation `reach` on records
(`Scheme.Sound`): acceptance at a record's commitment forces `φ` at every
record `reach`ed from it, in every context. Along the growth it is enduring
soundness (`EnduringSound`), along equality snapshot soundness
(`SnapshotSound`). `Verifiable S eC C reach φ` says some scheme for `φ` is
sound along `reach`. Soundness is what makes it a condition: a complete
scheme always exists, the one that accepts everything.

## The results

* `Certifiable.determined`: a checker reads only the record, so any claim it
  decides is determined. This is why determination is a gate: no claim is
  certifiable and undetermined.
* `characterization`: `φ` has an enduring scheme in the stratum iff it is
  certifiable and monotone.
* `snapshot`: `φ` has a snapshot scheme in the stratum iff it is certifiable,
  for an injective commitment whose equality the stratum decides. Growth never
  enters.
* `certifiable_iff`: certifiability is determination together with a checker
  for the record-only projection. It is the one place a witness context is
  needed, and it is the bridge to the form the list model states.
* `unique_fibred`: the three conditions are forced. Any factoring of
  verification into a condition on the claim, a condition on the stratum asked
  only of claims meeting the first, and a condition on growth, each vacuous
  where its part is trivial, has exactly these three factors.

## The polynomial stratum

A polynomial instance needs two things beyond the fields here. First,
certificates polynomially bounded in the record: `Certifiable` would bound the
checker's witnesses, `Verifiable` the certificates completeness supplies, and
the commitment the reflexive extension proof. Without the bound the ∃-closure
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
    admissible maps. The closure the trichotomy needs is `Stratum.Closed`, kept
    apart so that what holds at every stratum can be stated without it. -/
structure Stratum : Type (u + 1) where
  /-- An encoding of `α`, or `Unit`-like data where the stratum needs none. -/
  Enc : Type → Type u
  /-- The encoding of pairs. -/
  prod : ∀ {α β : Type}, Enc α → Enc β → Enc (α × β)
  /-- The verifier predicates over an encoded type. -/
  Dec : ∀ {α : Type}, Enc α → (α → Prop) → Prop
  /-- The admissible maps between encoded types. -/
  Fn : ∀ {α β : Type}, Enc α → Enc β → (α → β) → Prop

/-- The closure the trichotomy's certifiability and reverse legs use: verifier
    predicates are closed under reindexing along admissible maps and under `∧`;
    admissible maps are closed under composition and contain the projections and
    pairing. In categorical terms these are the parts of a cartesian category,
    with a primary doctrine over it, that the proofs use; identities, a terminal
    object and a top predicate are not asked. -/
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

/-- The oracle stratum: every predicate is a verifier and every map admissible. -/
def oracle : Stratum.{0} where
  Enc _ := Unit
  prod _ _ := ()
  Dec _ _ := True
  Fn _ _ _ := True

theorem oracle_closed : oracle.Closed :=
  ⟨fun _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial, trivial, trivial,
    fun _ _ => trivial⟩

/-- Records of type `R` with a reflexive growth relation: `grow w w'` says `w'`
    is a later state of `w`. -/
structure Growth (R : Type) where
  /-- The growth relation. -/
  grow : R → R → Prop
  /-- Every record is a growth of itself. -/
  refl : ∀ w, grow w w

/-- A commitment to records growing by `G`: a commitment function `C` and an
    extension proof `VC h₀ h π`, read "`π` certifies that the record committed
    by `h` grew from the one committed by `h₀`", sound and complete for `G`. -/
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

/-- `φ` is monotone over `G`: true at a record in a context, it stays true at
    every record grown from it, in the same context. -/
def Monotone (G : Growth R) (φ : R → X → Prop) : Prop :=
  ∀ w w' ξ, φ w ξ → G.grow w w' → φ w' ξ

/-- `φ` is certifiable at `S`: a checker in `S`, over an encoded witness type,
    reads the record alone and decides `φ` at every context. -/
def Certifiable (S : Stratum.{u}) (eR : S.Enc R) (φ : R → X → Prop) : Prop :=
  ∃ (W : Type) (eW : S.Enc W) (Chk : R → W → Prop),
    S.Dec (S.prod eR eW) (fun p => Chk p.1 p.2) ∧ ∀ w ξ, φ w ξ ↔ ∃ t, Chk w t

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

/-- The scheme is image-sound: a certificate it accepts at any committed value,
    not only at a commitment the verifier has seen made, names a record with that
    commitment at which `φ` holds, in every context. -/
def Scheme.ImageSound (s : Scheme S eC C φ) : Prop :=
  ∀ h c, s.V h c → ∃ w, C w = h ∧ ∀ ξ, φ w ξ

/-- Enduring soundness: soundness along the growth. It is the fold calculus's
    judgment ⊢⁺. -/
abbrev EnduringSound (G : Growth R) (s : Scheme S eC C φ) : Prop := s.Sound G.grow

/-- Snapshot soundness: soundness along equality, at the committed record
    alone. It is the fold calculus's judgment ⊢. -/
abbrev SnapshotSound (s : Scheme S eC C φ) : Prop := s.Sound Eq

end Soundness

/-- `φ` is verifiable at `S` over the commitment function `C`, along `reach`:
    some scheme for `φ` in `S` is sound along `reach`. Along the growth this is
    enduring verification; along equality, snapshot verification. -/
def Verifiable (S : Stratum.{u}) {Comm : Type} (eC : S.Enc Comm) (C : R → Comm)
    (reach : R → R → Prop) (φ : R → X → Prop) : Prop :=
  ∃ s : Scheme S eC C φ, s.Sound reach

variable {S : Stratum.{u}} {φ : R → X → Prop}

/-- **The gate.** A checker reads only the record, so a claim it decides is
    determined: no claim is certifiable and undetermined. -/
theorem Certifiable.determined {eR : S.Enc R} (h : Certifiable S eR φ) : Determined φ := by
  obtain ⟨_, _, _, _, h⟩ := h
  exact fun w ξ ξ' => (h w ξ).trans (h w ξ').symm

/-- A verifiable claim is determined, at every stratum and with no closure,
    whenever `reach` is reflexive: completeness at one context and soundness at
    the same record give the claim at every other. -/
theorem Verifiable.determined {Comm : Type} {eC : S.Enc Comm} {C : R → Comm}
    {reach : R → R → Prop} (hrefl : ∀ w, reach w w) (h : Verifiable S eC C reach φ) :
    Determined φ := by
  obtain ⟨⟨_, _, V, _, hcomp⟩, hsound⟩ := h
  intro w ξ ξ'
  exact ⟨fun hφ => let ⟨c, hc⟩ := hcomp w ξ hφ; hsound w c hc w ξ' (hrefl w),
    fun hφ => let ⟨c, hc⟩ := hcomp w ξ' hφ; hsound w c hc w ξ (hrefl w)⟩

/-- A claim verifiable along the growth is monotone, at every stratum and with
    no closure: completeness at `w`, then soundness at the grown record. -/
theorem Verifiable.monotone {Comm : Type} {eC : S.Enc Comm} {C : R → Comm}
    {G : Growth R} (h : Verifiable S eC C G.grow φ) : Monotone G φ := by
  obtain ⟨⟨_, _, V, _, hcomp⟩, hsound⟩ := h
  intro w w' ξ hφ hg
  obtain ⟨c, hc⟩ := hcomp w ξ hφ
  exact hsound w c hc w' ξ hg

/-- A verifiable claim is certifiable at a closed stratum whose maps admit the
    commitment function: the checker is the verifier read at the record's
    commitment, `Chk w t := V (C w) t`. -/
theorem Verifiable.certifiable (hS : S.Closed) {Comm : Type} {eR : S.Enc R}
    {eC : S.Enc Comm} {C : R → Comm} (hC : S.Fn eR eC C) {reach : R → R → Prop}
    (hrefl : ∀ w, reach w w) (h : Verifiable S eC C reach φ) : Certifiable S eR φ := by
  obtain ⟨⟨P, eP, V, hV, hcomp⟩, hsound⟩ := h
  exact ⟨P, eP, fun w t => V (C w) t,
    hS.dec_comp hV (hS.fn_pair (hS.fn_comp hC hS.fn_fst) hS.fn_snd),
    fun w ξ => ⟨hcomp w ξ, fun ⟨t, ht⟩ => hsound w t ht w ξ (hrefl w)⟩⟩

/-! ## The two verifiers the reverse legs build -/

section Verifiers

variable {Comm W : Type}

/-- The enduring verifier: the certificate is an anchor record `w₀`, a checker
    witness for `w₀`, and an extension proof from `w₀`'s commitment to the one
    presented. -/
def enduringVerifier {G : Growth R} (Γ : Commitment G Comm) (Chk : R → W → Prop) :
    Comm → R × W × Γ.VCProof → Prop :=
  fun h c => Chk c.1 c.2.1 ∧ Γ.VC (Γ.C c.1) h c.2.2

/-- The enduring verifier is sound along the growth for a monotone claim its
    checker decides. Monotonicity is applied twice, along the anchor's growth
    and then along the presented record's, so growth is never composed and
    need not be transitive. -/
theorem enduringVerifier_sound {G : Growth R} (Γ : Commitment G Comm) {Chk : R → W → Prop}
    (hChk : ∀ w ξ, φ w ξ ↔ ∃ t, Chk w t) (hm : Monotone G φ) :
    ∀ w c, enduringVerifier Γ Chk (Γ.C w) c → ∀ w' ξ, G.grow w w' → φ w' ξ :=
  fun w c ⟨ht, hπ⟩ w' ξ hg =>
    hm w w' ξ (hm c.1 w ξ ((hChk c.1 ξ).mpr ⟨c.2.1, ht⟩) (Γ.sound c.1 w c.2.2 hπ)) hg

/-- The snapshot verifier: the certificate is the record itself and a checker
    witness, and the verifier recomputes the record's commitment. -/
def snapshotVerifier (C : R → Comm) (Chk : R → W → Prop) : Comm → R × W → Prop :=
  fun h c => C c.1 = h ∧ Chk c.1 c.2

/-- The snapshot verifier is sound at the committed record for a claim its
    checker decides, when the commitment is injective. -/
theorem snapshotVerifier_sound {C : R → Comm} (hbind : ∀ w w', C w = C w' → w = w')
    {Chk : R → W → Prop} (hChk : ∀ w ξ, φ w ξ ↔ ∃ t, Chk w t) :
    ∀ w c, snapshotVerifier C Chk (C w) c → ∀ w' ξ, w = w' → φ w' ξ := by
  rintro w c ⟨hw, ht⟩ w' ξ rfl
  rw [← hbind _ _ hw]
  exact (hChk c.1 ξ).mpr ⟨c.2, ht⟩

end Verifiers

/-! ## The characterization and the snapshot leg -/

/-- **The characterization.** Over records growing by `G`, a commitment whose
    function is admissible in a closed stratum `S` and whose extension check is
    a verifier predicate there, a claim has an enduring scheme in `S` iff it is
    certifiable in `S` and monotone over `G`. Determination is not a separate
    condition: certifiability entails it (`Certifiable.determined`). -/
theorem characterization (hS : S.Closed) {G : Growth R} {Comm : Type} {eR : S.Enc R}
    {eC : S.Enc Comm} (Γ : Commitment G Comm) (eπ : S.Enc Γ.VCProof)
    (hC : S.Fn eR eC Γ.C)
    (hVC : S.Dec (S.prod eC (S.prod eC eπ)) (fun p => Γ.VC p.1 p.2.1 p.2.2))
    (φ : R → X → Prop) :
    Verifiable S eC Γ.C G.grow φ ↔ Certifiable S eR φ ∧ Monotone G φ := by
  refine ⟨fun h => ⟨h.certifiable hS hC G.refl, h.monotone⟩, ?_⟩
  rintro ⟨⟨W, eW, Chk, hChk, hφ⟩, hm⟩
  refine ⟨⟨R × W × Γ.VCProof, S.prod eR (S.prod eW eπ), enduringVerifier Γ Chk, ?_,
    fun w ξ h => ?_⟩, enduringVerifier_sound Γ hφ hm⟩
  · -- `Chk` along `p ↦ (p.2.1, p.2.2.1)`, `VC` along `p ↦ (C p.2.1, p.1, p.2.2.2)`,
    -- joined by `∧`.
    exact hS.dec_and
      (hS.dec_comp (f := fun p : Comm × (R × W × Γ.VCProof) => (p.2.1, p.2.2.1))
        hChk (hS.fn_pair (hS.fn_comp hS.fn_fst hS.fn_snd)
          (hS.fn_comp hS.fn_fst (hS.fn_comp hS.fn_snd hS.fn_snd))))
      (hS.dec_comp
        (f := fun p : Comm × (R × W × Γ.VCProof) => (Γ.C p.2.1, p.1, p.2.2.2))
        hVC (hS.fn_pair (hS.fn_comp hC (hS.fn_comp hS.fn_fst hS.fn_snd))
          (hS.fn_pair hS.fn_fst (hS.fn_comp hS.fn_snd (hS.fn_comp hS.fn_snd hS.fn_snd)))))
  · obtain ⟨t, ht⟩ := (hφ w ξ).mp h
    obtain ⟨π, hπ⟩ := Γ.complete w w (G.refl w)
    exact ⟨(w, t, π), ht, hπ⟩

/-- **The snapshot leg.** For an injective commitment function admissible in a
    closed stratum `S` whose equality on commitments `S` decides, a claim has a
    snapshot scheme in `S` iff it is certifiable in `S`. No growth relation
    appears. -/
theorem snapshot (hS : S.Closed) {Comm : Type} {eR : S.Enc R} {eC : S.Enc Comm}
    (C : R → Comm) (hbind : ∀ w w', C w = C w' → w = w') (hC : S.Fn eR eC C)
    (hEq : S.Dec (S.prod eC eC) (fun p => p.1 = p.2)) (φ : R → X → Prop) :
    Verifiable S eC C Eq φ ↔ Certifiable S eR φ := by
  refine ⟨fun h => h.certifiable hS hC (fun _ => rfl), ?_⟩
  rintro ⟨W, eW, Chk, hChk, hφ⟩
  refine ⟨⟨R × W, S.prod eR eW, snapshotVerifier C Chk, ?_, fun w ξ h => ?_⟩,
    snapshotVerifier_sound hbind hφ⟩
  · exact hS.dec_and
      (hS.dec_comp (f := fun p : Comm × (R × W) => (C p.2.1, p.1)) hEq
        (hS.fn_pair (hS.fn_comp hC (hS.fn_comp hS.fn_fst hS.fn_snd)) hS.fn_fst))
      (hS.dec_comp (f := fun p : Comm × (R × W) => p.2) hChk hS.fn_snd)
  · obtain ⟨t, ht⟩ := (hφ w ξ).mp h
    exact ⟨(w, t), rfl, ht⟩

/-- **Certifiability factors** into determination and a checker for the
    record-only projection, the claim read at any one context. This is the only
    place a witness context is needed. -/
theorem certifiable_iff [Nonempty X] {eR : S.Enc R} (φ : R → X → Prop) :
    Certifiable S eR φ ↔
      Determined φ ∧ Certifiable S eR (fun w (_ : Unit) => φ w Classical.ofNonempty) := by
  refine ⟨fun h => ⟨h.determined, ?_⟩, ?_⟩
  · obtain ⟨W, eW, Chk, hChk, hφ⟩ := h
    exact ⟨W, eW, Chk, hChk, fun w _ => hφ w _⟩
  · rintro ⟨hd, W, eW, Chk, hChk, hφ⟩
    exact ⟨W, eW, Chk, hChk, fun w ξ => (hd w ξ _).trans (hφ w ())⟩

/-- **At the oracle, certifiability is determination.** Every predicate is a
    verifier there, so a determined claim is decided by the checker whose
    certificate is a context at which the claim holds: determination carries
    the claim from that context to every other. No witness context is assumed,
    and no case is split on whether one exists. -/
theorem oracle_certifiable_iff (φ : R → X → Prop) :
    Certifiable oracle () φ ↔ Determined φ :=
  ⟨Certifiable.determined, fun hd => ⟨X, (), φ, trivial,
    fun w ξ => ⟨fun h => ⟨ξ, h⟩, fun ⟨ξ', h⟩ => (hd w ξ' ξ).mp h⟩⟩⟩

/-! ## The factoring is forced

Verification has four marginals, indexed by the stratum's power (the oracle,
where every predicate is a verifier, or a bounded stratum) and by growth (none,
the snapshot, or the record's growth): snapshot at the oracle is determination
(`snapshot` with `certifiable_iff`, every projection certifiable at the oracle);
snapshot at the stratum adds certifiability; enduring at the oracle adds
monotonicity (`characterization`). `unique_fibred` shows those marginals force the
factors: a factoring into a condition `A` on the claim, a condition `B` on the
stratum asked only of claims meeting `A` and vacuous at the oracle, and a
condition `C` on growth vacuous with no growth, has `A` determination, `B`
certifiability, and `C` monotonicity on the determined claims. The three
conditions are the successive marginals of one chain, and no other factoring
by parts exists. -/

/-- **The factoring is unique.** Given verification `V s g` indexed by power
    (`s`, false at the oracle) and growth (`g`, false for the snapshot) whose
    three marginals are determination, determination and certifiability, and
    determination and monotonicity, any factoring `V s g φ ↔ ∃ a : A φ, B s φ a ∧ C g φ`
    with `B` vacuous at the oracle and `C` vacuous for the snapshot has
    `A = Det`, `B true = Cert`, and `C true = Mono` on determined claims. -/
theorem unique_fibred {Claim : Type} (Det Cert Mono : Claim → Prop)
    (V : Bool → Bool → Claim → Prop)
    (m_oo : ∀ φ, V false false φ ↔ Det φ)
    (m_co : ∀ φ, V true false φ ↔ Det φ ∧ Cert φ)
    (m_oe : ∀ φ, V false true φ ↔ Det φ ∧ Mono φ)
    (A : Claim → Prop) (B : Bool → ∀ φ, A φ → Prop) (C : Bool → Claim → Prop)
    (hfac : ∀ s g φ, V s g φ ↔ ∃ a : A φ, B s φ a ∧ C g φ)
    (hB : ∀ φ a, B false φ a) (hC : ∀ φ, C false φ) :
    (∀ φ, A φ ↔ Det φ) ∧ (∀ φ (a : A φ), B true φ a ↔ Cert φ) ∧
      (∀ φ, Det φ → (C true φ ↔ Mono φ)) := by
  have hA : ∀ φ, A φ ↔ Det φ := fun φ => by
    rw [← m_oo, hfac]; exact ⟨fun h => ⟨h, hB φ h, hC φ⟩, fun ⟨h, _⟩ => h⟩
  refine ⟨hA, fun φ a => ?_, fun φ hd => ?_⟩
  · have := (hfac true false φ).symm.trans (m_co φ)
    exact ⟨fun hb => (this.mp ⟨a, hb, hC φ⟩).2,
      fun hc => let ⟨_, hb, _⟩ := this.mpr ⟨(hA φ).mp a, hc⟩; hb⟩
  · have := (hfac false true φ).symm.trans (m_oe φ)
    exact ⟨fun hc => (this.mp ⟨(hA φ).mpr hd, hB φ _, hc⟩).2,
      fun hm => (this.mpr ⟨hd, hm⟩).2.2⟩

end Factoring
