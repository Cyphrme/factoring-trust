import Core.Foundation.Model

/-!
# Part 1, the answer: the characterization

Over a commitment function cohesive along the growth, at a closed stratum
that computes the function and compares its values, a claim is enduring
exactly when it is certifiable from the record and monotone. The module
proves the parts in the order the dependencies run.

1. **Determination from the record** (`Certifiable.determined`): a checker
   reads only the record, so a claim it decides is determined. This is the
   one place it is stated; it holds at every stratum, with no closure and no
   commitment.
2. **The collapse** (`Verifiable.collapse`): a verifiable claim is its own
   verifier's acceptance read at the records, and that acceptance carries the
   claim along every reach. No closure is used. Its three readings are the
   legs, the necessity direction of the characterization: determined and
   monotone at every stratum (`Verifiable.determined`, `Verifiable.monotone`),
   certifiable where the stratum is closed and computes the commitment
   function (`Verifiable.certifiable`). Neither grant enters them.
3. **Write-once** (`writeOnce_iff`), the base case: at the identity
   commitment function, a check made once, when the record is admitted,
   keeps the claim at every later record exactly when the claim is
   certifiable and monotone. It holds at every stratum, with no closure.
4. **The pullback** (`verifiable_iff_pullback`): over any commitment
   function and along any growth, a claim verifies exactly when it is
   monotone and is read off the committed value by a claim certifiable from
   the commitment alone. Its verifier (`verifiable_of_pullback`) is the
   certifiable claim's own checker; no closure and no extension check enters.
5. **Cohesion** (`Cohesive`): a monotone claim loses nothing by being read
   off the committed value exactly when records the function identifies are
   joined by the closure of growth. This is the first grant. At the oracle it
   is exactly what the verdict asks (`oracle_cohesive_iff`), and at the
   discrete growth it is binding (`cohesive_discrete_iff_binding`).
6. **The characterization** is Write-once read through the pullback: the
   record's checker gives a checker on committed values, which accepts a
   value with a record carrying it, and cohesion with monotonicity carries
   the claim to every record sharing that value. The stratum runs that
   checker because it computes the function and compares its values. The
   theorem is `verifiable_iff_certifiable_monotone`; its
   three-condition form, `characterization_cohesive`, reads certifiability
   as determination and certifiability given the context
   (`certifiable_iff_det_given_at`). Its snapshot leg (`snapshot`) is the
   characterization at the discrete growth, where a record grows only into
   itself, over a binding function.

Around them: certifiability at the oracle as determination
(`oracle_certifiable_iff`), and the uniqueness of the factoring
(`unique_fibred`).

## The deployed verifier

A deployment holds a commitment (`Commitment`): a commitment function with
an extension check exact for the growth. It runs the anchor construction
(`enduringVerifier`), whose certificate is an anchor record, a checker's
witness there and an extension proof to the present commitment, so the
claim may be checked at an earlier record than the present one: what the
extension check adds is incrementality. Over a commitment
the characterization is `characterization`, with the stratum deciding the
extension check where the pullback verifier compares values. A commitment is
cohesive (`Commitment.cohesive`), and part 2 places the object in the model
(`Core.Given.Deployed`'s `deployed_instance`). The anchor
construction is named at the oracle at the end (`enduringScheme`); at
equality, over a binding commitment function (`eqCommitment`), it is the
snapshot construction.

## The limits

* **Without binding** (`verifiable_iff_pullback`): the pullback holds over
  any commitment function; at the discrete growth it is the snapshot leg
  read at the function's image. Binding only makes the pullback the record
  itself (`snapshot`).
* **A failure of cohesion is checkable**
  (`noncohesive_pair_of_failure`): when the pullback verifier accepts and
  the claim fails along growth, the certificate and the present record are a
  pair the function identifies that the closure of growth does not join; at
  a log this is an ordinary collision.
* **Without the extension check's own soundness**
  (`enduringVerifier_sound_or_ungrown`, `Core.Given.Deployed`'s
  `certifiedGrowth` and `certifiedCommitment`): the deployed verifier's
  characterization still applies, verbatim, over the relation the check
  actually certifies, which contains the true growth
  (`grow_le_certifiedGrowth`); a forged extension costs only monotonicity
  read over that larger relation (`monotone_of_certifiedGrowth`).

## What the characterization means

The enduring claims are the determined claims that are open in the topology
of growth on the space of records, and whose record part the stratum
recognizes. In general the monotone claims are the up-sets of growth. At the
log a claim is monotone exactly when each of its context slices is
co-safety, affirmed at a finite good prefix and never retracted (`happened`,
`happened_monotone`).
A claim that is not monotone owes a watcher. At the log: absence,
which is a safety claim, and the tip, which is a co-safety claim (the record
has passed through `w₀`) cut by a safety one (nothing more has come)
(`Core.Foundation.AtTheLog`). The topological reading is Smyth's and
Abramsky's, with Vickers's logic of finite observations; "open" is said of
the record and the context only, never of the stratum.

A cohesive commitment function identifies only records the closure of
growth joins both ways: for a preorder, which both instances are, records
that grow into each other. Part 2 gives the form a commitment with an exact
check takes (`commitment_iff_ker_nbhd`).
-/

namespace Factoring

universe u

variable {R X : Type} {S : Stratum.{u}} {φ : R → X → Prop}

/-! ## A certifiable claim is determined -/

/-- **A claim certifiable from the record is determined.** A checker reads
    only the record, so a claim it decides is determined: no claim is
    certifiable and undetermined. -/
theorem Certifiable.determined {eR : S.Enc R} (h : Certifiable S eR φ) : Determined φ := by
  obtain ⟨_, _, _, _, h⟩ := h
  exact fun w ξ ξ' => (h w ξ).trans (h w ξ').symm

/-! ## The collapse and its readings -/

/-- **The collapse.** A verifiable claim is, at every record, its verifier's
    acceptance at that record's commitment, and it is carried along every reach
    from a record where it holds. Completeness gives one direction, soundness
    at the same record the other, so `reach` need only be reflexive. No
    closure is used. -/
theorem Verifiable.collapse {Comm : Type} {eC : S.Enc Comm} {C : R → Comm}
    {reach : R → R → Prop} (hrefl : Reflexive reach) (h : Verifiable S eC C reach φ) :
    ∃ s : Scheme S eC C φ, (∀ w ξ, φ w ξ ↔ ∃ c, s.V (C w) c) ∧
      ∀ w w' ξ, φ w ξ → reach w w' → φ w' ξ := by
  obtain ⟨s, hs⟩ := h
  exact ⟨s, fun w ξ => ⟨s.complete w ξ, fun ⟨c, hc⟩ => hs w c hc w ξ (hrefl w)⟩,
    fun w w' ξ hφ hr => let ⟨c, hc⟩ := s.complete w ξ hφ; hs w c hc w' ξ hr⟩

/-- A verifiable claim is determined, at every stratum and with no closure,
    whenever `reach` is reflexive: it is its verifier's acceptance at the
    record's commitment, which no context enters (`Verifiable.collapse`). -/
theorem Verifiable.determined {Comm : Type} {eC : S.Enc Comm} {C : R → Comm}
    {reach : R → R → Prop} (hrefl : Reflexive reach) (h : Verifiable S eC C reach φ) :
    Determined φ := by
  obtain ⟨_, hA, -⟩ := h.collapse hrefl
  exact fun w ξ ξ' => (hA w ξ).trans (hA w ξ').symm

/-- A claim verifiable along the growth is monotone, at every stratum and with
    no closure: the collapse carries it along the growth. -/
theorem Verifiable.monotone {Comm : Type} {eC : S.Enc Comm} {C : R → Comm}
    {G : Growth R} (h : Verifiable S eC C G.grow φ) : Monotone G φ := by
  obtain ⟨_, -, hr⟩ := h.collapse G.refl
  exact hr

/-- A verifiable claim is certifiable at a closed stratum whose maps admit the
    commitment function: the checker is the verifier read at the record's
    commitment, `Chk w t := V (C w) t`, which decides the claim by the
    collapse. -/
theorem Verifiable.certifiable (hS : S.Closed) {Comm : Type} {eR : S.Enc R}
    {eC : S.Enc Comm} {C : R → Comm} (hC : S.Fn eR eC C) {reach : R → R → Prop}
    (hrefl : Reflexive reach) (h : Verifiable S eC C reach φ) : Certifiable S eR φ := by
  obtain ⟨s, hA, -⟩ := h.collapse hrefl
  exact ⟨s.Proof, s.eP, fun w t => s.V (C w) t,
    hS.dec_comp s.dec (hS.fn_pair (hS.fn_comp hC hS.fn_fst) hS.fn_snd), hA⟩

/-! ## Write-once, the base case

Read an admission check as a verifier that holds the record itself: a
checker at a stratum that reads the record being written and a certificate
its proposer supplies. The law has two clauses, over the record's growth `G`
and any stratum, with no closure:

* left unchecked, a claim that holds is kept at every later record, in every
  context, exactly when it is monotone over `G` (`Monotone` itself);
* checked once, when the record is admitted, by a check that reads only the
  record and refuses no record where the claim holds, the claim is kept at
  every later record exactly when it is also certifiable at the stratum
  (`writeOnce_iff`): `Verifiable` at the identity commitment, which needs no
  admissibility hypothesis.
-/

/-! ## The anchor construction, the deployed verifier -/

section Verifier

variable {Comm W : Type}

/-- The enduring verifier, which a deployment runs over a commitment: the
    certificate is an anchor record `w₀`, a checker witness for `w₀`, and an
    extension proof from `w₀`'s commitment to the one presented. -/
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

/-- **The same soundness, without assuming the extension check is sound.**
    `enduringVerifier_sound` read contrapositively, with `Γ.sound` replaced by
    an explicit disjunct: given a checker's certificate at an anchor and *any*
    accepted extension proof from the anchor's commitment to a presented
    record `w` — `VC` here is not assumed sound for `G` — either the claim
    holds along every growth from `w`, or that accepted proof is exactly
    where the check failed, certifying a pair that did not grow. A forged
    extension costs nothing but this disjunct's second branch: monotonicity,
    priced at the watcher who must re-check it. -/
theorem enduringVerifier_sound_or_ungrown {G : Growth R} {P : Type} (C : R → Comm)
    (VC : Comm → Comm → P → Prop) {Chk : R → W → Prop}
    (hChk : ∀ w ξ, φ w ξ ↔ ∃ t, Chk w t) (hm : Monotone G φ)
    (anchor w : R) (t : W) (π : P) (hChkA : Chk anchor t) (hVC : VC (C anchor) (C w) π) :
    ∀ w' ξ, G.grow w w' → φ w' ξ ∨ (¬ G.grow anchor w ∧ VC (C anchor) (C w) π) := by
  intro w' ξ hg
  by_cases h : G.grow anchor w
  · exact Or.inl (hm w w' ξ (hm anchor w ξ ((hChk anchor ξ).mpr ⟨t, hChkA⟩) h) hg)
  · exact Or.inr ⟨h, hVC⟩

/-- **The anchor construction.** The enduring verifier accepts at the present
    commitment exactly when some record the present one grew from satisfies
    the claim: the certificate's anchor is the pointer back to that record,
    and the extension proof is the new information joining it to the present
    one. Genin and Kelly's verifier for the open claims (TARK 2017, Thm 1.1)
    accepts once the whole information state entails the claim; this is that
    construction read through a commitment, since the verifier holds only the
    commitment. Among the calculus's formers, the
    pointer binds while the anchor (◆) and the alternative (∨) choose; here
    the anchor chooses which earlier record the claim rests on. -/
theorem enduringVerifier_accepts_iff {G : Growth R} (Γ : Commitment G Comm)
    {Chk : R → W → Prop} (hChk : ∀ w ξ, φ w ξ ↔ ∃ t, Chk w t) (w : R) (ξ : X) :
    (∃ c, enduringVerifier Γ Chk (Γ.C w) c) ↔ ∃ w₀, G.grow w₀ w ∧ φ w₀ ξ := by
  constructor
  · rintro ⟨⟨w₀, t, π⟩, ht, hπ⟩
    exact ⟨w₀, Γ.sound w₀ w π hπ, (hChk w₀ ξ).mpr ⟨t, ht⟩⟩
  · rintro ⟨w₀, hg, hφ⟩
    obtain ⟨t, ht⟩ := (hChk w₀ ξ).mp hφ
    obtain ⟨π, hπ⟩ := Γ.complete w₀ w hg
    exact ⟨(w₀, t, π), ht, hπ⟩

/-- **For a monotone claim the anchor construction decides the claim itself.**
    Pointing back loses nothing, since the anchor may be the present record;
    this is what monotonicity buys, kept apart from the construction so that
    it does not hide inside a hypothesis. -/
theorem enduringVerifier_accepts_iff_monotone {G : Growth R} (Γ : Commitment G Comm)
    {Chk : R → W → Prop} (hChk : ∀ w ξ, φ w ξ ↔ ∃ t, Chk w t) (hm : Monotone G φ)
    (w : R) (ξ : X) :
    (∃ c, enduringVerifier Γ Chk (Γ.C w) c) ↔ φ w ξ := by
  rw [enduringVerifier_accepts_iff Γ hChk]
  exact ⟨fun ⟨w₀, hg, h⟩ => hm w₀ w ξ h hg, fun h => ⟨w, G.refl w, h⟩⟩

end Verifier

/-! ## The snapshot leg: the characterization at the discrete growth -/

/-- The discrete growth: a record grows only into itself. -/
def discrete (R : Type) : Growth R := ⟨Eq, fun _ => rfl⟩

/-- **Cohesion**: records the commitment function identifies are joined by
    the closure of growth, the first reaching the second. Along the discrete
    growth it is binding (`cohesive_discrete_iff_binding`), and it is the
    grant the representation is stated at. -/
def Cohesive {Comm : Type} (G : Growth R) (κ : R → Comm) : Prop :=
  ∀ w w', κ w = κ w' → G.star w w'

/-- **Cohesion is inherited by a larger closure.** If the closure of `G₁`
    lies in that of `G₂`, a function cohesive along `G₁` is cohesive along
    `G₂`. Every closure contains equality, so cohesion along the discrete
    growth, binding, gives cohesion along every growth. -/
theorem Cohesive.mono {Comm : Type} {G₁ G₂ : Growth R} {κ : R → Comm}
    (h : ∀ w w', G₁.star w w' → G₂.star w w') :
    Cohesive G₁ κ → Cohesive G₂ κ :=
  fun hc w w' e => h _ _ (hc w w' e)

/-- An injective commitment function is a commitment to the discrete growth,
    with equality of committed values as its extension check. -/
def eqCommitment {Comm : Type} (C : R → Comm) (hbind : ∀ w w', C w = C w' → w = w') :
    Commitment (discrete R) Comm where
  C := C
  VCProof := Comm
  VC h₀ h _ := h₀ = h
  sound w₀ w _ h := hbind w₀ w h
  complete w₀ w h := ⟨C w₀, by subst h; rfl⟩

/-! ## The pullback: verification over a bare commitment function

A verifier reads only the committed value, so what verifies over a
commitment function `C` is what can be read off `C`'s values: along any
growth, a monotone claim pulled back along `C` from a claim certifiable on
the values (`verifiable_iff_pullback`). With `C` not assumed injective, the
snapshot leg is the ordinary one read at `C`'s image; along growth, cohesion
says when a monotone claim loses nothing in the pullback. -/

section Pullback

variable {Comm : Type}

/-- **The pullback verifier.** A claim that is the pullback along `C` of a
    claim over bare commitments certifiable from the commitment alone, and
    that is monotone along `G`, verifies along `G`: the certifiable claim's
    own checker, read at the committed value, is a verifier. It is complete
    because the claim is its pullback, and sound along `G` because the claim
    is monotone, so no extension check and no transitivity enters. This is
    the construction the characterization's sufficiency builds over a
    commitment function (`verifiable_iff_pullback`, and through it
    `characterization_cohesive`); the deployed verifier's anchor
    construction (`enduringVerifier`) is the one built over a commitment. -/
theorem verifiable_of_pullback {eC : S.Enc Comm} (G : Growth R) (C : R → Comm)
    (φ : R → X → Prop)
    (h : ∃ ψ : Comm → Unit → Prop, Certifiable S eC ψ ∧ (∀ w ξ, φ w ξ ↔ ψ (C w) ()) ∧
      Monotone G φ) :
    Verifiable S eC C G.grow φ := by
  obtain ⟨ψ, ⟨W, eW, Chk, hD, hiff⟩, hφ, hm⟩ := h
  refine ⟨⟨W, eW, Chk, hD, fun w ξ h => (hiff (C w) ()).mp ((hφ w ξ).mp h)⟩, ?_⟩
  rintro w c hc w' ξ hg
  exact hm w w' ξ ((hφ w ξ).mpr ((hiff (C w) ()).mpr ⟨c, hc⟩)) hg

/-- **Along any reach, verification is the pullback of a certifiable claim,
    kept monotone.** Over any commitment function `C` and any growth `G`, a
    claim verifies along `G` exactly when it is the pullback along `C` of a
    claim over bare commitments that is certifiable from the commitment
    alone, and is monotone along `G`. Forward, the collapse reads the claim
    as its verifier's acceptance at the committed value, which is that
    certifiable claim, and the monotone leg carries it along `G`. Back, the
    certifiable claim's own checker is a verifier: it is complete because the
    claim is its pullback, and it is sound along `G` because the claim is
    monotone. No closure, no admissibility and no hypothesis on `C` or `G`
    is used beyond reflexivity.

    Three readings follow. First, verifiability does not mention the
    extension check: the right side names the stratum, the commitment
    function and the growth, never a certificate of extension, so the check
    enters only the construction of a verifier, never what can be verified.
    Second, a compressing commitment costs a witness at every reach: a claim
    that separates two records `C` identifies is not the pullback of any
    claim on commitments, so it fails along every growth. Read at the
    committed value, which is all the verifier sees, it is undetermined, and
    it owes a witness.
    Third, a forged extension proof matters only to a verifier that reads
    growth through the check: such a verifier verifies along the relation
    the check certifies, which is the characterization at
    `certifiedCommitment` (`characterization_given`), and the monotonicity
    it asks is read over `certifiedGrowth`.

    At the discrete growth (`discrete`), along which every claim is monotone,
    the monotone conjunct holds trivially and this reduces to the snapshot
    form: a claim verifies at the snapshot exactly when it is the pullback
    along `C` of a claim certifiable from the commitment alone. -/
theorem verifiable_iff_pullback {eC : S.Enc Comm} (G : Growth R) (C : R → Comm)
    (φ : R → X → Prop) :
    Verifiable S eC C G.grow φ ↔
      ∃ ψ : Comm → Unit → Prop, Certifiable S eC ψ ∧ (∀ w ξ, φ w ξ ↔ ψ (C w) ()) ∧
        Monotone G φ := by
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨fun h _ => ∃ c, s.V h c, ⟨s.Proof, s.eP, s.V, s.dec, fun _ _ => Iff.rfl⟩,
      fun w ξ => ⟨s.complete w ξ, fun ⟨c, hc⟩ => hs w c hc w ξ (G.refl w)⟩,
      Verifiable.monotone ⟨s, hs⟩⟩
  · exact verifiable_of_pullback G C φ

/-- **The pullback along the identity is the claim itself.** Read at the
    identity, the pullback form of `verifiable_iff_pullback` asks for a
    claim on records, certifiable at the stratum, that the claim is: so it
    holds exactly when the claim is certifiable from the record and
    monotone. With this, Write-once (`writeOnce_iff`) is the collapse read
    at the identity commitment, `verifiable_iff_pullback G id φ`. -/
theorem pullback_id_iff {G : Growth R} {eR : S.Enc R} (φ : R → X → Prop) :
    (∃ ψ : R → Unit → Prop, Certifiable S eR ψ ∧ (∀ w ξ, φ w ξ ↔ ψ w ()) ∧
        Monotone G φ) ↔
      Certifiable S eR φ ∧ Monotone G φ :=
  ⟨fun ⟨_, ⟨W, eW, Chk, hD, hiff⟩, hφ, hm⟩ =>
      ⟨⟨W, eW, Chk, hD, fun w ξ => (hφ w ξ).trans (hiff w ())⟩, hm⟩,
    fun ⟨⟨W, eW, Chk, hD, hiff⟩, hm⟩ =>
      ⟨fun w _ => ∃ t, Chk w t, ⟨W, eW, Chk, hD, fun _ _ => Iff.rfl⟩, hiff, hm⟩⟩

/-! ### Cohesion: what the verdict asks of the commitment function

The pullback says what a commitment function costs along growth: a claim
verifies only if it is read off the committed value, so it must agree on
records the function identifies. A monotone claim agrees along every chain
of growth steps (`mono_closure`), so it loses nothing exactly when records
the function identifies are joined by such a chain. That is cohesion
(`Cohesive`), and it is the first grant: all the verdict asks of the
commitment function. At the oracle it is exactly the condition under which
every determined monotone claim verifies (`oracle_cohesive_iff`). At the
discrete growth it is binding (`cohesive_discrete_iff_binding`), and a
binding function is cohesive along every growth (`cohesive_of_binding`).
An extension check exact for the growth asks more, that the identified
records share their growth neighbourhoods (`commitment_iff_ker_nbhd`), and a
commitment carrying one is cohesive (`Commitment.cohesive`). A failure of
the verifier that reads no extension check exhibits a pair the function
identifies that the closure does not join (`noncohesive_pair_of_failure`). -/

/-- **A binding function is cohesive along every growth**: records it
    identifies are equal, and the closure of growth joins a record to
    itself. -/
theorem cohesive_of_binding (G : Growth R) {κ : R → Comm} (hb : Binding κ) :
    Cohesive G κ :=
  fun w w' h => hb w w' h ▸ .refl w

/-- **A commitment is cohesive.** Records a commitment identifies grow one
    into the other: the first grows into itself, completeness certifies that
    growth by an extension proof, the proof is read at the second record's
    equal commitment, and soundness returns it as growth. So the deployed
    object, a commitment function with an extension check exact for the
    growth, meets the grant the verdict asks for, in one growth step. -/
theorem Commitment.cohesive {G : Growth R}
    (Γ : Commitment G Comm) : Cohesive G Γ.C := by
  intro w w' h
  obtain ⟨π, hπ⟩ := Γ.complete w w (G.refl w)
  exact (Growth.star.refl w).tail (Γ.sound w w' π (h ▸ hπ))

/-- **Cohesion is necessary at the oracle**, along any reach. Over a context
    with a value, if every determined claim monotone along `G` verifies along
    `G` at the oracle over `κ`, then `κ` is cohesive along `G`: the records
    the closure reaches from a record `x` form a determined claim monotone
    along `G`, it verifies, so its pullback form
    (`verifiable_iff_pullback`, necessity half) reads it off the committed
    value, and a record `κ` identifies with `x` lies in it. Only the
    necessity half of the pullback is used, so the statement charges no
    construction of a verifier. It is `oracle_cohesive_iff`'s forward
    half. -/
theorem cohesive_of_uniform_oracle [Nonempty X] (G : Growth R) (κ : R → Comm)
    (h : ∀ φ : R → X → Prop, Determined φ → Monotone G φ →
      Verifiable (oracle : Stratum.{u}) PUnit.unit κ G.grow φ) :
    Cohesive G κ := by
  intro x y hxy
  obtain ⟨ξ⟩ := ‹Nonempty X›
  obtain ⟨ψ, -, hφ, -⟩ :=
    (verifiable_iff_pullback G κ (fun y (_ : X) => G.star x y)).mp
    (h _ (fun _ _ _ => Iff.rfl) fun _ _ _ hs hg => hs.tail hg)
  exact (hφ y ξ).mpr (hxy ▸ (hφ x ξ).mp (Growth.star.refl x))

/-- **At the oracle, cohesion is exactly what the verdict asks.** Over a
    context with at least one value, every determined claim monotone along
    `G` verifies along `G` at the oracle over the commitment function `κ`
    exactly when `κ` is cohesive. Back, a monotone claim holds along the
    closure of growth (`mono_closure`), so it agrees on records `κ`
    identifies, and at the oracle a determined claim read off the committed
    value is certifiable; `verifiable_iff_pullback` then gives the verifier.
    Forward, the records the closure reaches from a given record form a
    determined monotone claim; it verifies, so it is read off the committed
    value, and the given record's fibre-mates lie in it. A context is needed
    only to read that claim at some context: with none, every claim verifies
    vacuously. No extension check enters either direction. -/
theorem oracle_cohesive_iff [Nonempty X] (G : Growth R) (κ : R → Comm) :
    (∀ φ : R → X → Prop, Determined φ → Monotone G φ →
        Verifiable (oracle : Stratum.{u}) PUnit.unit κ G.grow φ) ↔
      Cohesive G κ := by
  refine ⟨cohesive_of_uniform_oracle G κ, ?_⟩
  · intro hcoh φ hd hm
    refine (verifiable_iff_pullback G κ φ).mpr
      ⟨fun h _ => ∃ w, κ w = h ∧ ∀ ξ, φ w ξ,
        ⟨Unit, PUnit.unit, fun h _ => ∃ w, κ w = h ∧ ∀ ξ, φ w ξ, trivial,
          fun _ _ => ⟨fun hh => ⟨(), hh⟩, fun ⟨_, hh⟩ => hh⟩⟩,
        fun w ξ => ⟨fun hw => ⟨w, rfl, fun ξ' => (hd w ξ ξ').mp hw⟩, ?_⟩, hm⟩
    rintro ⟨w', hκ, hall⟩
    exact mono_closure hm w' w ξ (hall ξ) (hcoh w' w hκ)

/-- **A snapshot verifier over `κ` sees no further than `κ`'s kernel**, at
    the oracle. Over a context with a value, if for every record `x₀` the
    claim "the record shares `κ'`'s value with `x₀`" verifies as a snapshot
    over `κ`, then records `κ` identifies, `κ'` identifies too: the claim's
    pullback form along `κ` (`verifiable_iff_pullback` at `discrete R`,
    necessity half) reads it off `κ`'s value, so two records with one
    `κ`-value give it one truth value, and at `x₀ := w` it holds of `w`.
    Only the pullback's necessity half is used. -/
theorem snapshot_kernel_necessity [Nonempty X] {Comm' : Type} (κ : R → Comm)
    (κ' : R → Comm')
    (h : ∀ x₀ : R, Verifiable (oracle : Stratum.{u}) PUnit.unit κ Eq
      (fun w (_ : X) => κ' w = κ' x₀)) :
    ∀ w w', κ w = κ w' → κ' w = κ' w' := by
  intro w w' e
  obtain ⟨ξ⟩ := ‹Nonempty X›
  obtain ⟨ψ, -, hφ, -⟩ := (verifiable_iff_pullback (discrete R) κ _).mp (h w)
  exact ((hφ w' ξ).mpr (e ▸ (hφ w ξ).mp rfl)).symm

/-- **The snapshot verdicts at the oracle are exactly the kernel.** Over a
    context with a value, two commitment functions give every claim the same
    snapshot verdict at the oracle exactly when they identify the same
    records. Forward is `snapshot_kernel_necessity` both ways, its
    hypothesis supplied by the fibre claims, which verify over the
    function whose kernel they read. Back, a snapshot claim at the oracle is
    one read off the committed value with no context (`verifiable_iff_pullback`
    at `discrete R`), and two functions with one kernel read off the same
    claims. So at the oracle the commitment function is seen only through its
    kernel; at a bounded stratum two functions with one kernel may still
    differ in what the stratum computes. -/
theorem snapshot_eq_iff_kernel_eq [Nonempty X] {Comm' : Type} (κ : R → Comm)
    (κ' : R → Comm') :
    (∀ φ : R → X → Prop,
        Verifiable (oracle : Stratum.{u}) PUnit.unit κ Eq φ ↔
          Verifiable (oracle : Stratum.{u}) PUnit.unit κ' Eq φ) ↔
      ∀ w w', (κ w = κ w' ↔ κ' w = κ' w') := by
  have fibre : ∀ {A : Type} (a : R → A) (x₀ : R),
      Verifiable (oracle : Stratum.{u}) PUnit.unit a Eq
        (fun w (_ : X) => a w = a x₀) :=
    fun a x₀ => (verifiable_iff_pullback (discrete R) a _).mpr
      ⟨fun h _ => h = a x₀, ⟨Unit, PUnit.unit, fun h _ => h = a x₀, trivial,
        fun _ _ => ⟨fun hh => ⟨(), hh⟩, fun ⟨_, hh⟩ => hh⟩⟩,
        fun _ _ => Iff.rfl, fun _ _ _ hφ hg => hg ▸ hφ⟩
  have transfer : ∀ {A B : Type} (a : R → A) (b : R → B),
      (∀ w w', b w = b w' → a w = a w') → ∀ φ : R → X → Prop,
      Verifiable (oracle : Stratum.{u}) PUnit.unit a Eq φ →
        Verifiable (oracle : Stratum.{u}) PUnit.unit b Eq φ := by
    intro A B a b K φ hv
    obtain ⟨ψ, -, hφ, -⟩ := (verifiable_iff_pullback (discrete R) a φ).mp hv
    refine (verifiable_iff_pullback (discrete R) b φ).mpr
      ⟨fun h _ => ∃ w, b w = h ∧ ψ (a w) (),
        ⟨Unit, PUnit.unit, fun h _ => ∃ w, b w = h ∧ ψ (a w) (), trivial,
          fun _ _ => ⟨fun hh => ⟨(), hh⟩, fun ⟨_, hh⟩ => hh⟩⟩,
        fun w ξ => ⟨fun h => ⟨w, rfl, (hφ w ξ).mp h⟩, ?_⟩,
        fun _ _ _ hφ hg => hg ▸ hφ⟩
    rintro ⟨w', hb, hψ⟩
    exact (hφ w ξ).mpr (K w' w hb ▸ hψ)
  refine ⟨fun H w w' =>
    ⟨snapshot_kernel_necessity κ κ' (fun x₀ => (H _).mpr (fibre κ' x₀)) w w',
      snapshot_kernel_necessity κ' κ (fun x₀ => (H _).mp (fibre κ x₀)) w w'⟩,
    fun K φ => ⟨transfer κ κ' (fun w w' e => (K w w').mpr e) φ,
      transfer κ' κ (fun w w' e => (K w w').mp e) φ⟩⟩

/-- **Incompressibility: a snapshot verifier for every determined claim
    forces binding.** Over a context with a value, if every determined claim
    verifies as a snapshot at the oracle over `κ`, then `κ` binds: the fibre
    claims of the identity, "the record is `x₀`", are determined, so they
    verify, and `snapshot_kernel_necessity` at `κ' := id` makes `κ`'s
    kernel lie in equality. It is the kernel invariant's necessity half at
    the identity, and so charges only the pullback's necessity half. -/
theorem binding_of_uniform_snapshot [Nonempty X] (κ : R → Comm)
    (h : ∀ φ : R → X → Prop, Determined φ →
      Verifiable (oracle : Stratum.{u}) PUnit.unit κ Eq φ) :
    Binding κ :=
  snapshot_kernel_necessity κ id fun _ => h _ fun _ _ _ => Iff.rfl

/-- Along the discrete growth the closure of growth is equality: a record
    grows only into itself, so a chain of growth steps never leaves it. -/
theorem discrete_star_iff {w w' : R} : (discrete R).star w w' ↔ w = w' := by
  refine ⟨fun h => ?_, fun h => h ▸ .refl _⟩
  induction h with
  | refl => rfl
  | tail _ hg ih => exact ih.trans hg

/-- **At the frozen record, cohesion is binding.** A commitment function is
    cohesive along the discrete growth exactly when it is injective: the
    closure of the discrete growth is equality (`discrete_star_iff`), so
    records it identifies are joined by that closure exactly when they are
    equal. Cohesion is thus one condition at both reaches, the first grant,
    and at equality it is binding; along growth a commitment with an exact
    extension check supplies it (`Commitment.cohesive`). Read at `discrete R`,
    `characterization_cohesive` is the snapshot leg over a binding
    commitment function, and `oracle_cohesive_iff` is Incompressibility at
    the frozen record: over a context with a value, every determined claim
    verifies at the oracle along equality exactly when the commitment
    function binds. -/
theorem cohesive_discrete_iff_binding (κ : R → Comm) :
    Cohesive (discrete R) κ ↔ Binding κ := by
  exact ⟨fun h w w' e => discrete_star_iff.mp (h w w' e),
    fun h w w' e => discrete_star_iff.mpr (h w w' e)⟩

/-- **A failure of the verifier that reads no extension check exhibits a
    non-cohesive pair.** The verifier the cohesive characterization builds
    (`characterization_cohesive`) takes a certificate `(x₀, t)` and accepts
    it at the committed value `κ x` when `t` checks the claim at `x₀` and
    `κ x₀ = κ x`. Suppose it accepts, `x` grows into `x'`, and the claim,
    monotone along `G`, fails at `x'`. Then `x₀` and `x` are a pair `κ`
    identifies that the closure of growth does not join: had `x₀` reached
    `x`, the claim checked at `x₀` would hold at `x` (`mono_closure`) and
    then at `x'`. The pair is read off the certificate and the present
    record, so a failure of cohesion is as checkable as a failure of an
    exact extension check (`enduring_sound_or_distinguishable_collision`);
    at a log, where cohesion is binding (`prefix_cohesive_iff_binding`), it
    is an ordinary collision. -/
theorem noncohesive_pair_of_failure {G : Growth R} {W : Type} (κ : R → Comm)
    {Chk : R → W → Prop} {φ : R → X → Prop} (hChk : ∀ w ξ, φ w ξ ↔ ∃ t, Chk w t)
    (hm : Monotone G φ) (x₀ x x' : R) (t : W) (ξ : X)
    (hacc : Chk x₀ t ∧ κ x₀ = κ x) (hg : G.grow x x') (hfail : ¬ φ x' ξ) :
    κ x₀ = κ x ∧ ¬ G.star x₀ x := by
  obtain ⟨ht, hκ⟩ := hacc
  refine ⟨hκ, fun hs => hfail ?_⟩
  exact hm x x' ξ (mono_closure hm x₀ x ξ ((hChk x₀ ξ).mpr ⟨t, ht⟩) hs) hg

/-- **The characterization, from the record.** At a closed stratum that
    computes a commitment function `κ` and decides equality of its values,
    if `κ` is cohesive along `G`, a claim verifies along the growth exactly
    when it is certifiable from the record and monotone. This is
    `characterization_cohesive` without the context's encoding, which only
    the reading of certifiability as determination and certifiability given
    the context needs; it is the form the eight lines use, the recorded ones
    with context `Unit`. Forward are the legs. Back, the record's checker
    gives a checker on committed values, accepting a value with a record
    carrying it and a certificate the record's checker accepts; a record
    sharing that value is joined to the accepted one by the closure of
    growth, along which a monotone claim stays true (`mono_closure`), and
    `verifiable_iff_pullback` gives the verifier. -/
theorem verifiable_iff_certifiable_monotone (hS : S.Closed) {G : Growth R}
    {Comm : Type} {eR : S.Enc R} {eC : S.Enc Comm} (κ : R → Comm)
    (hC : S.Fn eR eC κ)
    (hEq : S.Dec (S.prod eC eC) (fun p => p.1 = p.2)) (hcoh : Cohesive G κ)
    (φ : R → X → Prop) :
    Verifiable S eC κ G.grow φ ↔ Certifiable S eR φ ∧ Monotone G φ := by
  constructor
  · exact fun h => ⟨h.certifiable hS hC G.refl, h.monotone⟩
  · rintro ⟨⟨W, eW, Chk, hD, hiff⟩, hm⟩
    refine (verifiable_iff_pullback G κ φ).mpr
      ⟨fun k _ => ∃ x t, Chk x t ∧ κ x = k,
        ⟨R × W, S.prod eR eW, fun k q => Chk q.1 q.2 ∧ κ q.1 = k, ?_,
          fun _ _ => ⟨fun ⟨x, t, a, b⟩ => ⟨(x, t), a, b⟩,
            fun ⟨(x, t), a, b⟩ => ⟨x, t, a, b⟩⟩⟩,
        fun w ξ => ⟨fun h => ?_, fun ⟨x, t, hc, hκ⟩ => ?_⟩, hm⟩
    · exact hS.dec_and (hS.dec_comp (f := Prod.snd) hD hS.fn_snd)
        (hS.dec_comp (f := fun p : Comm × (R × W) => (κ p.2.1, p.1)) hEq
          (hS.fn_pair (hS.fn_comp hC (hS.fn_comp hS.fn_fst hS.fn_snd))
            hS.fn_fst))
    · obtain ⟨t, ht⟩ := (hiff w ξ).mp h
      exact ⟨w, t, ht, rfl⟩
    · exact mono_closure hm x w ξ ((hiff x ξ).mpr ⟨t, hc⟩) (hcoh x w hκ)

end Pullback

/-- **The snapshot leg.** For a commitment function cohesive along
    equality, which is binding (`cohesive_discrete_iff_binding`), that a
    closed stratum `S` computes and whose values it compares, a claim has a
    snapshot scheme in `S` iff it is certifiable in `S`. It is the
    characterization at the discrete growth
    (`verifiable_iff_certifiable_monotone` at `discrete R`), where every
    claim is monotone. -/
theorem snapshot (hS : S.Closed) {Comm : Type} {eR : S.Enc R} {eC : S.Enc Comm}
    (C : R → Comm) (hcoh : Cohesive (discrete R) C) (hC : S.Fn eR eC C)
    (hEq : S.Dec (S.prod eC eC) (fun p => p.1 = p.2)) (φ : R → X → Prop) :
    Verifiable S eC C Eq φ ↔ Certifiable S eR φ :=
  (verifiable_iff_certifiable_monotone (G := discrete R) hS C hC hEq hcoh
    φ).trans
    ⟨And.left, fun h => ⟨h, fun _ _ _ hφ hg => hg ▸ hφ⟩⟩

/-- **Write-once, checked once.** A single admission check — one that admits
    every `φ`-record, and whose admission keeps `φ` at every later record
    with no further check — exists in `S` iff `φ` is certifiable at `S` and
    monotone over `G`: `Verifiable` at the identity commitment, over `G`
    itself, at every stratum. The law's checked-once clause. An exact
    admission check, one that admits precisely the records where the claim
    holds, is a certifier, by `Certifiable`'s definition. -/
theorem writeOnce_iff (G : Growth R) (eR : S.Enc R) (φ : R → X → Prop) :
    Verifiable S eR id G.grow φ ↔ Certifiable S eR φ ∧ Monotone G φ :=
  (verifiable_iff_pullback G id φ).trans (pullback_id_iff φ)

/-! ## The characterization -/

/-- **The characterization over a commitment, the deployed verifier's
    form.** Over records growing by `G`, a commitment whose function a closed
    stratum `S` computes and whose extension check is a verifier predicate
    there, a claim has an enduring scheme in `S` iff it is certifiable in `S`
    and monotone over `G`. Determination is not a separate condition:
    certifiability entails it (`Certifiable.determined`).

    At the identity commitment the characterization holds at every stratum
    with no hypothesis: a check made once at admission keeps a claim exactly
    when the claim is certifiable and monotone (Write-once, `writeOnce_iff`).
    At any other commitment it follows by moving the verifier across the
    commitment: one way, the verifier is read at the record's commitment
    (`hC`); the other, it is the anchor construction, which checks the
    extension proof (`hVC`), sound by monotonicity. Of the commitment
    function the characterization itself asks only cohesion
    (`characterization_cohesive`), which a commitment meets
    (`Commitment.cohesive`). -/
theorem characterization (hS : S.Closed) {G : Growth R} {Comm : Type}
    {eR : S.Enc R} {eC : S.Enc Comm} (Γ : Commitment G Comm)
    (eπ : S.Enc Γ.VCProof)
    (hC : S.Fn eR eC Γ.C)
    (hVC : S.Dec (S.prod eC (S.prod eC eπ)) (fun p => Γ.VC p.1 p.2.1 p.2.2))
    (φ : R → X → Prop) :
    Verifiable S eC Γ.C G.grow φ ↔ Certifiable S eR φ ∧ Monotone G φ := by
  refine Iff.trans ⟨fun ⟨s, hs⟩ => ?_, fun ⟨s, hs⟩ => ?_⟩ (writeOnce_iff G eR φ)
  · exact ⟨⟨s.Proof, s.eP, fun w c => s.V (Γ.C w) c,
      hS.dec_comp s.dec (hS.fn_pair (hS.fn_comp hC hS.fn_fst) hS.fn_snd),
      s.complete⟩, hs⟩
  · have hm : Monotone G φ := Verifiable.monotone ⟨s, hs⟩
    have hChk : ∀ w ξ, φ w ξ ↔ ∃ c, s.V w c :=
      fun w ξ => ⟨s.complete w ξ, fun ⟨c, hc⟩ => hs w c hc w ξ (G.refl w)⟩
    refine ⟨⟨R × s.Proof × Γ.VCProof, S.prod eR (S.prod s.eP eπ),
      enduringVerifier Γ s.V, ?_, fun w ξ h => ?_⟩,
      enduringVerifier_sound Γ hChk hm⟩
    · exact hS.dec_and
        (hS.dec_comp
          (f := fun p : Comm × (R × s.Proof × Γ.VCProof) => (p.2.1, p.2.2.1))
          s.dec (hS.fn_pair (hS.fn_comp hS.fn_fst hS.fn_snd)
            (hS.fn_comp hS.fn_fst (hS.fn_comp hS.fn_snd hS.fn_snd))))
        (hS.dec_comp
          (f := fun p : Comm × (R × s.Proof × Γ.VCProof) =>
            (Γ.C p.2.1, p.1, p.2.2.2))
          hVC (hS.fn_pair (hS.fn_comp hC (hS.fn_comp hS.fn_fst hS.fn_snd))
            (hS.fn_pair hS.fn_fst
              (hS.fn_comp hS.fn_snd (hS.fn_comp hS.fn_snd hS.fn_snd)))))
    · obtain ⟨c, hc⟩ := s.complete w ξ h
      obtain ⟨π, hπ⟩ := Γ.complete w w (G.refl w)
      exact ⟨(w, c, π), hc, hπ⟩

/-! ## Certifiability, read -/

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
(`snapshot` with `oracle_certifiable_iff`);
snapshot at the stratum adds certifiability; enduring at the oracle adds
monotonicity (`characterization`). `unique_fibred` shows those marginals force the
factors: a factoring into a condition `A` on the claim, a condition `B` on the
stratum asked only of claims meeting `A` and vacuous at the oracle, and a
condition `C` on growth vacuous with no growth, has `A` determination, `B`
certifiability, and `C` monotonicity on the determined claims. The three
conditions are the successive marginals of one chain, and no other factoring
of that shape over these parameters exists.

`factoring_forced` is `unique_fibred` read at verification itself: `V s g` is
`verificationAt`, verification at the oracle or at the closed stratum `S`
(`s`), snapshot or along the growth `G` (`g`), and the three marginals are
supplied by `snapshot`, `oracle_certifiable_iff` and `characterization`. -/

/-- Verification at power `s` (the stratum `S` when true, the oracle when
    false) and growth `g` (the growth `G` when true, the snapshot
    `Eq` when false), over the commitment function of `Γ`. -/
def verificationAt {G : Growth R} {Comm : Type} (Γ : Commitment G Comm) (eC : S.Enc Comm) :
    Bool → Bool → (R → X → Prop) → Prop
  | true, true, φ => Verifiable S eC Γ.C G.grow φ
  | true, false, φ => Verifiable S eC Γ.C Eq φ
  | false, true, φ => Verifiable oracle.{0} PUnit.unit Γ.C G.grow φ
  | false, false, φ => Verifiable oracle.{0} PUnit.unit Γ.C Eq φ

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

/-- **The factoring of verification is forced.** `unique_fibred` at
    `verificationAt`: over a commitment `Γ` to the growth `G` whose function
    is cohesive along equality, whose
    function a closed stratum `S` admits and whose equality on commitments it
    decides, any factoring of verification (power `s`, growth `g`) as
    `∃ a : A φ, B s φ a ∧ C g φ`, with `B` vacuous at the oracle and `C`
    vacuous for the snapshot, has `A` determination, `B true` certifiability
    in `S`, and `C true` monotonicity over `G` on determined claims.

    The marginals are the existing theorems. Snapshot at the oracle is
    determination (`snapshot` at `oracle`, then `oracle_certifiable_iff`);
    snapshot at `S` is determination and certifiability (`snapshot`, with
    `Certifiable.determined`); enduring at the oracle is determination and
    monotonicity (`verifiable_iff_certifiable_monotone` at `oracle`, over the
    commitment's cohesion `Commitment.cohesive`, then
    `oracle_certifiable_iff`).
    The oracle admits everything, so only the stratum's marginal carries
    hypotheses (closure, cohesion along equality, the stratum computing the
    commitment function, decided equality).

    It proves uniqueness only. That the canonical factoring exists at the
    stratum's enduring corner is the characterization at a binding function,
    which is cohesive along every growth (`cohesive_of_binding`,
    `verifiable_iff_certifiable_monotone`). -/
theorem factoring_forced (hS : S.Closed) {G : Growth R} {Comm : Type} {eR : S.Enc R}
    {eC : S.Enc Comm} (Γ : Commitment G Comm) (hcoh : Cohesive (discrete R) Γ.C)
    (hC : S.Fn eR eC Γ.C)
    (hEq : S.Dec (S.prod eC eC) (fun p => p.1 = p.2))
    (A : (R → X → Prop) → Prop) (B : Bool → ∀ φ, A φ → Prop)
    (C : Bool → (R → X → Prop) → Prop)
    (hfac : ∀ s g φ, verificationAt (S := S) Γ eC s g φ ↔ ∃ a : A φ, B s φ a ∧ C g φ)
    (hB : ∀ φ a, B false φ a) (hC' : ∀ φ, C false φ) :
    (∀ φ, A φ ↔ Determined φ) ∧ (∀ φ (a : A φ), B true φ a ↔ Certifiable S eR φ) ∧
      (∀ φ, Determined φ → (C true φ ↔ Monotone G φ)) :=
  unique_fibred Determined (Certifiable S eR) (Monotone G) (verificationAt (S := S) Γ eC)
    (fun φ => (snapshot oracle_closed.{0} Γ.C hcoh trivial trivial φ).trans
      (oracle_certifiable_iff φ))
    (fun φ => (snapshot hS Γ.C hcoh hC hEq φ).trans
      ⟨fun h => ⟨h.determined, h⟩, fun h => h.2⟩)
    (fun φ => (verifiable_iff_certifiable_monotone oracle_closed.{0} Γ.C
        trivial trivial Γ.cohesive φ).trans
      (and_congr_left' (oracle_certifiable_iff φ)))
    A B C hfac hB hC'

/-! ## The anchor construction, at the oracle

The deployed verifier's scheme, named at the oracle and over any growth,
where its verifier needs no encoding (`enduringScheme`): its certificate is
an anchor record, a checker witness and an extension proof. At equality,
over a binding commitment function, it is the snapshot construction
(`eqCommitment`). The existence of a sound scheme is `Verifiable` by
definition, so a scheme sound along the growth is an enduring verification,
and one sound along equality a snapshot verification, with nothing to
prove. -/

section Read

variable {S : Stratum.{u}} {Comm : Type} {eC : S.Enc Comm} {C : R → Comm} {φ : R → X → Prop}

/-- Enduring soundness implies snapshot soundness, by reflexivity of growth. -/
theorem enduringSound_snapshotSound {G : Growth R}
    {s : Scheme S eC C φ} (h : EnduringSound G s) : SnapshotSound s :=
  fun w c hacc w' ξ hw => h w c hacc w' ξ (hw ▸ G.refl w)

end Read

section Constructions

variable {G : Growth R} {Comm : Type}

/-- The anchor construction: the certificate is an anchor record, a checker
    witness for it, and an extension proof from the anchor's commitment to the
    one presented (`enduringVerifier`). Completeness takes the record itself as
    the anchor, with the reflexive extension proof. -/
def enduringScheme (Γ : Commitment G Comm) (φ : R → X → Prop) (Cert : Type)
    (Chk : R → Cert → Prop) (hChk : ∀ w ξ, φ w ξ ↔ ∃ t, Chk w t) :
    Scheme oracle () Γ.C φ where
  Proof := R × Cert × Γ.VCProof
  eP := ()
  V := enduringVerifier Γ Chk
  dec := trivial
  complete := fun w ξ hφ =>
    let ⟨t, ht⟩ := (hChk w ξ).mp hφ
    let ⟨π, hπ⟩ := Γ.complete w w (G.refl w)
    ⟨(w, t, π), ht, hπ⟩

/-- The anchor construction is enduring-sound for a monotone claim
    (`enduringVerifier_sound`). -/
theorem enduringScheme_enduringSound (Γ : Commitment G Comm) (φ : R → X → Prop)
    (hm : Monotone G φ) (Cert : Type) (Chk : R → Cert → Prop)
    (hChk : ∀ w ξ, φ w ξ ↔ ∃ t, Chk w t) :
    EnduringSound G (enduringScheme Γ φ Cert Chk hChk) :=
  enduringVerifier_sound Γ hChk hm

end Constructions

/-- **Certifiability is determination and certifiability given the context**,
    at every closed stratum. Forward, certifiability gives determination,
    and the record's checker reads the record off the record and context.
    Back, the checker for the record alone takes a context in its witness,
    runs the checker given that context, and determination carries the claim
    from the witnessed context to every other. No context is fixed in
    advance, so no witness context and no admissible constant are needed. -/
theorem certifiable_iff_det_given_at (hS : S.Closed) {eR : S.Enc R} (eX : S.Enc X)
    {φ : R → X → Prop} :
    Certifiable S eR φ ↔ Determined φ ∧ CertifiableGiven S eR eX φ := by
  constructor
  · intro h
    refine ⟨h.determined, ?_⟩
    obtain ⟨W, eW, Chk, hChk, hφ⟩ := h
    refine ⟨W, eW, fun p t => Chk p.1 t, ?_, fun p _ => hφ p.1 p.2⟩
    exact hS.dec_comp (f := fun q : (R × X) × W => (q.1.1, q.2)) hChk
      (hS.fn_pair (hS.fn_comp hS.fn_fst hS.fn_fst) hS.fn_snd)
  · rintro ⟨hd, W, eW, Chk, hChk, hφ⟩
    refine ⟨X × W, S.prod eX eW, fun w c => Chk (w, c.1) c.2, ?_, fun w ξ =>
      ⟨fun h => ?_, fun ⟨⟨ξ', t⟩, ht⟩ => (hd w ξ' ξ).mp ((hφ (w, ξ') ()).mpr ⟨t, ht⟩)⟩⟩
    · exact hS.dec_comp (f := fun q : R × (X × W) => ((q.1, q.2.1), q.2.2)) hChk
        (hS.fn_pair (hS.fn_pair hS.fn_fst (hS.fn_comp hS.fn_fst hS.fn_snd))
          (hS.fn_comp hS.fn_snd hS.fn_snd))
    · obtain ⟨t, ht⟩ := (hφ (w, ξ) ()).mp h
      exact ⟨(ξ, t), ht⟩

/-- **The characterization.** At a closed stratum that computes a
    commitment function `κ` and decides equality of its values, if `κ` is
    cohesive along `G` (`Cohesive`: records it identifies are joined by the
    closure of growth), a claim verifies along the growth exactly when it is
    determined, certifiable given its context, and monotone. It is
    `verifiable_iff_certifiable_monotone` with certifiability from the
    record read as determination and certifiability given the context
    (`certifiable_iff_det_given_at`). No extension check enters.

    So the verdict asks of the commitment function only cohesion, which at
    the oracle it cannot do without (`oracle_cohesive_iff`): cohesion is the
    first grant. An extension check exact for the growth
    (`commitment_iff_ker_nbhd`) is what the anchor construction needs: the
    deployed verifier reads growth through that check
    (`characterization_given`), and a commitment carrying one is cohesive
    (`Commitment.cohesive`). -/
theorem characterization_cohesive (hS : S.Closed) {G : Growth R} {Comm : Type}
    {eR : S.Enc R} {eC : S.Enc Comm} (eX : S.Enc X) (κ : R → Comm)
    (hC : S.Fn eR eC κ)
    (hEq : S.Dec (S.prod eC eC) (fun p => p.1 = p.2)) (hcoh : Cohesive G κ)
    (φ : R → X → Prop) :
    Verifiable S eC κ G.grow φ ↔
      Determined φ ∧ CertifiableGiven S eR eX φ ∧ Monotone G φ :=
  (verifiable_iff_certifiable_monotone hS κ hC hEq hcoh φ).trans
    (by rw [certifiable_iff_det_given_at hS eX, and_assoc])

end Factoring

/-! ## An instance of Write-once

At the oracle stratum, over a counter growing by `≤`, through `writeOnce_iff`
itself: the always-true claim has a write-once check, being certifiable and
monotone, and the claim that the counter is `0` has none, being certifiable
but not monotone. So each side of the conjunction `writeOnce_iff` rearranges
is a genuine restriction. -/

open Factoring in
example :
    Verifiable oracle () id (⟨(· ≤ ·), Nat.le_refl⟩ : Growth Nat).grow
      (fun (_ : Nat) (_ : Unit) => True) ∧
    ¬ Verifiable oracle () id (⟨(· ≤ ·), Nat.le_refl⟩ : Growth Nat).grow
      (fun (n : Nat) (_ : Unit) => n = 0) := by
  have hcertTrue : Certifiable oracle () (fun (_ : Nat) (_ : Unit) => True) :=
    ⟨Unit, (), fun _ _ => True, trivial, fun _ _ => ⟨fun _ => ⟨(), trivial⟩, fun _ => trivial⟩⟩
  have hmonoTrue : Monotone (⟨(· ≤ ·), Nat.le_refl⟩ : Growth Nat) (fun (_ : Nat) (_ : Unit) => True) :=
    fun _ _ _ _ _ => trivial
  have hcertZero : Certifiable oracle () (fun (n : Nat) (_ : Unit) => n = 0) :=
    ⟨Unit, (), fun n _ => n = 0, trivial, fun n _ => ⟨fun h => ⟨(), h⟩, fun ⟨_, h⟩ => h⟩⟩
  have hnmonoZero : ¬ Monotone (⟨(· ≤ ·), Nat.le_refl⟩ : Growth Nat) (fun (n : Nat) (_ : Unit) => n = 0) :=
    fun h => absurd (h 0 1 () rfl (Nat.zero_le 1)) (by decide)
  exact ⟨(writeOnce_iff (S := oracle) _ () _).mpr ⟨hcertTrue, hmonoTrue⟩,
    fun h => hnmonoZero ((writeOnce_iff (S := oracle) _ () _).mp h).2⟩
