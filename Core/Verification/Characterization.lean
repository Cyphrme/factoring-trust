import Core.Verification.Model

/-!
# Part 1, the answer: the characterization

A claim is verifiable for good, at a closed stratum over an admissible
commitment, exactly when it is certifiable and monotone (`characterization`).
The module proves it in the order the dependencies run.

1. **The gate** (`Certifiable.determined`): a checker reads only the record, so
   a claim it decides is determined. This is the one place the gate is stated;
   it holds at every stratum, with no closure and no commitment.
2. **The collapse** (`Verifiable.collapse`): a verifiable claim is its own
   verifier's acceptance read at the records, and that acceptance carries the
   claim along every reach. No closure is used. Its three readings follow:
   determined and monotone at every stratum (`Verifiable.determined`,
   `Verifiable.monotone`), certifiable where the stratum is closed and admits
   the commitment (`Verifiable.certifiable`).
3. **Admission** (`writeOnce_iff`), the base case: at the identity
   commitment, a check made once, when the record is admitted, keeps the claim
   at every later record exactly when the claim is certifiable and monotone.
   It holds at every stratum, with no closure, and nothing below feeds it.
4. **The characterization** at any commitment, and its snapshot leg
   (`snapshot`), which is the characterization at the discrete growth, where a
   record grows only into itself, over an injective commitment.

Around them: certifiability as determination plus a checker for the record's
projection (`certifiable_iff`), and at the oracle as determination alone
(`oracle_certifiable_iff`); the uniqueness of the factoring
(`unique_fibred`); and the order in which verification fails (`failureMode`).
The construction the reverse leg builds is named at the oracle at the end
(`enduringScheme`); at equality, over a binding commitment function
(`eqCommitment`), it is the snapshot construction.

## What the characterization means

The enduring claims are the determined claims that are open in the topology
of growth on the space of records, and whose record part the stratum
recognizes. In general they are the up-sets of growth. At the log they are
the co-safety claims, affirmed at a finite good prefix and never retracted;
there a claim is monotone exactly when each of its context slices is
co-safety. A claim that is not monotone owes a watcher. At the log: absence,
which is a safety claim, and the tip, which is a co-safety claim (the record
has passed through `w₀`) cut by a safety one (nothing more has come)
(`Core.Verification.AtTheLog`). The topological reading is Smyth's and
Abramsky's, with Vickers's logic of finite observations; "open" is said of
the record and the context only, never of the stratum.

The commitment is the record up to mutual growth, for a preorder, which both
instances are; part 2 gives the general form.
-/

namespace Factoring

universe u

variable {R X : Type} {S : Stratum.{u}} {φ : R → X → Prop}

/-! ## The gate -/

/-- **The gate.** A checker reads only the record, so a claim it decides is
    determined: no claim is certifiable and undetermined. -/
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
    {reach : R → R → Prop} (hrefl : ∀ w, reach w w) (h : Verifiable S eC C reach φ) :
    ∃ s : Scheme S eC C φ, (∀ w ξ, φ w ξ ↔ ∃ c, s.V (C w) c) ∧
      ∀ w w' ξ, φ w ξ → reach w w' → φ w' ξ := by
  obtain ⟨s, hs⟩ := h
  exact ⟨s, fun w ξ => ⟨s.complete w ξ, fun ⟨c, hc⟩ => hs w c hc w ξ (hrefl w)⟩,
    fun w w' ξ hφ hr => let ⟨c, hc⟩ := s.complete w ξ hφ; hs w c hc w' ξ hr⟩

/-- A verifiable claim is determined, at every stratum and with no closure,
    whenever `reach` is reflexive: it is its verifier's acceptance at the
    record's commitment, which no context enters (`Verifiable.collapse`). -/
theorem Verifiable.determined {Comm : Type} {eC : S.Enc Comm} {C : R → Comm}
    {reach : R → R → Prop} (hrefl : ∀ w, reach w w) (h : Verifiable S eC C reach φ) :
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
    (hrefl : ∀ w, reach w w) (h : Verifiable S eC C reach φ) : Certifiable S eR φ := by
  obtain ⟨s, hA, -⟩ := h.collapse hrefl
  exact ⟨s.Proof, s.eP, fun w t => s.V (C w) t,
    hS.dec_comp s.dec (hS.fn_pair (hS.fn_comp hC hS.fn_fst) hS.fn_snd), hA⟩

/-! ## Admission, the base case

Read an admission check as a verifier that holds the record itself: a
checker at a stratum that reads the record being written and a certificate
its proposer supplies (`Sound`, `Permissive`, `Enforceable`). The law has two
clauses, over the record's growth `G` and any stratum, with no closure:

* left unchecked, a claim that holds is kept at every later record, in every
  context, exactly when it is monotone over `G` (`Monotone` itself);
* checked once, when the record is admitted, by a check that reads only the
  record and refuses no record where the claim holds, the claim is kept at
  every later record exactly when it is also certifiable at the stratum
  (`writeOnce_iff`): `Verifiable` at the identity commitment, which needs no
  admissibility hypothesis.

An exact admission check, one that admits precisely the records where the
claim holds, is a certifier: `Enforceable` and `Certifiable` are the same
data, rearranged (`enforceable_iff_certifiable`). -/

/-- An admission check `Chk` is sound for `φ`: it admits no record where `φ`
    fails, in any context. -/
def Sound {W : Type} (Chk : R → W → Prop) (φ : R → X → Prop) : Prop :=
  ∀ w t, Chk w t → ∀ ξ, φ w ξ

/-- An admission check `Chk` is permissive for `φ`: it refuses no record
    where `φ` holds. -/
def Permissive {W : Type} (Chk : R → W → Prop) (φ : R → X → Prop) : Prop :=
  ∀ w ξ, φ w ξ → ∃ t, Chk w t

/-- `φ` is enforceable at `S`: some admission check in `S` is sound and
    permissive. -/
def Enforceable (S : Stratum.{u}) (eR : S.Enc R) (φ : R → X → Prop) : Prop :=
  ∃ (W : Type) (eW : S.Enc W) (Chk : R → W → Prop),
    S.Dec (S.prod eR eW) (fun p => Chk p.1 p.2) ∧ Sound Chk φ ∧ Permissive Chk φ

/-- **An exact admission check is a certifier.** A sound and permissive
    admission check at `S` exists iff `φ` is certifiable at `S` — the same
    data, rearranged. Not a clause of the law itself. -/
theorem enforceable_iff_certifiable (eR : S.Enc R) (φ : R → X → Prop) :
    Enforceable S eR φ ↔ Certifiable S eR φ := by
  constructor
  · rintro ⟨W, eW, Chk, hD, hs, hp⟩
    exact ⟨W, eW, Chk, hD, fun w ξ => ⟨hp w ξ, fun ⟨t, ht⟩ => hs w t ht ξ⟩⟩
  · rintro ⟨W, eW, Chk, hD, h⟩
    exact ⟨W, eW, Chk, hD, fun w t ht ξ => (h w ξ).mpr ⟨t, ht⟩, fun w ξ hφ => (h w ξ).mp hφ⟩

/-- **Admission, checked once.** A single admission check — one that admits
    every `φ`-record, and whose admission keeps `φ` at every later record
    with no further check — exists in `S` iff `φ` is certifiable at `S` and
    monotone over `G`: `Verifiable` at the identity commitment, over `G`
    itself, at every stratum. The law's checked-once clause. -/
theorem writeOnce_iff (G : Growth R) (eR : S.Enc R) (φ : R → X → Prop) :
    Verifiable S eR id G.grow φ ↔ Certifiable S eR φ ∧ Monotone G φ := by
  constructor
  · intro h
    refine ⟨?_, h.monotone⟩
    obtain ⟨⟨P, eP, V, hD, hc⟩, hs⟩ := h
    exact ⟨P, eP, V, hD, fun w ξ => ⟨hc w ξ, fun ⟨t, ht⟩ => hs w t ht w ξ (G.refl w)⟩⟩
  · rintro ⟨⟨W, eW, Chk, hD, h⟩, hm⟩
    exact ⟨⟨W, eW, Chk, hD, fun w ξ hφ => (h w ξ).mp hφ⟩,
      fun w t ht w' ξ hg => hm w w' ξ ((h w ξ).mpr ⟨t, ht⟩) hg⟩

/-- **No exact admission check without certifiability.** Where `φ` is not
    certifiable at `S`, no admission check at `S` is both sound and
    permissive — the contrapositive of `enforceable_iff_certifiable`. -/
theorem not_enforceable_of_not_certifiable (eR : S.Enc R) (φ : R → X → Prop)
    (h : ¬ Certifiable S eR φ) : ¬ Enforceable S eR φ :=
  fun he => h ((enforceable_iff_certifiable eR φ).mp he)

/-! ## The verifier the reverse leg builds -/

section Verifier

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

end Verifier

/-! ## The characterization -/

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

/-- **The characterization, from Admission.** The same statement, reached by
    changing the commitment: under the closure, the admissible commitment
    function and the decided extension check, a scheme over the commitment is
    one over the record itself and back, and over the record itself the
    characterization is Admission (`writeOnce_iff`). One way, the verifier is
    read at the record's commitment; the other, it is the enduring verifier
    whose checker is the scheme over the record, sound by monotonicity. It is
    kept beside the characterization rather than as its proof: the law
    registry charges a law that uses the characterization by what the
    characterization's own proof reaches, and this route reaches Admission
    where the direct proof reaches Certifiability (`Checks.Laws`). -/
theorem characterization_of_writeOnce (hS : S.Closed) {G : Growth R} {Comm : Type}
    {eR : S.Enc R} {eC : S.Enc Comm} (Γ : Commitment G Comm) (eπ : S.Enc Γ.VCProof)
    (hC : S.Fn eR eC Γ.C)
    (hVC : S.Dec (S.prod eC (S.prod eC eπ)) (fun p => Γ.VC p.1 p.2.1 p.2.2))
    (φ : R → X → Prop) :
    Verifiable S eC Γ.C G.grow φ ↔ Certifiable S eR φ ∧ Monotone G φ := by
  refine Iff.trans ⟨fun ⟨s, hs⟩ => ?_, fun ⟨s, hs⟩ => ?_⟩ (writeOnce_iff G eR φ)
  · exact ⟨⟨s.Proof, s.eP, fun w c => s.V (Γ.C w) c,
      hS.dec_comp s.dec (hS.fn_pair (hS.fn_comp hC hS.fn_fst) hS.fn_snd), s.complete⟩, hs⟩
  · have hm : Monotone G φ := Verifiable.monotone ⟨s, hs⟩
    have hChk : ∀ w ξ, φ w ξ ↔ ∃ c, s.V w c :=
      fun w ξ => ⟨s.complete w ξ, fun ⟨c, hc⟩ => hs w c hc w ξ (G.refl w)⟩
    refine ⟨⟨R × s.Proof × Γ.VCProof, S.prod eR (S.prod s.eP eπ), enduringVerifier Γ s.V, ?_,
      fun w ξ h => ?_⟩, enduringVerifier_sound Γ hChk hm⟩
    · exact hS.dec_and
        (hS.dec_comp (f := fun p : Comm × (R × s.Proof × Γ.VCProof) => (p.2.1, p.2.2.1))
          s.dec (hS.fn_pair (hS.fn_comp hS.fn_fst hS.fn_snd)
            (hS.fn_comp hS.fn_fst (hS.fn_comp hS.fn_snd hS.fn_snd))))
        (hS.dec_comp
          (f := fun p : Comm × (R × s.Proof × Γ.VCProof) => (Γ.C p.2.1, p.1, p.2.2.2))
          hVC (hS.fn_pair (hS.fn_comp hC (hS.fn_comp hS.fn_fst hS.fn_snd))
            (hS.fn_pair hS.fn_fst (hS.fn_comp hS.fn_snd (hS.fn_comp hS.fn_snd hS.fn_snd)))))
    · obtain ⟨c, hc⟩ := s.complete w ξ h
      obtain ⟨π, hπ⟩ := Γ.complete w w (G.refl w)
      exact ⟨(w, c, π), hc, hπ⟩

/-! ## The snapshot leg: the characterization at the discrete growth -/

/-- The discrete growth: a record grows only into itself. -/
def discrete (R : Type) : Growth R := ⟨Eq, fun _ => rfl⟩

/-- An injective commitment function is a commitment to the discrete growth,
    with equality of committed values as its extension check. -/
def eqCommitment {Comm : Type} (C : R → Comm) (hbind : ∀ w w', C w = C w' → w = w') :
    Commitment (discrete R) Comm where
  C := C
  VCProof := Comm
  VC h₀ h _ := h₀ = h
  sound w₀ w _ h := hbind w₀ w h
  complete w₀ w h := ⟨C w₀, by subst h; rfl⟩

/-- **The snapshot leg.** For an injective commitment function admissible in a
    closed stratum `S` whose equality on commitments `S` decides, a claim has a
    snapshot scheme in `S` iff it is certifiable in `S`. It is the
    characterization at the discrete growth (`eqCommitment`), where every
    claim is monotone. -/
theorem snapshot (hS : S.Closed) {Comm : Type} {eR : S.Enc R} {eC : S.Enc Comm}
    (C : R → Comm) (hbind : ∀ w w', C w = C w' → w = w') (hC : S.Fn eR eC C)
    (hEq : S.Dec (S.prod eC eC) (fun p => p.1 = p.2)) (φ : R → X → Prop) :
    Verifiable S eC C Eq φ ↔ Certifiable S eR φ :=
  (characterization hS (eqCommitment C hbind) eC hC
      (hS.dec_comp (f := fun p : Comm × (Comm × Comm) => (p.1, p.2.1)) hEq
        (hS.fn_pair hS.fn_fst (hS.fn_comp hS.fn_fst hS.fn_snd))) φ).trans
    ⟨And.left, fun h => ⟨h, fun _ _ _ hφ hg => hg ▸ hφ⟩⟩

/-! ## Certifiability, read -/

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
of that shape over these parameters exists. -/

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

/-! ## The order of failure

The gate, the snapshot leg and the characterization share a nesting:
determination gates everything, certifiability additionally gates snapshot
verification, monotonicity additionally gates enduring verification.
`failureMode` checks the three conditions in that order and returns the first
that fails, at any stratum over any growth. It stops at the first failure, so
it merges "not certifiable" with "neither": its outcomes are four, and the
five verification classes are `unique_fibred`'s. It reads `Factor` as a chain;
what a claim owes reads it as a set, and the two readings are not merged. -/

section FailureMode

variable (S : Stratum.{u}) (eR : S.Enc R) (G : Growth R)

open Classical in
/-- **`failureMode S eR G φ`**: the least condition that fails for `φ`, at the
    stratum `S` over records growing by `G`, `none` when all three hold.
    `Determined`, `Certifiable`, and `Monotone` carry no `Decidable` instance
    in general, so the branching goes through `Classical.propDecidable`. -/
noncomputable def failureMode (φ : R → X → Prop) : Option Factor :=
  if Determined φ then
    if Certifiable S eR φ then
      if Monotone G φ then none else some .monotonicity
    else some .certifiability
  else some .determination

/-- **The four ways `failureMode` can land**, read off its own `ite`
    nesting. Every theorem below case-splits on this rather than re-unfolding
    `failureMode` itself. -/
theorem failureMode_cases (φ : R → X → Prop) :
    (¬ Determined φ ∧ failureMode S eR G φ = some .determination) ∨
    (Determined φ ∧ ¬ Certifiable S eR φ ∧
      failureMode S eR G φ = some .certifiability) ∨
    (Certifiable S eR φ ∧ ¬ Monotone G φ ∧
      failureMode S eR G φ = some .monotonicity) ∨
    (Certifiable S eR φ ∧ Monotone G φ ∧ failureMode S eR G φ = none) := by
  unfold failureMode
  by_cases hd : Determined φ
  · by_cases hc : Certifiable S eR φ
    · by_cases hm : Monotone G φ
      · exact Or.inr (Or.inr (Or.inr ⟨hc, hm, by rw [if_pos hd, if_pos hc, if_pos hm]⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨hc, hm, by rw [if_pos hd, if_pos hc, if_neg hm]⟩))
    · exact Or.inr (Or.inl ⟨hd, hc, by rw [if_pos hd, if_neg hc]⟩)
  · exact Or.inl ⟨hd, by rw [if_neg hd]⟩

variable {S eR G}

/-- **Base case.** Once `failureMode` reaches `.determination`, no verifier of
    either soundness flavor exists, at the stratum or any other, over any
    commitment function: a verifier sound along any reflexive relation —
    equality for the snapshot, the growth for endurance — forces
    determination (`Verifiable.determined`). -/
theorem failureMode_determination_no_scheme {Comm : Type} {eC : S.Enc Comm} (C : R → Comm)
    {reach : R → R → Prop} (hrefl : ∀ w, reach w w) {φ : R → X → Prop}
    (h : failureMode S eR G φ = some .determination) :
    ¬ Verifiable S eC C reach φ := by
  rcases failureMode_cases S eR G φ with ⟨hnd, _⟩ | ⟨_, _, heq⟩ | ⟨_, _, heq⟩ | ⟨_, _, heq⟩
  · exact fun hv => hnd (hv.determined hrefl)
  · exact absurd (h.symm.trans heq) (by decide)
  · exact absurd (h.symm.trans heq) (by decide)
  · exact absurd (h.symm.trans heq) (by decide)

/-- **Snapshot level.** A snapshot verifier exists iff `failureMode` has not
    stopped at `.determination` or `.certifiability` — i.e. is `none` or
    `.monotonicity`, the one condition snapshot verification never depends
    on. Exactly `snapshot`, repackaged through `failureMode`. -/
theorem failureMode_le_certifiability_iff (hS : S.Closed) {Comm : Type} {eC : S.Enc Comm}
    (C : R → Comm) (hbind : ∀ w w', C w = C w' → w = w') (hC : S.Fn eR eC C)
    (hEq : S.Dec (S.prod eC eC) (fun p => p.1 = p.2)) (φ : R → X → Prop) :
    (failureMode S eR G φ = none ∨ failureMode S eR G φ = some .monotonicity) ↔
      Verifiable S eC C Eq φ := by
  rw [snapshot hS C hbind hC hEq φ]
  rcases failureMode_cases S eR G φ with ⟨hnd, heq⟩ | ⟨_, hnc, heq⟩ | ⟨hc, _, heq⟩ | ⟨hc, _, heq⟩
  · rw [heq]
    exact ⟨fun h => absurd h (by decide), fun hc => absurd hc.determined hnd⟩
  · rw [heq]
    exact ⟨fun h => absurd h (by decide), fun hc => absurd hc hnc⟩
  · rw [heq]
    exact ⟨fun _ => hc, fun _ => Or.inr rfl⟩
  · rw [heq]
    exact ⟨fun _ => hc, fun _ => Or.inl rfl⟩

/-- **Enduring level.** An enduring verifier exists iff every gate passes —
    `failureMode` is `none`. Exactly `characterization`, repackaged
    through `failureMode`. -/
theorem failureMode_eq_none_iff (hS : S.Closed) {Comm : Type} {eC : S.Enc Comm}
    (Γ : Commitment G Comm) (eπ : S.Enc Γ.VCProof) (hC : S.Fn eR eC Γ.C)
    (hVC : S.Dec (S.prod eC (S.prod eC eπ)) (fun p => Γ.VC p.1 p.2.1 p.2.2))
    (φ : R → X → Prop) :
    failureMode S eR G φ = none ↔ Verifiable S eC Γ.C G.grow φ := by
  rw [characterization hS Γ eπ hC hVC φ]
  rcases failureMode_cases S eR G φ with ⟨hnd, heq⟩ | ⟨_, hnc, heq⟩ | ⟨_, hnm, heq⟩ | ⟨hc, hm, heq⟩
  · rw [heq]
    exact ⟨fun h => absurd h (by decide), fun ⟨hc, _⟩ => absurd hc.determined hnd⟩
  · rw [heq]
    exact ⟨fun h => absurd h (by decide), fun ⟨hc, _⟩ => absurd hc hnc⟩
  · rw [heq]
    exact ⟨fun h => absurd h (by decide), fun ⟨_, hm⟩ => absurd hm hnm⟩
  · rw [heq]
    exact ⟨fun _ => ⟨hc, hm⟩, fun _ => rfl⟩

end FailureMode

/-! ## The two constructions, at the oracle

The schemes the reverse legs build, named at the oracle and over any growth,
where their verifiers need no encoding: the snapshot construction, whose
certificate is a record and a checker witness, and the enduring construction,
whose certificate is an anchor record, a checker witness and an extension
proof. The existence of a sound scheme is `Verifiable` by definition, so a
scheme sound along the growth is an enduring verification, and one sound
along equality a snapshot verification, with nothing to prove. -/

section Read

variable {S : Stratum.{u}} {Comm : Type} {eC : S.Enc Comm} {C : R → Comm} {φ : R → X → Prop}

/-- A snapshot-sound scheme forces `φ` to be determined: the collapse at
    equality. -/
theorem SnapshotSound.determined {s : Scheme S eC C φ}
    (hsound : SnapshotSound s) : Determined φ :=
  Verifiable.determined (fun _ => rfl) ⟨s, hsound⟩

/-- Enduring soundness implies snapshot soundness, by reflexivity of growth. -/
theorem enduringSound_snapshotSound {G : Growth R}
    {s : Scheme S eC C φ} (h : EnduringSound G s) : SnapshotSound s :=
  fun w c hacc w' ξ hw => h w c hacc w' ξ (hw ▸ G.refl w)

end Read

section Constructions

variable {G : Growth R} {Comm : Type}

/-- The enduring construction: the certificate is an anchor record, a checker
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

/-- The enduring construction is enduring-sound for a monotone claim
    (`enduringVerifier_sound`). -/
theorem enduringScheme_enduringSound (Γ : Commitment G Comm) (φ : R → X → Prop)
    (hm : Monotone G φ) (Cert : Type) (Chk : R → Cert → Prop)
    (hChk : ∀ w ξ, φ w ξ ↔ ∃ t, Chk w t) :
    EnduringSound G (enduringScheme Γ φ Cert Chk hChk) :=
  enduringVerifier_sound Γ hChk hm

end Constructions

end Factoring

/-! ## An instance of Admission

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
