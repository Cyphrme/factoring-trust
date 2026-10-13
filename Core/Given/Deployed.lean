import Core.Given.Signature

/-!
# Core.Given.Deployed — the deployed commitment, and what growth forces

**Rank: the given (1).** It reads the foundation: the commitment
(`Commitment`), cohesion (`Cohesive`, `Commitment.cohesive`), the anchor
construction (`enduringVerifier`) and the characterization over a
commitment function (`verifiable_iff_certifiable_monotone`,
`certifiable_iff_det_given_at`). It contributes the deployed object as a
theorem, not a premise: an extension check exact for the growth is
the grant's form at a transitive growth (`deployed_instance`), and the
characterization holds over such a commitment, in the form the deployed
verifier takes (`characterization`, `characterization_given`). The results
here are theorems about the commitment's kernel, binding, the certified
relation and collision extraction.

The verdict reads a commitment function and asks of it one grant, cohesion
along the reach (`Cohesive`). A deployment holds more, a commitment
(`Commitment`): the function with an extension check sound and complete for
the growth. This module shows what the growth forces of a commitment, and
places it in the model (`Core.Given.Signature`, the binding,
commitment-function and extension-check rows).

* **The kernel.** Records a commitment identifies have the same growth
  neighbourhoods (`ker_nbhd`), and in particular each grows into the other
  (`Commitment.ker'`). For a preorder, the commitment is the record up to
  mutual growth; in general, up to neighbourhood equivalence (`NbhdEq`).
  Conversely, any function identifying only neighbourhood-equivalent records
  admits a complete and sound extension check, so this is exactly what an
  exact check asks of a commitment function (`commitment_iff_ker_nbhd`).
  Cohesion asks less, and the two meet at a transitive growth.
* **Binding, exactly where growth separates records.** For a preorder,
  binding is forced exactly where growth is antisymmetric
  (`binding_iff_antisymm`). That is the preorder form of the general theorem:
  for any reflexive growth, every commitment binds exactly when
  neighbourhood-equivalent records are equal, since the neighbourhood
  quotient is itself a commitment (`nbhdCommitment`,
  `binding_iff_nbhd_separates`). Separation is strictly weaker than
  antisymmetry: the triad's growth separates records without being
  antisymmetric (`triadGrowth_not_antisymm`, `every_commitment_binds`).
* **Binding, from uniform soundness.** A commitment function that admits a
  snapshot verifier for every determined claim is injective, whatever the
  growth (`binding_of_uniform_snapshot`, in `Core.Given.Cohesion`).
  Uniformity does the work: a commitment sound for some claims need not be
  injective, which is the deployed situation, a Merkle root sound for
  inclusion and consistency under collision resistance.
* **What erasing growth costs.** Where growth may take any record to any
  other (`totalGrowth`), binding is not forced: the constant commitment is a
  commitment to it (`constCommitment`), and over it no snapshot verifier
  exists for a claim that tells two records apart, at any stratum
  (`snapshot_needs_binding`). The snapshot repair then costs a binding
  commitment.
* **The certified relation, without extension soundness.** An extension check
  not assumed sound for `G` still makes `C` a commitment, to the relation it
  certifies rather than to `G` itself (`certifiedGrowth`,
  `certifiedCommitment`); that relation only contains more than the true
  growth (`grow_le_certifiedGrowth`), so a forged extension costs
  monotonicity alone, read over it (`monotone_of_certifiedGrowth`).
* **Collision extraction.** Replaying a verifier against a commitment function
  not assumed injective, acceptance yields the claim or a collision
  (`collision_extraction_reduction`), and an extension certificate that
  carries its preimages yields the growth or a collision
  (`preimageVC_soundness_up_to_collision`). Read through the enduring verifier
  for a monotone claim, an accepted certificate at which the claim fails
  carries a collision the reach can tell apart
  (`enduring_sound_or_distinguishable_collision`). A collision-free function
  is a commitment (`collisionCommitment`). A hash is not a `Commitment`, and
  the reduction's reach is the hypothesis-free statements, which never mention
  one.
* **The deployed instance** (`deployed_instance`). An exact check supplies
  the grant; at a transitive growth, as at a log, the grant forces one to
  exist; the anchor construction run with it accepts exactly the claim; and
  run with the preimage-carrying check over any function, every failure
  carries a collision the reach can tell apart.
-/

namespace Factoring

universe u

/-! ## The kernel -/

section Kernel

variable {R Comm : Type} {G : Growth R}

/-- **The kernel.** Records a commitment identifies have the same growth
    neighbourhoods on both sides: whatever grows into one grows into the
    other, and whatever one grows into, so does the other. Completeness gives
    each growth a proof, which the collision presents as a proof about the
    other record, and soundness reads it as growth. -/
theorem ker_nbhd (Γ : Commitment G Comm) {w w' : R} (h : Γ.C w = Γ.C w') :
    (∀ v, G.grow v w ↔ G.grow v w') ∧ (∀ v, G.grow w v ↔ G.grow w' v) := by
  refine ⟨fun v => ⟨fun hg => ?_, fun hg => ?_⟩, fun v => ⟨fun hg => ?_, fun hg => ?_⟩⟩
  · obtain ⟨π, hπ⟩ := Γ.complete v w hg; exact Γ.sound v w' π (h ▸ hπ)
  · obtain ⟨π, hπ⟩ := Γ.complete v w' hg; exact Γ.sound v w π (h ▸ hπ)
  · obtain ⟨π, hπ⟩ := Γ.complete w v hg; exact Γ.sound w' v π (h ▸ hπ)
  · obtain ⟨π, hπ⟩ := Γ.complete w' v hg; exact Γ.sound w v π (h ▸ hπ)

/-- **The kernel lies in mutual growth.** Records a commitment identifies grow
    into each other: each grows into itself, so by `ker_nbhd` into the
    other. -/
theorem Commitment.ker' (Γ : Commitment G Comm) (w w' : R) (h : Γ.C w = Γ.C w') :
    G.grow w w' ∧ G.grow w' w :=
  let ⟨hin, hout⟩ := ker_nbhd Γ h
  ⟨(hin w).mp (G.refl w), (hout w).mp (G.refl w)⟩

end Kernel

/-! ## Binding, exactly where growth separates records -/

section Binding

variable {R : Type}

/-- Two records are neighbourhood-equivalent: the same records grow into
    each, and each grows into the same records. -/
def NbhdEq (G : Growth R) (w w' : R) : Prop :=
  (∀ v, G.grow v w ↔ G.grow v w') ∧ (∀ v, G.grow w v ↔ G.grow w' v)

/-- **The neighbourhood quotient is a commitment**, for any reflexive growth:
    commit a record to the records that grow into it and the records it grows
    into, and certify growth by naming two representatives that grow. A
    representative has its record's neighbourhoods, so its growth is the
    record's; no transitivity is used. It identifies exactly the
    neighbourhood-equivalent records. -/
def nbhdCommitment (G : Growth R) : Commitment G ((R → Prop) × (R → Prop)) where
  C w := (fun v => G.grow v w, fun v => G.grow w v)
  VCProof := R × R
  VC h₀ h p := (fun v => G.grow v p.1, fun v => G.grow p.1 v) = h₀ ∧
    (fun v => G.grow v p.2, fun v => G.grow p.2 v) = h ∧ G.grow p.1 p.2
  sound a b p := by
    rintro ⟨h₀, h, hg⟩
    have e1 : G.grow p.1 p.2 = G.grow a p.2 := congrFun (congrArg Prod.snd h₀) p.2
    have e2 : G.grow a p.2 = G.grow a b := congrFun (congrArg Prod.fst h) a
    exact e2 ▸ e1 ▸ hg
  complete a b hg := ⟨(a, b), rfl, rfl, hg⟩

/-- **An exact extension check, exactly.** A commitment function `κ` admits an
    extension check complete and sound for a reflexive growth `G` exactly
    when the records it identifies are neighbourhood-equivalent: whatever
    grows into one grows into the other, and whatever one grows into, so
    does the other. Equivalently, whether one record grows into another
    depends only on their two commitments. Forward is `ker_nbhd`. Back, the
    check accepts two commitments when some records carrying them grow, one
    into the other: it is complete because every growth is such a pair, and
    sound because a record committed alongside a growing pair has that
    pair's neighbourhoods, so its growth is the pair's. No transitivity is
    used; the neighbourhood quotient (`nbhdCommitment`) is the case where
    `κ` is the map to neighbourhoods.

    So an exact check asks of `κ` only that it identify records the reach
    cannot tell apart, and nothing of how the check is computed. That is
    more than the first grant, cohesion, which such a `κ` meets
    (`Commitment.cohesive`) and which asks the same at a transitive growth
    (`deployed_instance`). -/
theorem commitment_iff_ker_nbhd (G : Growth R) {Comm : Type} (κ : R → Comm) :
    (∃ Γ : Commitment G Comm, Γ.C = κ) ↔
      ∀ w w', κ w = κ w' → NbhdEq G w w' := by
  constructor
  · rintro ⟨Γ, rfl⟩ w w' h
    exact ker_nbhd Γ h
  · intro hk
    refine ⟨{ C := κ, VCProof := R × R
              VC := fun h₀ h p => κ p.1 = h₀ ∧ κ p.2 = h ∧ G.grow p.1 p.2
              sound := ?_,
              complete := fun a b hg => ⟨(a, b), rfl, rfl, hg⟩ }, rfl⟩
    rintro a b p ⟨h₀, h, hg⟩
    have ha := hk p.1 a h₀
    have hb := hk p.2 b h
    exact (hb.1 a).mp ((ha.2 p.2).mp hg)

/-- **Binding is forced exactly where growth separates records by their
    neighbourhoods**, for any reflexive growth. If neighbourhood-equivalent
    records are equal, every commitment binds, since the records it
    identifies are neighbourhood-equivalent (`ker_nbhd`). Conversely, the
    neighbourhood quotient (`nbhdCommitment`) is a commitment identifying any
    two neighbourhood-equivalent records, so if every commitment binds, they
    are equal. Separation is strictly weaker than antisymmetry: the triad's
    growth separates records without being antisymmetric
    (`triadGrowth_not_antisymm`, `every_commitment_binds`). -/
theorem binding_iff_nbhd_separates (G : Growth R) :
    (∀ (Comm : Type) (Γ : Commitment G Comm), ∀ w w', Γ.C w = Γ.C w' → w = w') ↔
      ∀ w w', NbhdEq G w w' → w = w' :=
  ⟨fun hbind w w' ⟨hin, hout⟩ => hbind _ (nbhdCommitment G) w w'
      (Prod.ext (funext fun v => propext (hin v)) (funext fun v => propext (hout v))),
   fun hsep _ Γ w w' h => hsep w w' (ker_nbhd Γ h)⟩

/-- At a preorder, neighbourhood equivalence is mutual growth: reflexivity
    gives mutual growth from equal neighbourhoods, and transitivity gives
    equal neighbourhoods from mutual growth. -/
theorem nbhdEq_iff_mutual (G : Growth R)
    (htrans : ∀ a b c, G.grow a b → G.grow b c → G.grow a c) (w w' : R) :
    NbhdEq G w w' ↔ (G.grow w w' ∧ G.grow w' w) :=
  ⟨fun ⟨hin, hout⟩ => ⟨(hin w).mp (G.refl w), (hout w).mp (G.refl w)⟩,
   fun ⟨h₁, h₂⟩ => ⟨fun _ => ⟨fun h => htrans _ _ _ h h₁, fun h => htrans _ _ _ h h₂⟩,
     fun _ => ⟨fun h => htrans _ _ _ h₂ h, fun h => htrans _ _ _ h₁ h⟩⟩⟩

/-- **Binding is forced exactly where growth is antisymmetric**, for a
    preorder: there neighbourhood equivalence is mutual growth
    (`nbhdEq_iff_mutual`), so this is `binding_iff_nbhd_separates`. -/
theorem binding_iff_antisymm (G : Growth R)
    (htrans : Transitive G.grow) :
    (∀ (Comm : Type) (Γ : Commitment G Comm), ∀ w w', Γ.C w = Γ.C w' → w = w') ↔
      ∀ w w', G.grow w w' → G.grow w' w → w = w' :=
  (binding_iff_nbhd_separates G).trans
    ⟨fun h w w' h₁ h₂ => h w w' ((nbhdEq_iff_mutual G htrans w w').mpr ⟨h₁, h₂⟩),
     fun h w w' he => let ⟨h₁, h₂⟩ := (nbhdEq_iff_mutual G htrans w w').mp he; h w w' h₁ h₂⟩

end Binding

/-! ## Binding without antisymmetry: the triad -/

/-- Three records. -/
inductive Triad where
  | a
  | b
  | c
  deriving DecidableEq

/-- A reflexive growth on three records that is neither transitive nor
    antisymmetric: `a` and `b` grow into each other, `b` grows into `c`, and
    `a` does not. -/
def triadGrowth : Growth Triad :=
  ⟨fun x y => x = y ∨ (x = .a ∧ y = .b) ∨ (x = .b ∧ y = .a) ∨ (x = .b ∧ y = .c),
   fun _ => Or.inl rfl⟩

/-- The triad's growth is not antisymmetric: `a` and `b` grow into each other
    and are distinct. It is the witness that separating records by their
    neighbourhoods is strictly weaker than antisymmetry, so the preorder form
    of binding (`binding_iff_antisymm`) needs its transitivity. -/
theorem triadGrowth_not_antisymm :
    triadGrowth.grow .a .b ∧ triadGrowth.grow .b .a ∧ Triad.a ≠ Triad.b :=
  ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), by decide⟩

/-- **Every commitment to the triad binds**, though its growth is not
    antisymmetric: `a` and `b` grow into each other but have different growth
    neighbourhoods (`b` grows into `c`, `a` does not), so the triad's growth
    separates records (`binding_iff_nbhd_separates`). -/
theorem every_commitment_binds {Comm : Type} (Γ : Commitment triadGrowth Comm) :
    ∀ x y, Γ.C x = Γ.C y → x = y :=
  (binding_iff_nbhd_separates triadGrowth).mpr (fun x y ⟨hin, hout⟩ => by
    cases x <;> cases y <;> first
      | rfl
      | (exfalso; have := (hout .c); simp [triadGrowth] at this; done)
      | (exfalso; have := (hin .a); simp [triadGrowth] at this; done)) _ Γ

/-! ## Growth that may erase, where binding is not forced -/

/-- Growth where any record can become any other. -/
def totalGrowth (R : Type) : Growth R := ⟨fun _ _ => True, fun _ => trivial⟩

/-- The constant commitment is a sound and complete commitment to total
    growth: binding is not forced there. -/
def constCommitment (R : Type) : Commitment (totalGrowth R) Unit where
  C _ := ()
  VCProof := Unit
  VC _ _ _ := True
  sound _ _ _ _ := trivial
  complete _ _ _ := ⟨(), trivial⟩

/-- **The snapshot repair needs binding**, which erasing growth does not
    force: over the constant commitment to total growth, a claim that tells
    two records apart has no snapshot verifier, at any stratum. -/
theorem snapshot_needs_binding {R : Type} {S : Stratum.{u}} (eC : S.Enc Unit) {w₀ w₁ : R}
    (hne : w₁ ≠ w₀) :
    ¬ Verifiable S eC (constCommitment R).C Eq (fun (w : R) (_ : Unit) => w = w₀) := by
  rintro ⟨s, hs⟩
  obtain ⟨c, hv⟩ := s.complete w₀ () rfl
  exact hne (hs w₁ c hv w₁ () rfl)

/-! ## The certified relation, where the extension check's own soundness is dropped

What a commitment function is still a commitment *to*, once its extension
check `VC` is not assumed sound for the growth `G` it was meant to certify:
the relation `VC` actually certifies (`certifiedGrowth`), to which `C` is a
sound and complete commitment with no further hypothesis
(`certifiedCommitment`). That relation can only be larger than the true
growth (`grow_le_certifiedGrowth`), so a forged extension buys more growth,
never less, and the characterization's monotonicity over the certified
relation is strictly the stronger demand: it implies monotonicity over the
true growth (`monotone_of_certifiedGrowth`). A failed extension check is
therefore priced at monotonicity alone, the watcher's coordinate, and
nothing else of the characterization moves. -/

section Certified

variable {R Comm P : Type}

/-- The relation an extension check `VC` certifies between records, given
    that it certifies at least the growth it was built to check
    (`hcomp`). -/
def certifiedGrowth (C : R → Comm) (VC : Comm → Comm → P → Prop) (G : Growth R)
    (hcomp : ∀ w w', G.grow w w' → ∃ π, VC (C w) (C w') π) : Growth R :=
  ⟨fun w w' => ∃ π, VC (C w) (C w') π, fun w => hcomp w w (G.refl w)⟩

/-- **Without extension soundness, `C` still commits** — to `certifiedGrowth`,
    not to `G`: its own extension check is sound and complete for the
    relation it certifies by construction. -/
def certifiedCommitment (C : R → Comm) (VC : Comm → Comm → P → Prop) (G : Growth R)
    (hcomp : ∀ w w', G.grow w w' → ∃ π, VC (C w) (C w') π) :
    Commitment (certifiedGrowth C VC G hcomp) Comm where
  C := C
  VCProof := P
  VC := VC
  sound := fun _ _ π h => ⟨π, h⟩
  complete := fun _ _ h => h

/-- **The certified relation only grows larger.** Every true growth is
    certified: a forged extension can add pairs `VC` wrongly accepts, never
    remove a pair `G` already related. -/
theorem grow_le_certifiedGrowth (C : R → Comm) (VC : Comm → Comm → P → Prop) (G : Growth R)
    (hcomp : ∀ w w', G.grow w w' → ∃ π, VC (C w) (C w') π) (w w' : R) (h : G.grow w w') :
    (certifiedGrowth C VC G hcomp).grow w w' :=
  hcomp w w' h

/-- **A forgery costs only monotonicity.** Monotone over the (possibly
    larger) certified relation, a claim is monotone over the true growth:
    the extension check's unsoundness can only ask monotonicity to cover
    more ground, never less. -/
theorem monotone_of_certifiedGrowth {X : Type} (C : R → Comm) (VC : Comm → Comm → P → Prop)
    (G : Growth R) (hcomp : ∀ w w', G.grow w w' → ∃ π, VC (C w) (C w') π) (φ : R → X → Prop)
    (h : Monotone (certifiedGrowth C VC G hcomp) φ) : Monotone G φ :=
  fun w w' ξ hφ hg => h w w' ξ hφ (hcomp w w' hg)

end Certified

/-! ## Collision extraction

The snapshot verifier replayed against an **arbitrary** commitment function
`Cw`, not assumed injective: acceptance forces either a genuine witness at
exactly the claimed record, or a collision. A concrete effective instance
discharges this pattern instead of assuming extension soundness outright.
An extension certificate that carries the records it claims as preimages is
checkable the same way, one order up. A Merkle extension path is claimed,
not mechanized here, to be this certificate with its preimages compressed
away. For a (root, size) commitment, append-only and binding follow from
collision resistance, proved in sketch by M. Chase and S. Meiklejohn
(*Transparency overlays and applications*, CCS 2016, App. B.2, Thm. B.2)
at their own append-proof format (maximal completed subtrees), not RFC
9162's consistency proof; Barbosa et al. (ASIACRYPT 2024) machine-check
the inclusion-path analogue on balanced trees. -/

section Collision

variable {R Comm : Type}

/-- `Cw` has no collision: it is genuinely injective. The hypothesis a concrete
    effective-stratum construction discharges instead of assuming outright. -/
def NoCollision (Cw : R → Comm) : Prop := ∀ w w', Cw w = Cw w' → w = w'

/-- The collision-extraction reduction: replaying the snapshot `(w, t)` witness/checker
    verifier against an arbitrary (not-assumed-binding) `Cw`, an accepting `(w', t)`
    against target `target` either exhibits a genuine witness for `target`
    itself (`w' = target`) or a `Cw`-collision between `w'` and `target`. No
    cryptographic hypothesis is needed for this shape; `NoCollision` only becomes
    load-bearing once it is composed with a scheme's soundness obligation. -/
theorem collision_extraction_reduction (Cw : R → Comm)
    (Cert : Type) (Chk : R → Cert → Prop) (φ' : R → Prop)
    (hφ' : ∀ w, φ' w ↔ ∃ t, Chk w t) (target : R) (c : R × Cert)
    (hacc : Cw c.1 = Cw target ∧ Chk c.1 c.2) :
    φ' target ∨ (c.1 ≠ target ∧ Cw c.1 = Cw target) := by
  obtain ⟨heq, hchk⟩ := hacc
  by_cases hc : c.1 = target
  · left
    rw [hφ']
    exact ⟨c.2, hc ▸ hchk⟩
  · right
    exact ⟨hc, heq⟩

/-- Under `NoCollision Cw`, the reduction's right disjunct is impossible, so
    acceptance forces the genuine witness: no forgery without a collision. -/
theorem collision_extraction_reduction_of_noCollision (Cw : R → Comm)
    (Cert : Type) (Chk : R → Cert → Prop) (φ' : R → Prop)
    (hφ' : ∀ w, φ' w ↔ ∃ t, Chk w t) (hnc : NoCollision Cw) (target : R)
    (c : R × Cert) (hacc : Cw c.1 = Cw target ∧ Chk c.1 c.2) : φ' target := by
  rcases collision_extraction_reduction Cw Cert Chk φ' hφ' target c hacc with h | ⟨hne, heq⟩
  · exact h
  · exact absurd (hnc c.1 target heq) hne

/-- The preimage-carrying extension certificate: `π = (v₀, v)` claims `v₀` and `v`
    as preimages of the two commitments, and that `v` grew from `v₀`. -/
def preimageVC (G : Growth R) (Cw : R → Comm) : Comm → Comm → R × R → Prop :=
  fun h₀ h π => Cw π.1 = h₀ ∧ Cw π.2 = h ∧ G.grow π.1 π.2

/-- Completeness of `preimageVC` for any `Cw`: a genuine growth certifies itself. -/
theorem preimageVC_completeness (G : Growth R) (Cw : R → Comm) (w₀ w : R)
    (hg : G.grow w₀ w) : ∃ π, preimageVC G Cw (Cw w₀) (Cw w) π :=
  ⟨(w₀, w), rfl, rfl, hg⟩

/-- Extension soundness up to a collision, for an **arbitrary** `Cw`, with no
    cryptographic hypothesis. Either the certified growth is genuine, or one of
    the certificate's two carried preimages collides with the record it is
    claimed to commit to. The collision is read off the certificate: this is an
    extractor, not an existence claim. -/
theorem preimageVC_soundness_up_to_collision (G : Growth R) (Cw : R → Comm) (w₀ w : R)
    (π : R × R) (hvc : preimageVC G Cw (Cw w₀) (Cw w) π) :
    G.grow w₀ w ∨ (π.1 ≠ w₀ ∧ Cw π.1 = Cw w₀) ∨ (π.2 ≠ w ∧ Cw π.2 = Cw w) := by
  obtain ⟨h₀, h, hg⟩ := hvc
  by_cases hv₀ : π.1 = w₀
  · by_cases hv : π.2 = w
    · exact Or.inl (by rw [← hv₀, ← hv]; exact hg)
    · exact Or.inr (Or.inr ⟨hv, h⟩)
  · exact Or.inr (Or.inl ⟨hv₀, h₀⟩)

/-- **An accepted certificate for a failing claim carries a collision the
    reach can tell apart.** Run the enduring verifier for a monotone claim
    with the preimage-carrying check over an arbitrary function `κ`, which
    is complete for every `κ`: it accepts a certificate `(x₀, t, (a, b))`
    at `κ x` when `t` checks the claim at the anchor `x₀` and `(a, b)` is a
    growth carried as preimages of `κ x₀` and `κ x`. If such a certificate
    is accepted while the claim fails at some `x'` grown from `x`, then one
    of the two carried preimages collides with its record under `κ` without
    being neighbourhood-equivalent to it, and the certificate's projections
    name which. Were both equivalent, `a` growing into `b` would make `x₀`
    grow into `b`, by their equal out-neighbourhoods, and then into `x`, by
    the equal in-neighbourhoods of `b` and `x`; the claim, checked at `x₀`,
    would then hold at `x` and at `x'` by monotonicity, twice. Growth is
    never composed, so no transitivity is assumed.

    This is the explicit reduction behind the deployed verifier's check. With
    `commitment_iff_ker_nbhd`, a check over `κ` can be sound exactly when
    `κ` identifies only records the reach cannot tell apart, and every
    failure of the enduring verifier is witnessed by such a collision in
    the certificate it accepted. At a log, where every commitment to the
    append order binds (`prefix_commitment_binds`) and so neighbourhood
    equivalence is equality, the collision is an ordinary one: an enduring
    verifier over a non-injective commitment is sound up to collisions. -/
theorem enduring_sound_or_distinguishable_collision {G : Growth R} {X W : Type}
    (κ : R → Comm) {Chk : R → W → Prop} {φ : R → X → Prop}
    (hChk : ∀ w ξ, φ w ξ ↔ ∃ t, Chk w t) (hm : Monotone G φ)
    (x₀ x x' : R) (t : W) (a b : R) (ξ : X)
    (hacc : Chk x₀ t ∧ preimageVC G κ (κ x₀) (κ x) (a, b))
    (hg : G.grow x x') (hfail : ¬ φ x' ξ) :
    (κ a = κ x₀ ∧ ¬ NbhdEq G a x₀) ∨ (κ b = κ x ∧ ¬ NbhdEq G b x) := by
  obtain ⟨ht, h₀, h₁, hab⟩ := hacc
  by_cases hA : NbhdEq G a x₀
  · by_cases hB : NbhdEq G b x
    · have hxb : G.grow x₀ x := (hB.1 x₀).mp ((hA.2 b).mp hab)
      have hx₀ := (hChk x₀ ξ).mpr ⟨t, ht⟩
      exact absurd (hm x x' _ (hm x₀ x _ hx₀ hxb) hg) hfail
    · exact Or.inr ⟨h₁, hB⟩
  · exact Or.inl ⟨h₀, hA⟩

/-- The commitment the reduction buys: every obligation `Commitment` imposes is
    *derived* from the single hypothesis `hnc`, none assumed of `Cw` separately.
    The extension check's soundness is the extraction above with its collision
    disjuncts closed by `hnc`. `hnc` cannot be weakened where growth is
    antisymmetric: there every commitment binds (`Commitment.ker'`), so no
    constructor can hand back a compressing one. -/
def collisionCommitment (G : Growth R) (Cw : R → Comm) (hnc : NoCollision Cw) :
    Commitment G Comm where
  C := Cw
  VCProof := R × R
  VC := preimageVC G Cw
  sound w₀ w π hvc := by
    rcases preimageVC_soundness_up_to_collision G Cw w₀ w π hvc with
      hx | ⟨hne, hc⟩ | ⟨hne, hc⟩
    · exact hx
    · exact absurd (hnc _ _ hc) hne
    · exact absurd (hnc _ _ hc) hne
  complete := preimageVC_completeness G Cw

/-! ## The deployed instance

The verdict asks of the commitment function only cohesion (`Cohesive`,
`characterization_cohesive`), and reads no extension check. A deployment
holds a commitment function with an extension check and runs the anchor
construction (`enduringVerifier`), whose checker's witness may be for an
earlier record than the present one. That is what the check adds:
incrementality. It does not add succinctness, which no statement here
measures; that comes from the format of the extension proofs.
`deployed_instance` places the object in the model: the check, when exact,
supplies the grant; at a transitive growth the grant forces an exact check
to exist; the anchor construction run with an exact check accepts exactly
the claim; and run with the preimage-carrying check over any function,
every failure carries a collision the reach can tell apart. -/

/-- **The deployed instance: the standard construction, forced by the
    abstract grant.** Fix a commitment function `κ` and a growth `G`.

    (i) If `κ` carries an extension check exact for `G`, it is cohesive
    along `G` (`Commitment.cohesive`): the deployed object meets the grant.
    (ii) At a transitive growth, the converse: a cohesive `κ` carries an
    exact extension check. Records `κ` identifies grow into each other, so
    they are neighbourhood-equivalent (`nbhdEq_iff_mutual`), and such a
    function admits the canonical check (`commitment_iff_ker_nbhd`). So
    along every transitive growth, the log's among them, the standard
    construction is exactly what the abstract grant asks, and only along a
    growth that is not transitive does an exact check ask more.
    (iii) The anchor construction run with an exact check accepts at a
    record exactly when a monotone claim it checks holds there
    (`enduringVerifier_accepts_iff_monotone`); at a closed stratum that
    decides the check this is the characterization through the commitment
    (`characterization_given`).
    (iv) Run instead with the preimage-carrying check over `κ`, complete for
    every `κ`, an accepted certificate at which the claim fails along growth
    carries a collision the reach can tell apart, read off the certificate
    (`enduring_sound_or_distinguishable_collision`). -/
theorem deployed_instance {G : Growth R} {X : Type} (κ : R → Comm) :
    ((∃ Γ : Commitment G Comm, Γ.C = κ) → Cohesive G κ) ∧
    (Transitive G.grow → Cohesive G κ → ∃ Γ : Commitment G Comm, Γ.C = κ) ∧
    (∀ Γ : Commitment G Comm, Γ.C = κ → ∀ {W : Type} {Chk : R → W → Prop}
      {φ : R → X → Prop}, (∀ w ξ, φ w ξ ↔ ∃ t, Chk w t) → Monotone G φ →
      ∀ w ξ, (∃ c, enduringVerifier Γ Chk (Γ.C w) c) ↔ φ w ξ) ∧
    (∀ {W : Type} {Chk : R → W → Prop} {φ : R → X → Prop},
      (∀ w ξ, φ w ξ ↔ ∃ t, Chk w t) → Monotone G φ →
      ∀ (x₀ x x' : R) (t : W) (a b : R) (ξ : X),
        Chk x₀ t ∧ preimageVC G κ (κ x₀) (κ x) (a, b) → G.grow x x' → ¬ φ x' ξ →
        (κ a = κ x₀ ∧ ¬ NbhdEq G a x₀) ∨ (κ b = κ x ∧ ¬ NbhdEq G b x)) := by
  refine ⟨fun ⟨Γ, h⟩ => h ▸ Γ.cohesive, fun htrans hcoh => ?_,
    fun Γ _ _ _ _ hChk hm w ξ =>
      enduringVerifier_accepts_iff_monotone Γ hChk hm w ξ,
    fun hChk hm x₀ x x' t a b ξ hacc hg hfail =>
      enduring_sound_or_distinguishable_collision κ hChk hm x₀ x x' t a b ξ
        hacc hg hfail⟩
  have hgrow : ∀ {w w' : R}, G.star w w' → G.grow w w' := by
    intro w w' h
    induction h with
    | refl => exact G.refl _
    | tail _ hg ih => exact htrans _ _ _ ih hg
  exact (commitment_iff_ker_nbhd G κ).mpr fun w w' e =>
    (nbhdEq_iff_mutual G htrans w w').mpr
      ⟨hgrow (hcoh w w' e), hgrow (hcoh w' w e.symm)⟩

end Collision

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

/-- **The characterization over a commitment, in three conditions.** A claim
    has an enduring scheme exactly when it is determined, certifiable given
    its context, and monotone: `characterization`, the deployed verifier's
    form, with certifiability read as determination and certifiability given
    the context (`certifiable_iff_det_given_at`). -/
theorem characterization_given (hS : S.Closed) {G : Growth R} {Comm : Type} {eR : S.Enc R}
    {eC : S.Enc Comm} (eX : S.Enc X) (Γ : Commitment G Comm) (eπ : S.Enc Γ.VCProof)
    (hC : S.Fn eR eC Γ.C)
    (hVC : S.Dec (S.prod eC (S.prod eC eπ)) (fun p => Γ.VC p.1 p.2.1 p.2.2))
    (φ : R → X → Prop) :
    Verifiable S eC Γ.C G.grow φ ↔
      Determined φ ∧ CertifiableGiven S eR eX φ ∧ Monotone G φ :=
  (characterization hS Γ eπ hC hVC φ).trans
    (by rw [certifiable_iff_det_given_at hS eX, and_assoc])

end Factoring
