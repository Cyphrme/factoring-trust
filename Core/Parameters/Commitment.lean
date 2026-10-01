import Core.Parameters.Signature

/-!
# Part 2, the commitment: what verification forces of it

A commitment is a commitment function `C` with an extension check sound and
complete for the growth (`Commitment`). This module shows how much of it the
problem fixes (`Core.Parameters.Signature`, the binding and
commitment-function rows).

* **The kernel.** Records a commitment identifies have the same growth
  neighbourhoods (`ker_nbhd`), and in particular each grows into the other
  (`Commitment.ker'`). The commitment is the record up to records with the
  same growth neighbourhoods; for a preorder, up to mutual growth.
* **Binding, exactly where growth is antisymmetric.** Mutual growth is then
  equality, so every commitment is injective. For a preorder the converse
  holds too: the mutual-growth quotient is itself a commitment
  (`quotientCommitment`), so binding is forced exactly where growth is
  antisymmetric (`binding_iff_antisymm`). Away from preorders binding can hold
  without antisymmetry (`every_commitment_binds`), so the sentence is a
  sentence about preorders.
* **Binding, from uniform soundness.** A commitment function that admits a
  complete and sound verifier for every record-determined claim is injective,
  whatever the growth (`binding_forced_of_uniform_soundness`). Uniformity does
  the work: a commitment sound for some claims need not be injective, which is
  the deployed situation, a Merkle root sound for inclusion and consistency
  under collision resistance.
* **What erasing growth costs.** Where growth may take any record to any
  other (`totalGrowth`), binding is not forced: the constant commitment is a
  commitment to it (`constCommitment`), and over it no snapshot verifier
  exists for a claim that tells two records apart, at any stratum
  (`snapshot_needs_binding`). The snapshot repair then costs a binding
  commitment.
* **Collision extraction.** Replaying a verifier against a commitment
  function not assumed injective, acceptance yields the claim or a collision
  (`collision_extraction_reduction`), and an extension certificate that carries
  its preimages yields the growth or a collision
  (`preimageVC_soundness_up_to_collision`). A collision-free function is a
  commitment (`collisionCommitment`). A hash is not a `Commitment`, and the
  reduction's reach is the hypothesis-free statements, which never mention one.
-/

namespace Factoring

universe u

/-! ## The kernel -/

section Kernel

variable {R Comm : Type} {G : Growth R}

/-- **The kernel lies in mutual growth.** Records a commitment identifies grow
    into each other: completeness gives each a proof from itself, which the
    collision presents as a proof to the other, and soundness reads it as
    growth. -/
theorem Commitment.ker' (Γ : Commitment G Comm) (w w' : R) (h : Γ.C w = Γ.C w') :
    G.grow w w' ∧ G.grow w' w := by
  obtain ⟨π, hπ⟩ := Γ.complete w w (G.refl w)
  obtain ⟨π', hπ'⟩ := Γ.complete w' w' (G.refl w')
  exact ⟨Γ.sound w w' π (h ▸ hπ), Γ.sound w' w π' (h ▸ hπ')⟩

/-- **The kernel, sharply.** Records a commitment identifies have the same
    growth neighbourhoods on both sides: whatever grows into one grows into the
    other, and whatever one grows into, so does the other. For a preorder this is
    mutual growth (`Commitment.ker'`). -/
theorem ker_nbhd (Γ : Commitment G Comm) {w w' : R} (h : Γ.C w = Γ.C w') :
    (∀ v, G.grow v w ↔ G.grow v w') ∧ (∀ v, G.grow w v ↔ G.grow w' v) := by
  refine ⟨fun v => ⟨fun hg => ?_, fun hg => ?_⟩, fun v => ⟨fun hg => ?_, fun hg => ?_⟩⟩
  · obtain ⟨π, hπ⟩ := Γ.complete v w hg; exact Γ.sound v w' π (h ▸ hπ)
  · obtain ⟨π, hπ⟩ := Γ.complete v w' hg; exact Γ.sound v w π (h ▸ hπ)
  · obtain ⟨π, hπ⟩ := Γ.complete w v hg; exact Γ.sound w' v π (h ▸ hπ)
  · obtain ⟨π, hπ⟩ := Γ.complete w' v hg; exact Γ.sound w v π (h ▸ hπ)

/-- **The mutual-growth quotient is a commitment**, for a preorder: commit a
    record to the records it grows into and back, and certify growth by naming
    two representatives that grow. Soundness composes the representatives'
    mutual growth with theirs by transitivity; completeness names the records
    themselves. It identifies any two records that grow into each other. -/
def quotientCommitment (G : Growth R) (htrans : ∀ a b c, G.grow a b → G.grow b c → G.grow a c) :
    Commitment G (R → Prop) where
  C w := fun v => G.grow w v ∧ G.grow v w
  VCProof := Unit
  VC h₀ h _ := ∃ w₀ w, (fun v => G.grow w₀ v ∧ G.grow v w₀) = h₀ ∧
    (fun v => G.grow w v ∧ G.grow v w) = h ∧ G.grow w₀ w
  sound a b _ := by
    rintro ⟨w₀, w, h₀, h, hg⟩
    have ha : G.grow w₀ a ∧ G.grow a w₀ := (congrFun h₀ a).mpr ⟨G.refl a, G.refl a⟩
    have hb : G.grow w b ∧ G.grow b w := (congrFun h b).mpr ⟨G.refl b, G.refl b⟩
    exact htrans _ _ _ (htrans _ _ _ ha.2 hg) hb.1
  complete a b hg := ⟨(), a, b, rfl, rfl, hg⟩

/-- **Binding is forced exactly where growth is antisymmetric**, for a preorder.
    Antisymmetry makes every commitment bind, since records a commitment
    identifies grow into each other (`Commitment.ker'`). Conversely, the
    mutual-growth quotient (`quotientCommitment`) is a commitment, and it
    identifies any two records that grow into each other, so if every
    commitment binds, growth is antisymmetric. -/
theorem binding_iff_antisymm (G : Growth R)
    (htrans : ∀ a b c, G.grow a b → G.grow b c → G.grow a c) :
    (∀ (Comm : Type) (Γ : Commitment G Comm), ∀ w w', Γ.C w = Γ.C w' → w = w') ↔
      ∀ w w', G.grow w w' → G.grow w' w → w = w' := by
  constructor
  · intro hbind w w' h₁ h₂
    refine hbind _ (quotientCommitment G htrans) w w' (funext fun v => propext ?_)
    exact ⟨fun ⟨hv₁, hv₂⟩ => ⟨htrans _ _ _ h₂ hv₁, htrans _ _ _ hv₂ h₁⟩,
      fun ⟨hv₁, hv₂⟩ => ⟨htrans _ _ _ h₁ hv₁, htrans _ _ _ hv₂ h₂⟩⟩
  · intro hanti Comm Γ w w' h
    obtain ⟨h₁, h₂⟩ := Γ.ker' w w' h
    exact hanti w w' h₁ h₂

end Kernel

/-! ## Binding without antisymmetry: why the sentence is about preorders -/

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

theorem triadGrowth_not_antisymm :
    triadGrowth.grow .a .b ∧ triadGrowth.grow .b .a ∧ Triad.a ≠ Triad.b :=
  ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), by decide⟩

/-- **Every commitment to the triad binds**, though its growth is not
    antisymmetric: `a` and `b` grow into each other but have different growth
    neighbourhoods (`b` grows into `c`, `a` does not), so no commitment
    identifies them (`ker_nbhd`). -/
theorem every_commitment_binds {Comm : Type} (Γ : Commitment triadGrowth Comm) :
    ∀ x y, Γ.C x = Γ.C y → x = y := by
  intro x y h
  have ⟨hin, hout⟩ := ker_nbhd Γ h
  cases x <;> cases y <;> first
    | rfl
    | (exfalso; have := (hout .c); simp [triadGrowth] at this; done)
    | (exfalso; have := (hin .a); simp [triadGrowth] at this; done)

/-! ## Binding from uniform soundness -/

/-- **Binding is forced by uniform soundness.** A commitment function admitting
    complete, sound offline verification for *every* record-determined claim is
    injective. The separating claim is the sharpest determined one available,
    `fun u => u = w`. -/
theorem binding_forced_of_uniform_soundness {R Comm : Type} (Cw : R → Comm)
    (huniform : ∀ ψ : R → Prop, ∃ (Proof : Type) (V : Comm → Proof → Prop),
      (∀ w, ψ w → ∃ c, V (Cw w) c) ∧ (∀ w c, V (Cw w) c → ψ w)) :
    ∀ w w', Cw w = Cw w' → w = w' := by
  intro w w' hcol
  obtain ⟨Proof, V, hcomplete, hsound⟩ := huniform (fun u => u = w)
  obtain ⟨c, hc⟩ := hcomplete w rfl
  exact (hsound w' c (hcol ▸ hc)).symm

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

/-! ## Collision extraction

The snapshot verifier replayed against an **arbitrary** commitment function
`Cw`, not assumed injective: acceptance forces either a genuine witness at
exactly the claimed record, or a collision. A concrete effective instance
discharges this pattern instead of assuming extension soundness outright.
An extension certificate that carries the records it claims as preimages is
checkable the same way, one order up; a Merkle extension path is this
certificate with the preimages compressed away. -/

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

end Collision

end Factoring
