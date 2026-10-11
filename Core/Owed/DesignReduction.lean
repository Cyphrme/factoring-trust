import Core.Owed.NonCrossing

/-!
# Part 4: every design reduces to the bare record

A design `o : R → X → D` makes the verifier read the designed record
`(w, o w ξ)` (`Core.Operations.Design`). Take the designed record as the
record, of type `R × D`. A claim `φ` is verified under `o` when some
context-free claim `ψ` on the designed record pulls back to it
(`Factors o φ ψ`) and is verified there (`VerifiableUnder`): a verifier only
ever meets consistent pairs `(w, o w ξ)`, so `ψ` off them is free. The
designed record grows by `designGrowth G o`: the record grows by `G`, and the
design re-reads one context.

Three dictionary lemmas translate between the two sides:
`determinedUnder_iff_factors`, `certifiableUnder_iff_factors` and
`monotone_design_iff`. The four lines with the context hidden at `o` are
then the bare record's lines applied to `ψ` over `R × D`: `design_S_G`,
`design_S_Eq`, `design_oracle_G` and `design_oracle_Eq`. The four lines with
the context recorded do not see the design, since `(w, o w ξ, ξ)` carries
`ξ`. The context recorded is itself a design, the identity
`o := fun _ ξ => ξ`: `designGrowth G o` then relates the same pairs as
`withCtx G`, since growth is reflexive, and `recorded φ` is `φ`'s factor.
Trust owed under a design, `OwesUnder`, matches this exactly: the witness
at `o` is the failure of the oracle/equality line at `o`
(`owes_witness_iff`), and the voucher and the watcher do not depend on the
design, so they are the bare record's recorded lines. So `owes_iff_setting`
holds at every design, and the statements of `Core.Owed.NonCrossing`, made
at the bare record, lose no generality.

**The conditions.**
* The equality lines need an injective commitment function on the designed
  record, which at `S` the stratum computes and whose values it compares.
* The lines along growth need a commitment function on the designed record
  cohesive along `designGrowth G o`, and at `S` one the stratum computes and
  whose values it compares. No extension check enters, so nothing need decide
  `∃ ξ, o w ξ = d ∧ o w' ξ = d'`: the deployed verifier's check for the
  designed growth may fall outside `S`, but the verdict does not read it.
* None of the three parties owed is read at a growth line with the context
  hidden, so at a design the witness (`owes_witness_iff`) needs only
  injectivity on the designed record.
* Reading the line at `S` with equality as the voucher still needs `o`
  admissible and equality on `D` decided (`certifiableUnder_iff_given`).
-/

namespace Factoring

universe u

variable {R X D : Type} {S : Stratum.{u}}

/-- The designed record's growth: the record grows by `G`, and the design
    re-reads one context. -/
def designGrowth (G : Growth R) (o : R → X → D) : Growth (R × D) :=
  ⟨fun p q => p = q ∨ (G.grow p.1 q.1 ∧ ∃ ξ, o p.1 ξ = p.2 ∧ o q.1 ξ = q.2),
    fun _ => Or.inl rfl⟩

/-- `φ` is `ψ` read at the designed record. -/
def Factors (o : R → X → D) (φ : R → X → Prop) (ψ : R × D → Unit → Prop) : Prop :=
  ∀ w ξ, φ w ξ ↔ ψ (w, o w ξ) ()

/-- Verified under the design: some context-free claim on the designed record
    pulls back to `φ` and is verified there. -/
def VerifiableUnder (S : Stratum.{u}) {Comm : Type} (eC : S.Enc Comm) (C : R × D → Comm)
    (reach : R × D → R × D → Prop) (o : R → X → D) (φ : R → X → Prop) : Prop :=
  ∃ ψ, Factors o φ ψ ∧ Verifiable S eC C reach ψ

/-! ## The dictionary -/

/-- Determination under a design is having a factor through the designed
    record. -/
theorem determinedUnder_iff_factors {o : R → X → D} {φ : R → X → Prop} :
    DeterminedUnder o φ ↔ ∃ ψ, Factors o φ ψ := by
  refine ⟨fun h => ⟨fun p _ => ∃ ξ, o p.1 ξ = p.2 ∧ φ p.1 ξ, fun w ξ =>
    ⟨fun hφ => ⟨ξ, rfl, hφ⟩, fun ⟨ξ', he, hφ⟩ => (h w ξ' ξ he).mp hφ⟩⟩, ?_⟩
  rintro ⟨ψ, hf⟩ w ξ ξ' he
  rw [hf, hf, he]

/-- Certifiability under a design is having a certifiable factor. -/
theorem certifiableUnder_iff_factors {eR : S.Enc R} {eD : S.Enc D} {o : R → X → D}
    {φ : R → X → Prop} :
    CertifiableUnder S eR eD o φ ↔ ∃ ψ, Factors o φ ψ ∧ Certifiable S (S.prod eR eD) ψ := by
  refine ⟨fun ⟨W, eW, Chk, hChk, hφ⟩ =>
    ⟨fun p _ => ∃ t, Chk p t, hφ, W, eW, Chk, hChk, fun _ _ => Iff.rfl⟩, ?_⟩
  rintro ⟨ψ, hf, W, eW, Chk, hChk, hψ⟩
  exact ⟨W, eW, Chk, hChk, fun w ξ => (hf w ξ).trans (hψ _ ())⟩

/-- A factor is monotone over the designed record's growth exactly when the
    claim is monotone over the record's. -/
theorem monotone_design_iff {G : Growth R} {o : R → X → D} {φ : R → X → Prop}
    {ψ : R × D → Unit → Prop} (hf : Factors o φ ψ) :
    Monotone (designGrowth G o) ψ ↔ Monotone G φ := by
  refine ⟨fun h w w' ξ hφ hg => (hf w' ξ).mpr
    (h _ _ () ((hf w ξ).mp hφ) (Or.inr ⟨hg, ξ, rfl, rfl⟩)), ?_⟩
  rintro h p q ⟨⟩ hψ (rfl | ⟨hg, ξ, h1, h2⟩)
  · exact hψ
  · obtain ⟨w, d⟩ := p; obtain ⟨w', d'⟩ := q
    simp only at h1 h2 hg; subst h1 h2
    exact (hf w' ξ).mp (h w w' ξ ((hf w ξ).mpr hψ) hg)

/-- A claim with no context is determined. -/
private theorem unit_determined (ψ : R × D → Unit → Prop) : Determined ψ :=
  fun _ u u' => by cases u; cases u'; exact Iff.rfl

/-! ## The four lines with the context hidden, at any design -/

/-- Stratum `S`, growth: the bare record's line over the designed record,
    over a commitment function on the designed record that is cohesive
    along the designed growth, that the stratum computes, and whose values
    it compares. -/
theorem design_S_G (hS : S.Closed) {G : Growth R} {o : R → X → D} {Comm : Type}
    {eR : S.Enc R} {eD : S.Enc D} {eC : S.Enc Comm} (κ : R × D → Comm)
    (hC : S.Fn (S.prod eR eD) eC κ)
    (hEq : S.Dec (S.prod eC eC) (fun p => p.1 = p.2))
    (hcoh : Cohesive (designGrowth G o) κ) (φ : R → X → Prop) :
    VerifiableUnder S eC κ (designGrowth G o).grow o φ ↔
      CertifiableUnder S eR eD o φ ∧ Monotone G φ := by
  constructor
  · rintro ⟨ψ, hf, hv⟩
    obtain ⟨hc, hm⟩ :=
      (verifiable_iff_certifiable_monotone hS κ hC hEq hcoh ψ).mp hv
    exact ⟨certifiableUnder_iff_factors.mpr ⟨ψ, hf, hc⟩, (monotone_design_iff hf).mp hm⟩
  · rintro ⟨hc, hm⟩
    obtain ⟨ψ, hf, hc⟩ := certifiableUnder_iff_factors.mp hc
    exact ⟨ψ, hf, (verifiable_iff_certifiable_monotone hS κ hC hEq hcoh ψ).mpr
      ⟨hc, (monotone_design_iff hf).mpr hm⟩⟩

/-- Stratum `S`, equality: the bare record's line over the designed record. -/
theorem design_S_Eq (hS : S.Closed) {o : R → X → D} {Comm : Type}
    {eR : S.Enc R} {eD : S.Enc D} {eC : S.Enc Comm} (C : R × D → Comm)
    (hbind : ∀ p q, C p = C q → p = q) (hC : S.Fn (S.prod eR eD) eC C)
    (hEq : S.Dec (S.prod eC eC) (fun p => p.1 = p.2)) (φ : R → X → Prop) :
    VerifiableUnder S eC C Eq o φ ↔ CertifiableUnder S eR eD o φ := by
  have hcoh := (cohesive_discrete_iff_binding C).mpr hbind
  refine ⟨fun ⟨ψ, hf, hv⟩ => certifiableUnder_iff_factors.mpr
    ⟨ψ, hf, (non_crossing_hidden_S_eq hS C hC hcoh hEq ψ).mp hv⟩, fun hc => ?_⟩
  obtain ⟨ψ, hf, hc⟩ := certifiableUnder_iff_factors.mp hc
  exact ⟨ψ, hf, (non_crossing_hidden_S_eq hS C hC hcoh hEq ψ).mpr hc⟩

/-- The oracle, growth: determined under the design and monotone, over a
    commitment function on the designed record cohesive along the designed
    growth. -/
theorem design_oracle_G {G : Growth R} {o : R → X → D} {Comm : Type}
    (κ : R × D → Comm) (hcoh : Cohesive (designGrowth G o) κ)
    (φ : R → X → Prop) :
    VerifiableUnder oracle () κ (designGrowth G o).grow o φ ↔
      DeterminedUnder o φ ∧ Monotone G φ := by
  have key := fun ψ => (non_crossing_hidden_oracle_G κ hcoh ψ).trans
    (and_iff_right (unit_determined ψ))
  constructor
  · rintro ⟨ψ, hf, hv⟩
    exact ⟨determinedUnder_iff_factors.mpr ⟨ψ, hf⟩, (monotone_design_iff hf).mp ((key ψ).mp hv)⟩
  · rintro ⟨hd, hm⟩
    obtain ⟨ψ, hf⟩ := determinedUnder_iff_factors.mp hd
    exact ⟨ψ, hf, (key ψ).mpr ((monotone_design_iff hf).mpr hm)⟩

/-- The oracle, equality: determined under the design. -/
theorem design_oracle_Eq {o : R → X → D} {Comm : Type} (C : R × D → Comm)
    (hbind : ∀ p q, C p = C q → p = q) (φ : R → X → Prop) :
    VerifiableUnder oracle () C Eq o φ ↔ DeterminedUnder o φ :=
  ⟨fun ⟨ψ, hf, _⟩ => determinedUnder_iff_factors.mpr ⟨ψ, hf⟩,
    fun hd => let ⟨ψ, hf⟩ := determinedUnder_iff_factors.mp hd
      ⟨ψ, hf, (non_crossing_hidden_oracle_eq C
        ((cohesive_discrete_iff_binding C).mpr hbind) ψ).mpr
          (unit_determined ψ)⟩⟩

/-- **The witness under any design** is the failure of the oracle/equality
    line read over that design's record; at the constant design it is
    `owes_iff_setting`'s witness line. The voucher and the watcher do not
    depend on the design, so they are the bare record's recorded lines. -/
theorem owes_witness_iff {G : Growth R} {o : R → X → D} {eR : S.Enc R} {eX : S.Enc X}
    {Comm : Type} (C : R × D → Comm) (hbind : ∀ p q, C p = C q → p = q) (φ : R → X → Prop) :
    OwesUnder S eR eX G o φ .determination ↔
      ¬ VerifiableUnder oracle () C Eq o φ :=
  not_congr (design_oracle_Eq C hbind φ).symm

end Factoring
