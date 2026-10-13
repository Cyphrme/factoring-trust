import Core.Given.Cohesion
import Core.Maps.Design
import Core.Foundation.Representation

/-!
# Core.Maps.DesignReduction — every design reduces to the bare record

**Rank: maps (2).** It reads the foundation's eight lines
(`non_crossing_hidden_oracle_eq` and the representation theorem
`non_crossing`, `Core.Foundation.Representation`), cohesion
(`Core.Given.Cohesion`) and the design of `Core.Maps.Design`. It contributes
the reduction that justifies stating the foundation at the bare record: a
design is a map on the instance, and trust owed under it is the bare record's
trust owed over the designed record, so no generality is lost. The results
are theorems of this rank.

A design `o : R → X → D` makes the verifier read the designed record
`(w, o w ξ)` (`Core.Maps.Design`). Take the designed record as the
record, of type `R × D`. A claim `φ` is verified under `o` when some
context-free claim `ψ` on the designed record pulls back to it
(`Factors o φ ψ`) and is verified there (`VerifiableUnder`): a verifier only
ever meets consistent pairs `(w, o w ξ)`, so `ψ` off them is free. The
designed record grows by `designGrowth G o`: the record grows by `G`, and the
design re-reads one context.

Three dictionary lemmas translate between the two sides:
`determinedUnder_iff_factors`, `certifiableUnder_iff_factors` and
`monotone_design_iff`. The four lines with the context hidden at `o` are
then the bare record's lines applied to `ψ` over `R × D`; the oracle line
along equality is `design_oracle_Eq`, and the others are `non_crossing` at the
designed record. The four lines with the context recorded do not see the
design, since `(w, o w ξ, ξ)` carries `ξ`. The context recorded is itself a
design, the identity `o := fun _ ξ => ξ`: `designGrowth G o` then relates
the same pairs as `withCtx G`, since growth is reflexive, and `recorded φ`
is `φ`'s factor.
Trust owed under a design, `OwesUnder`, matches this exactly: the witness
at `o` is the failure of the oracle/equality line at `o`
(`owes_witness_iff`), and the voucher and the watcher do not depend on the
design, so they are the bare record's recorded lines. So `owes_iff_only_fails`
holds at every design, and the statements of `Core.Foundation.Representation`,
made at the bare record, lose no generality.

**The conditions.**
* The equality lines need an injective commitment function on the designed
  record, which at `S` the stratum computes and whose values it compares.
* The lines along growth need a commitment function on the designed record
  cohesive along `designGrowth G o`, and at `S` one the stratum computes and
  whose values it compares. No extension check enters, so nothing need decide
  `∃ ξ, o w ξ = d ∧ o w' ξ = d'`: the deployed verifier's check for the
  designed growth may fall outside `S`, but the verdict does not read it.
  (These are the premises of `non_crossing` at the designed record.)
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

/-! ## The witness under a design -/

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
    `owes_iff_only_fails` at determination. The voucher and the watcher do not
    depend on the design, so they are the bare record's recorded lines. -/
theorem owes_witness_iff {G : Growth R} {o : R → X → D} {eR : S.Enc R} {eX : S.Enc X}
    {Comm : Type} (C : R × D → Comm) (hbind : ∀ p q, C p = C q → p = q) (φ : R → X → Prop) :
    OwesUnder S eR eX G o φ .determination ↔
      ¬ VerifiableUnder oracle () C Eq o φ :=
  not_congr (design_oracle_Eq C hbind φ).symm

end Factoring
