import Effective.NonCertifiable
import Witness.Cells
import Witness.Connectives

/-!
# Effective.Cells — certifiability annotations for the cell table's fibered rows

The one new Mathlib addition the cell table needs (`Witness.Cells` itself
stays Core-only): rows 3 and 5's record-only part, `e ∉ w`, is
`ComputablePred` — the negation of `TrichotomyComp.entryMemComputable`'s
membership predicate, closed under `ComputablePred.not`. Row 1 cites
`TrichotomyComp.inclusionClaim_computableMembership` (not reproduced
here); rows 2 and 5's C column is n.a. (fibered — see
`Witness.Cells`'s module doc); rows 4 and 6's degeneracy reading stays
cited (Rice/Rice–Shapiro), and their cells are inhabited by
`Effective.NonCertifiable`'s divergence claims, whose failure of
`ComputableMembership` is proved from Mathlib's halting problem.

## Eight logical cells, two empty, six inhabited

`cell_inhabited` gives each of the six rows a claim whose exact cell it is at
the computable stratum, over an alphabet that can name programs and two
contexts; `cells_realized` then reads the table as bit triples: a triple of
determination, record-only certifiability, and monotonicity is some claim's
exactly when its certifiability bit implies its determination bit. The two
triples pairing certifiability with undetermination are empty by the gate
(`Factoring.Certifiable.determined`), and the six others are the rows
(`Witness.Grammar.Cell.bits_iff`).
-/

namespace Effective.Cells

open EonEalm TrichotomyComp

variable {Entry : Type} [Primcodable Entry]

/-- Row 3's record part, `ComputablePred`: `absenceClaim`'s projection
    `e ∉ w` is the negation of `entryMemComputable`'s membership
    predicate. -/
theorem absenceClaim_computableMembership (e : Entry) :
    ComputableMembership (fun w : Record Entry => e ∉ w) :=
  ⟨Unit, inferInstance, fun w _ => e ∉ w, ComputablePred.not (entryMemComputable e),
    fun _ => ⟨fun h => ⟨(), h⟩, fun ⟨_, h⟩ => h⟩⟩

/-- Row 5's record part shares the identical `e ∉ w` shape once `ξ` is
    fixed to the row's own `ξ₁` — the same annotation. -/
theorem authoredAbsentClaim_computableMembership (e : Entry) :
    ComputableMembership (fun w : Record Entry => e ∉ w) :=
  absenceClaim_computableMembership e

end Effective.Cells

/-! ## Eight logical cells, two empty, six inhabited -/

namespace Effective.Cells

open EonEalm TrichotomyComp Witness.Grammar Witness.Connectives Effective.NonCertifiable

variable {Entry : Type} [Denumerable Entry]

/-- **Each of the six rows is some claim's exact cell** at the computable
    stratum, over an alphabet that can name programs and two contexts. Row 1 is
    `inclusionClaim`, row 2 a context claim, row 3 `absenceClaim`, row 4
    `stuckClaim`, row 5 `authoredAbsentClaim`, row 6 `unsettledClaim`. -/
theorem cell_inhabited (x : Cell) :
    ∃ φ : Claim Entry Bool, Exact computable (inferInstance : Primcodable (Record Entry)) x φ := by
  have e : Entry := Denumerable.ofNat Entry 0
  have hnt : ∃ ξ ξ' : Bool, ξ ≠ ξ' := ⟨true, false, by decide⟩
  cases x
  · refine ⟨inclusionClaim Bool e, ⟨iff_of_true (inclusionClaim_determined Bool e) rfl,
      iff_of_true ⟨_, inclusionClaim_computableMembership Bool e⟩ rfl,
      iff_of_true (inclusionClaim_monotone Bool e) rfl⟩⟩
  · obtain ⟨φ, hnd, hm⟩ := Witness.Cells.exists_undetermined_monotone (Entry := Entry) hnt
    exact ⟨φ, exact_row2 hnd hm⟩
  · refine ⟨Witness.Cells.absenceClaim Bool e,
      ⟨iff_of_true (Witness.Cells.absenceClaim_determined e) rfl,
      iff_of_true ⟨Witness.Cells.absenceClaim_determined e, absenceClaim_computableMembership e⟩ rfl,
      iff_of_false (Witness.Cells.absenceClaim_not_monotone e true) (by decide)⟩⟩
  · refine ⟨stuckClaim Bool, ⟨iff_of_true (stuckClaim_determined Bool) rfl,
      iff_of_false (fun ⟨_, h⟩ => stuckClaim_not_computableMembership Bool h) (by decide),
      iff_of_true (stuckClaim_monotone Bool) rfl⟩⟩
  · obtain ⟨ξ₁, hnd⟩ := Witness.Cells.authoredAbsentClaim_not_determined (Entry := Entry) hnt e
    exact ⟨_, ⟨iff_of_false hnd (by decide), iff_of_false (fun ⟨hd, _⟩ => hnd hd) (by decide),
      iff_of_false (Witness.Cells.authoredAbsentClaim_not_monotone ξ₁ e) (by decide)⟩⟩
  · refine ⟨unsettledClaim Bool, ⟨iff_of_true (unsettledClaim_determined Bool) rfl,
      iff_of_false (fun ⟨_, h⟩ => unsettledClaim_not_computableMembership Bool h) (by decide),
      iff_of_false (unsettledClaim_not_monotone true) (by decide)⟩⟩

/-- **Eight logical cells, two provably empty, six inhabited.** At the
    computable stratum, over an alphabet that can name programs and two
    contexts, a triple of bits is the exact determination, record-only
    certifiability and monotonicity of some claim iff its certifiability bit
    implies its determination bit: exactly the six rows
    (`Witness.Grammar.Cell.bits_iff`). The two triples pairing certifiability
    with undetermination are empty because a record-only checker decides only
    determined claims (`Factoring.Certifiable.determined`). -/
theorem cells_realized (d c m : Bool) :
    (∃ φ : Claim Entry Bool, (Determined φ ↔ d = true) ∧
      (Factoring.Certifiable computable (inferInstance : Primcodable (Record Entry)) φ ↔
        c = true) ∧ (Monotone φ ↔ m = true)) ↔ (c = true → d = true) := by
  refine ⟨fun ⟨φ, hd, hc, _⟩ h => hd.mp (hc.mpr h).determined, fun h => ?_⟩
  obtain ⟨x, rfl, rfl, rfl⟩ := (Cell.bits_iff d c m).mpr h
  obtain ⟨φ, hd, hc, hm⟩ := cell_inhabited (Entry := Entry) x
  exact ⟨φ, hd, certifiable_iff_proj.trans hc, hm⟩

end Effective.Cells
