import Core.Operations.AtTheLog

/-!
# Monimic.Composition — Row 1 under the connectives, at the oracle

Two claims each carrying Row 1's triple at the oracle stratum, certifiable
there and monotone at the log, compose under `∧` and `∨` to a claim carrying
the same triple (`and_closed_row1`, `or_closed_row1`). At the oracle,
certifiability is determination (`Factoring.oracle_certifiable_iff`), so the
certifiability half is `Factoring.and_determined` or
`Factoring.or_determined`. The connectives and their general closure are in
`Core.Operations.Connectives`, and the examples at the log in
`Core.Operations.AtTheLog`.
-/

namespace Monimic
namespace Composition

open Factoring

variable {Entry Context : Type}

/-- **Positive closure, `∧`.** Two claims each carrying Row 1's full triple at
    the oracle stratum — certifiable there, hence determined, and monotone —
    compose to a claim carrying the same triple. Unconditional: no side
    condition on `φ`/`ψ` beyond membership in the triple. At the oracle,
    certifiability is determination (`Factoring.oracle_certifiable_iff`), so
    the certifiability half is `and_determined`; the pairing construction a
    bounded stratum needs is `Factoring.certifiable_and`. -/
theorem and_closed_row1 {φ ψ : Claim Entry Context}
    (hφc : Factoring.Certifiable oracle () φ) (hψc : Factoring.Certifiable oracle () ψ)
    (hφm : Factoring.Monotone (prefixGrowth Entry) φ) (hψm : Factoring.Monotone (prefixGrowth Entry) ψ) :
    Factoring.Certifiable oracle () (Claim.and φ ψ) ∧
      Factoring.Monotone (prefixGrowth Entry) (Claim.and φ ψ) :=
  ⟨(Factoring.oracle_certifiable_iff _).mpr (and_determined hφc.determined hψc.determined),
    and_monotone hφm hψm⟩

/-- The `∨` counterpart of `and_closed_row1`, identical shape. -/
theorem or_closed_row1 {φ ψ : Claim Entry Context}
    (hφc : Factoring.Certifiable oracle () φ) (hψc : Factoring.Certifiable oracle () ψ)
    (hφm : Factoring.Monotone (prefixGrowth Entry) φ) (hψm : Factoring.Monotone (prefixGrowth Entry) ψ) :
    Factoring.Certifiable oracle () (Claim.or φ ψ) ∧
      Factoring.Monotone (prefixGrowth Entry) (Claim.or φ ψ) :=
  ⟨(Factoring.oracle_certifiable_iff _).mpr (or_determined hφc.determined hψc.determined),
    or_monotone hφm hψm⟩

end Composition
end Monimic
