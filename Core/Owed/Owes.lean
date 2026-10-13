import Core.Foundation.Characterization

/-!
# Part 4: when verification fails, whom must you trust?

Part 1 characterized enduring verification; part 3 acted on claims. This
part reads a failure of verification as trust owed: one party per condition
that fails, and the setting at which each failure shows.

**What this part takes as given, forces and absorbs.** It forces the three
parties owed: each is the failure of verification at the setting that
trivializes the other two coordinates (`owes_iff_only_fails`). It absorbs
designs: what a domain records beside the record reduces to the bare record
over its designed record (`Core.Maps.DesignReduction`), so the statements are
made at the bare record. It takes nothing new: its eight settings are the
model's three free settings at their trivial values, the context hidden or
recorded, the stratum `S` or the oracle, the growth `G` or equality, and at
each verification is exactly the conditions whose coordinate is live there
(`non_crossing`, `Core.Owed.NonCrossing`).

This module states what is owed. `Owes S eR eX G φ f` says the claim `φ`
owes the party of the condition `f` (`Factor`), at the bare record:

* a **witness** (`Factor.determination`) where the record does not fix `φ`;
* a **voucher** (`Factor.certifiability`) where no checker in `S` decides `φ`
  even given the context, which is what is left to check once a witness has
  supplied it (`CertifiableGiven`);
* a **watcher** (`Factor.monotonicity`) where growth can revoke `φ`.

Under a design `o`, the same reading is `OwesUnder S eR eX G o φ f`, whose
witness reads determination over the designed record (`DeterminedUnder`); at
the design that records nothing it is `Owes` (`owesUnder_const_iff`). Only
the witness depends on the design. Recording every recordable fact when it
is produced is least in trust owed, claim by claim
(`record_all_least_owed`).

The optimum is relative to what a domain can record, `rec`. That is the
domain's input, not something the model derives. Facts outside it, such as
custody or intent, enter only as testimony: a claim the optimal design does
not determine owes a witness under every design within the domain, and
`Effective.Profiles` exhibits one at the computable stratum.
-/

namespace Factoring

universe u

variable {R X D : Type} {S : Stratum.{u}}

/-- The trust `φ` owes at the stratum `S` and over the growth `G`, one party
    per condition: a witness if the record does not fix `φ`; a voucher if no
    checker in `S` decides `φ` even given the context; a watcher if `φ` is
    not monotone. Where the record leaves `φ` undetermined, a witness
    supplies the context, and what is left to check is `CertifiableGiven`. -/
def Owes (S : Stratum.{u}) (eR : S.Enc R) (eX : S.Enc X) (G : Growth R)
    (φ : R → X → Prop) : Factor → Prop
  | .determination => ¬ Determined φ
  | .certifiability => ¬ CertifiableGiven S eR eX φ
  | .monotonicity => ¬ Monotone G φ

end Factoring
