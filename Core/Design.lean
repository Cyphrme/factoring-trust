import Core.Operations.Design

/-!
# Design — the trust a claim owes, and the least design

`Core.Operations.Design` compares designs by what the designed record
determines and certifies. This module reads that comparison as trust owed.

* `Owes`: the trust a claim owes under a design. A witness where the designed
  record does not fix it; a voucher where no checker in the stratum decides
  it even given the context, which is what is left to check once a witness
  has supplied the context (`CertifiableGiven`); a watcher where growth can
  revoke it.
* `record_all_least_owed`: fix what the domain can record, `rec w ξ`, the
  facts produced by record `w` in context `ξ` that the record could carry.
  Among the designs that record a function of the record and those facts, the
  design that records all of them at every record, each fact when it is
  produced, is least in trust owed, claim by claim: whatever it owes, every
  such design owes.

The optimum is relative to `rec`. What a domain can record is its input, not
something the model derives. Facts outside it, such as custody or intent,
enter only as testimony. A claim the optimal design does not determine, such
as one reading custody or intent, owes a witness under every design within the
domain; `Checks` exhibits one.
-/

namespace Factoring

universe u

variable {R X D : Type} {S : Stratum.{u}}

/-- The three kinds of trust, one per condition: a witness stands in for
    determination, a voucher for certifiability, a watcher for
    monotonicity. -/
inductive Owed where
  | witness
  | voucher
  | watcher

/-- The trust `φ` owes under the design `o`, at the stratum `S` and over the
    growth `G`: a witness if the designed record does not fix `φ`; a voucher if
    no checker in `S` decides `φ` even given the context; a watcher if `φ` is
    not monotone. Only the witness depends on the design.

    Where the design leaves `φ` undetermined, a witness supplies the context,
    and what is left to check is `CertifiableGiven`. Where the design determines
    `φ`, no witness enters, and a voucher is owed when no checker reads the
    designed record (`CertifiableUnder`). For a design admissible in a closed
    stratum that decides equality of recorded values, the two agree on such
    claims (`certifiableUnder_iff_given`), so over those designs `Owes` is the
    trust owed. At the computable stratum those are the computable designs. -/
def Owes (S : Stratum.{u}) (eR : S.Enc R) (eX : S.Enc X) (G : Growth R) (o : R → X → D)
    (φ : R → X → Prop) : Owed → Prop
  | .witness => ¬ DeterminedUnder o φ
  | .voucher => ¬ CertifiableGiven S eR eX φ
  | .watcher => ¬ Monotone G φ

/-- **Recording every recordable fact when it is produced is least in trust
    owed.** Fix what the domain can record, `rec w ξ`. For every claim, whatever
    trust the design `rec` owes, every design recording `d (w, rec w ξ)`, for
    any function `d`, owes too. The voucher and the watcher do not depend on the
    design, and the witness only shrinks as the design records more
    (`record_more_keeps`), so neither an admissible `d` nor a closed stratum is
    needed. Where `rec` and `d` are admissible (at the computable stratum,
    computable), `Owes` is the trust owed under each design compared
    (`certifiableUnder_iff_given`), and `rec` is the design least in trust
    owed. -/
theorem record_all_least_owed (G : Growth R) {A : Type} {eR : S.Enc R} {eX : S.Enc X}
    (rec : R → X → A) (d : R × A → D) (φ : R → X → Prop) (k : Owed) :
    Owes S eR eX G rec φ k → Owes S eR eX G (fun w ξ => d (w, rec w ξ)) φ k := by
  cases k
  · exact mt (record_more_keeps d fun _ _ => rfl)
  · exact id
  · exact id

end Factoring
