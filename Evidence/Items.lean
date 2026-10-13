import Core.Maps.Exits

/-!
# Evidence — Items: the evidence record and its two species

**Rank: structures (3), the evidence record.** It reads the model's
record and its inclusion growth from the foundation and the given
(`Factoring.Record`, `Factoring.inclGrowth`, `Factoring.ErasesNothing`),
and contributes the one instance the rest of `Evidence` is stated at: the
evidence record `σ` under inclusion, whose entries are the items that
discharge, one by one, the witness a part's provenance owes.

The artifact instance's records are evidence records: a `Factoring.Record`
whose entries are signed evidence about an artifact's parts, growing by
inclusion (`Factoring.inclGrowth`). Evidence accumulates and nothing is
erased, so the record is a growth that erases nothing (`Factoring.ErasesNothing`); a retracted
item is one a later evaluation leaves out, read at a record that does not
grow from the one that held it.

`Item` is the derived/asserted split: a **corroboration** is a re-runnable
record — closing what is certifiable from the record itself — and a
**vouch** is pure keyed judgment naming a target and a label — closing what is
not record-determined and hence closable by testimony only. A vouch is
admitted testimony: it counts only when the policy admits its signer as a
voucher, and what it then establishes is that the signer said so, not that
the part is right. `Policy` is the
consumer's admission rule: which signers count as corroborators, and which as
vouchers — a relativity the classifier itself never resolves.
-/

namespace Evidence

/-- An item of evidence over the closure: a **corroboration** (derived species — a
    re-runnable record naming its `target`) or a **vouch** (asserted species
    — keyed judgment naming its `target` and the `label` it vouches for). -/
inductive Item (Signer Label : Type) where
  | corroboration (signer : Signer) (target : Nat) : Item Signer Label
  | vouch (signer : Signer) (target : Nat) (label : Label) : Item Signer Label
  deriving DecidableEq

/-- The evidence record `σ`: a record of the model whose entries are
    signed evidence, growing by inclusion. -/
abbrev EvidenceRecord (Signer Label : Type) := Factoring.Record (Item Signer Label)

/-- The consumer's admission policy: which signers count as admitted
    corroborators, and which as admitted vouchers. `Bool`-valued so
    `classify` stays computable and total by construction. -/
structure Policy (Signer : Type) where
  admittedCorroborator : Signer → Bool
  admittedVoucher      : Signer → Bool

end Evidence
