/-!
# Docimastic — Evidence: the derived/asserted evidence split

`Evidence` is the derived/asserted split: a **corroboration** is a re-runnable
record — closing what is certifiable from the record itself — and a
**vouch** is pure keyed judgment naming a target and a label — closing what is
not record-determined and hence closable by testimony only. `EvidenceRecord` is
the evidence set at evaluation time; retraction is modeled as omission, not a
separate predicate. `Policy` is the consumer's admission rule: which signers
count as corroborators, and which as voucher — a relativity the classifier
itself never resolves.
-/

namespace Docimastic

/-- Evidence over the closure: a **corroboration** (derived species — a
    re-runnable record naming its `target`) or a **vouch** (asserted species
    — keyed judgment naming its `target` and the `label` it vouches for). -/
inductive Evidence (Signer Label : Type) where
  | corroboration (signer : Signer) (target : Nat) : Evidence Signer Label
  | vouch (signer : Signer) (target : Nat) (label : Label) : Evidence Signer Label
  deriving DecidableEq

/-- The evidence snapshot `σ`: the finite set of signed records that exist at
    evaluation time. Retraction is modeled as omission. -/
abbrev EvidenceRecord (Signer Label : Type) := List (Evidence Signer Label)

/-- The consumer's admission policy: which signers count as admitted
    corroborators, and which as admitted vouchers. `Bool`-valued so
    `classify` stays computable and total by construction. -/
structure Policy (Signer : Type) where
  admittedCorroborator : Signer → Bool
  admittedVoucher      : Signer → Bool

end Docimastic
