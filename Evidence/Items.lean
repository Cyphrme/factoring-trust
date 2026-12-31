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

/-- Whether an evidence item is admitted under `P`: a corroboration by an
    admitted corroborator, or a vouch by an admitted voucher. -/
def Item.admitted {Signer Label : Type} (P : Policy Signer) : Item Signer Label → Bool
  | .corroboration s _ => P.admittedCorroborator s
  | .vouch s _ _ => P.admittedVoucher s

/-- **Admitted-set scan invariance**: two evidence records containing the
    same set of policy-admitted items agree on every existential scan that
    filters by admission — independent of arrival order, multiplicity, and
    any items from unadmitted signers. -/
theorem any_eq_of_admitted_iff {Signer Label : Type} {P : Policy Signer}
    {σ₁ σ₂ : EvidenceRecord Signer Label}
    (h : ∀ e, e.admitted P = true → (e ∈ σ₁ ↔ e ∈ σ₂))
    {f : Item Signer Label → Bool}
    (hf : ∀ e, f e = true → e.admitted P = true) :
    σ₁.any f = σ₂.any f := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  exact ⟨fun ⟨e, he, hfe⟩ => ⟨e, (h e (hf e hfe)).mp he, hfe⟩,
    fun ⟨e, he, hfe⟩ => ⟨e, (h e (hf e hfe)).mpr he, hfe⟩⟩

/-- Appending arbitrarily many unadmitted items leaves the set of admitted
    items unchanged. -/
theorem admitted_iff_append_unadmitted {Signer Label : Type} (P : Policy Signer)
    (σ τ : EvidenceRecord Signer Label)
    (hτ : ∀ e ∈ τ, e.admitted P = false) :
    ∀ e, e.admitted P = true → (e ∈ σ ↔ e ∈ σ ++ τ) := by
  intro e hadm
  simp only [List.mem_append]
  exact ⟨Or.inl, fun h => h.elim id fun hmem =>
    absurd (hτ e hmem) (by rw [hadm]; decide)⟩

/-- Any two evidence records with the same element set (any permutation or
    duplication) share the same admitted items under every policy. -/
theorem admitted_iff_of_mem_iff {Signer Label : Type} (P : Policy Signer)
    {σ₁ σ₂ : EvidenceRecord Signer Label} (h : ∀ e, e ∈ σ₁ ↔ e ∈ σ₂) :
    ∀ e, e.admitted P = true → (e ∈ σ₁ ↔ e ∈ σ₂) :=
  fun e _ => h e

end Evidence
