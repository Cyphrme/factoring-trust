import Effective.Computable
import Effective.Profiles
import Effective.NonCertifiable
import Log.ListModel
import Log.Witnesses

/-!
# Effective.Necessity — no structural part can be dropped

**Rank: structures (3), the computable stratum.** The model carries three
structural parts, each relative to one of the three conditions: the growth
(monotonicity), the stratum (certifiability) and the context
(determination). Drop one, and some claim the full model leaves to trust
reads as verified. `Effective.Profiles.each_parameter_moves` shows each
parameter moves a verdict at `Context = Bool`; the results here hold at any
nonempty context, or any context with two values, and each exhibits the
claim and the party it would leave unpaid.

Three are existential, each removing exactly one part and exhibiting one
claim that reads as verified once it is gone: `drop_permanence` (the
absence claim: verified at a snapshot, not enduring, so it owes a watcher),
`drop_checkability` (the stuck-divergence claim: enduring at the oracle,
not computably, so it owes a voucher) and `drop_context_unsound` (a claim
on the context: verified once the context is fixed, unverifiable while it
is open, so it owes a witness). `context_factor_live` removes nothing: with
two contexts, some monotone claim has no scheme at any stratum, over any
commitment function, which is why the context has content to drop. Each
reuses a witness the log (`Core.Foundation.AtTheLog`, `Log.Witnesses`) or
`Effective.NonCertifiable` already names.
-/

namespace Effective.Necessity

universe u

open Factoring Effective Log

/-- **Drop the growth — verify at a snapshot only.** The absence claim
    (`Factoring.absenceClaim`) has a computable snapshot-sound scheme over
    the identity commitment, so under snapshot-only verification it reads
    as verified; yet it is not monotone (`Factoring.absenceClaim_not_monotone`),
    so it has no enduring scheme even at the oracle. The full model leaves
    it to a watcher, who re-attests the absence as the record grows. -/
theorem drop_permanence {Entry Context : Type} [Primcodable Entry]
    (e : Entry) [Nonempty Context] :
    ∃ φ : Claim Entry Context,
      Verifiable computable (inferInstance : Primcodable (Record Entry))
        (idCommitment (Entry := Entry)).C Eq φ ∧
      ¬ Verifiable oracle () (idCommitment (Entry := Entry)).C
        (prefixGrowth Entry).grow φ :=
by
  refine ⟨Factoring.absenceClaim Context e, ?_, ?_⟩
  · exact (Factoring.snapshot computable_closed idCommitment.C
      ((cohesive_discrete_iff_binding _).mpr
        (prefix_commitment_binds idCommitment))
      idCommitment_C_computable
      (PrimrecPred.computablePred
        (Primrec.eq : PrimrecRel (@Eq (Record Entry)))) _).mpr
      ⟨Unit, inferInstance, fun w _ => e ∉ w,
        ComputablePred.not (entryMemComputable e),
        fun _ _ => ⟨fun h => ⟨(), h⟩, fun ⟨_, h⟩ => h⟩⟩
  · intro h
    exact Factoring.absenceClaim_not_monotone e
      ((characterization_oracle idCommitment _).mp h).2

/-- **Drop the verifier's bound — the oracle stratum.** The stuck-divergence
    claim (`Effective.NonCertifiable.stuckClaim`) has an enduring scheme at
    the oracle stratum, so under an unbounded verifier it reads as verified;
    yet no enduring scheme has a computable verifier
    (`stuckClaim_no_enduring_scheme`). The full model leaves it to a
    voucher for the divergence the oracle posits. -/
theorem drop_checkability {Entry Context : Type} [Denumerable Entry]
    [Nonempty Context] :
    ∃ φ : Claim Entry Context,
      Verifiable oracle () (idCommitment (Entry := Entry)).C
        (prefixGrowth Entry).grow φ ∧
      ¬ Verifiable computable (inferInstance : Primcodable (Record Entry))
        (idCommitment (Entry := Entry)).C (prefixGrowth Entry).grow φ :=
by
  refine ⟨Effective.NonCertifiable.stuckClaim Context, ?_, ?_⟩
  · exact endurance_construction _ _
      (Effective.NonCertifiable.stuckClaim_determined Context)
      (Effective.NonCertifiable.stuckClaim_monotone Context)
  · exact Effective.NonCertifiable.stuckClaim_no_enduring_scheme Context
      idCommitment.C
      idCommitment_C_computable

/-- **The context is live once it has two values.** With two distinct
    contexts, `Log.Witnesses.exists_undetermined_monotone` gives a monotone
    claim the record does not determine, and the determination face
    (`Factoring.determination_face`) rules out a snapshot verifier for it at
    any stratum, over any commitment function. -/
theorem context_factor_live {Entry Context : Type} {T : Factoring.Stratum.{u}}
    {Comm : Type} (e : T.Enc Comm) (κ : Record Entry → Comm)
    (hnt : ∃ ξ ξ' : Context, ξ ≠ ξ') :
    ∃ φ : Claim Entry Context, Monotone (prefixGrowth Entry) φ ∧
      ¬ Verifiable T e κ Eq φ :=
by
  obtain ⟨φ, hnd, hm⟩ :=
    Log.Witnesses.exists_undetermined_monotone (Entry := Entry) hnt
  exact ⟨φ, hm, determination_face hnd κ fun _ => rfl⟩

/-- **Drop the context — fix it to one value.** With two distinct contexts,
    the claim "the context is `ξ₁`", read at the fixed context `ξ₁`, is
    true everywhere and has a computable enduring scheme, so it reads as
    verified; left open over the context it is not determined, so no
    snapshot verifier reaches it even at the oracle. The full model leaves
    the open claim to a witness for which context is in force. -/
theorem drop_context_unsound {Entry Context : Type} [Primcodable Entry]
    (hnt : ∃ ξ ξ' : Context, ξ ≠ ξ') :
    ∃ (φ : Claim Entry Context) (ξ₀ : Context),
      Verifiable computable (inferInstance : Primcodable (Record Entry))
        (idCommitment (Entry := Entry)).C (prefixGrowth Entry).grow
        (fun w (_ : Context) => φ w ξ₀) ∧
      ¬ Verifiable oracle () (idCommitment (Entry := Entry)).C Eq φ :=
by
  obtain ⟨ξ₁, ξ₂, hne⟩ := hnt
  refine ⟨fun _ ξ => ξ = ξ₁, ξ₁, ?_, ?_⟩
  · refine (characterization idCommitment idCommitment_C_computable
      idCommitment_VC_computablePred _).mpr ⟨?_, fun _ _ _ h _ => h⟩
    refine ⟨Unit, inferInstance, fun _ _ => True, ?_, fun _ _ => ?_⟩
    · exact ComputablePred.computable_iff.2
        ⟨fun _ => true, Computable.const _, funext fun _ => by simp⟩
    · exact ⟨fun _ => ⟨(), trivial⟩, fun _ => rfl⟩
  · exact determination_gate fun hdet => hne (((hdet [] ξ₁ ξ₂).mp rfl).symm)

/-! ## Three parameters, no fourth

The verdict's arguments, read off its signature (`Factoring.verdictAt`):
the claim, the record and context types, the split between them (the
setting's `hidden` bit), the stratum with its encodings, the reach (growth
or equality), and the commitment function with its encoding. The first
three of these are the problem's data; the split, the stratum and the reach
are the parameters; the commitment function is not one. That the list is
exhaustive is read off the signature, not proved: Lean does not quantify
over a definition's arguments. -/

/-- **Three parameters, no fourth** (Cor. 19). At the computable stratum
    over the log with contexts `Bool`: each of the three parameters moves
    some verdict, from its trivial value at the setting where nothing is
    live to its own single-condition setting
    (`Effective.Profiles.each_parameter_moves`); and the commitment
    function moves none among those admissible at a setting
    (`Factoring.verdictAt_commitment_invariant`). The list of Def. 2's
    arguments this covers, the verdict's own, is read off its signature,
    not proved. -/
theorem parameters_exactly {Entry : Type} [Denumerable Entry] :
    (∀ k : Factor, ∃ φ : Claim Entry Bool,
      Profiles.verdict ⟨false, false, false⟩ φ ∧
        ¬ Profiles.verdict (Setting.only k) φ) ∧
    (∀ {Comm₁ Comm₂ : Type} (κ₁ : Record Entry → Comm₁)
      (κ₂ : Record Entry → Comm₂) (e₁ : computable.Enc Comm₁)
      (e₂ : computable.Enc Comm₂) (s : Setting),
      Setting.Premises (S := computable) (prefixGrowth Entry) κ₁
          (inferInstance : Primcodable (Record Entry)) e₁
          (inferInstance : Primcodable Bool) s →
      Setting.Premises (S := computable) (prefixGrowth Entry) κ₂
          (inferInstance : Primcodable (Record Entry)) e₂
          (inferInstance : Primcodable Bool) s →
      ∀ φ : Claim Entry Bool,
        verdictAt (prefixGrowth Entry) κ₁ e₁ (inferInstance : Primcodable Bool)
            s φ ↔
          verdictAt (prefixGrowth Entry) κ₂ e₂
            (inferInstance : Primcodable Bool) s φ) :=
  ⟨Profiles.each_parameter_moves, fun κ₁ κ₂ e₁ e₂ s h₁ h₂ φ =>
    Factoring.verdictAt_commitment_invariant κ₁ κ₂
      (inferInstance : Primcodable (Record Entry)) e₁ e₂
      (inferInstance : Primcodable Bool) s h₁ h₂ φ⟩

/-- **Three parameters, no fourth, at any context with two values.** The
    first conjunct of `parameters_exactly` at any coded context with two
    distinct values, over the identity commitment: each parameter moves
    some verdict. The witnesses are this module's: a claim on the context
    for the split (`drop_context_unsound`), the stuck-divergence claim for
    the stratum (`drop_checkability`), and the absence claim for the reach
    (`drop_permanence`). The second conjunct is
    `Factoring.verdictAt_commitment_invariant` at that context. -/
theorem parameters_exactly_of_two_contexts {Entry Context : Type}
    [Denumerable Entry] [Primcodable Context]
    (hnt : ∃ ξ ξ' : Context, ξ ≠ ξ') :
    (∀ k : Factor, ∃ φ : Claim Entry Context,
      verdictAt (S := computable) (prefixGrowth Entry)
          (idCommitment (Entry := Entry)).C inferInstance
          (inferInstance : Primcodable Context) ⟨false, false, false⟩ φ ∧
        ¬ verdictAt (S := computable) (prefixGrowth Entry)
          (idCommitment (Entry := Entry)).C inferInstance
          (inferInstance : Primcodable Context) (Setting.only k) φ) ∧
    (∀ {Comm₁ Comm₂ : Type} (κ₁ : Record Entry → Comm₁)
      (κ₂ : Record Entry → Comm₂) (e₁ : computable.Enc Comm₁)
      (e₂ : computable.Enc Comm₂) (s : Setting),
      Setting.Premises (S := computable) (prefixGrowth Entry) κ₁
          (inferInstance : Primcodable (Record Entry)) e₁
          (inferInstance : Primcodable Context) s →
      Setting.Premises (S := computable) (prefixGrowth Entry) κ₂
          (inferInstance : Primcodable (Record Entry)) e₂
          (inferInstance : Primcodable Context) s →
      ∀ φ : Claim Entry Context,
        verdictAt (prefixGrowth Entry) κ₁ e₁
            (inferInstance : Primcodable Context) s φ ↔
          verdictAt (prefixGrowth Entry) κ₂ e₂
            (inferInstance : Primcodable Context) s φ) := by
  classical
  have hp : ∀ s, Setting.Premises (S := computable) (prefixGrowth Entry)
      (idCommitment (Entry := Entry)).C
      (inferInstance : Primcodable (Record Entry))
      (inferInstance : Primcodable (Record Entry))
      (inferInstance : Primcodable Context) s :=
    Setting.premises_of_full _ _ _ _ _ computable_closed
      idCommitment_C_computable
      ((cohesive_discrete_iff_binding _).mpr
        (prefix_commitment_binds idCommitment))
      (PrimrecPred.computablePred
        (Primrec.eq : PrimrecRel (@Eq (Record Entry))))
      (PrimrecPred.computablePred
        (Primrec.eq : PrimrecRel (@Eq Context)))
  have L := fun s φ => verdictAt_iff_live (S := computable)
    (prefixGrowth Entry) (idCommitment (Entry := Entry)).C inferInstance
    inferInstance (inferInstance : Primcodable Context) s (hp s) φ
  refine ⟨fun k => ?_, fun κ₁ κ₂ e₁ e₂ s h₁ h₂ φ =>
    Factoring.verdictAt_commitment_invariant κ₁ κ₂
      (inferInstance : Primcodable (Record Entry)) e₁ e₂
      (inferInstance : Primcodable Context) s h₁ h₂ φ⟩
  have no : ∀ φ : Claim Entry Context, verdictAt (S := computable)
      (prefixGrowth Entry) (idCommitment (Entry := Entry)).C inferInstance
      (inferInstance : Primcodable Context) ⟨false, false, false⟩ φ :=
    fun φ => (L _ φ).mpr ⟨fun h => absurd h (by decide),
      fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  cases k
  · obtain ⟨φ, ξ₀, -, hn⟩ := drop_context_unsound (Entry := Entry) hnt
    exact ⟨φ, no φ, hn⟩
  · haveI : Nonempty Context := ⟨hnt.choose⟩
    obtain ⟨φ, ho, hc⟩ :=
      drop_checkability (Entry := Entry) (Context := Context)
    refine ⟨φ, no φ, fun h => hc ?_⟩
    obtain ⟨hd, -, hm⟩ := (L ⟨true, false, true⟩ φ).mp ho
    exact (L ⟨true, true, true⟩ φ).mpr ⟨hd, fun _ => ((L _ φ).mp h).2.1 rfl, hm⟩
  · haveI : Nonempty Context := ⟨hnt.choose⟩
    obtain ⟨φ, hs, hn⟩ := drop_permanence (Context := Context)
      (Denumerable.ofNat Entry 0)
    refine ⟨φ, no φ, fun h => hn ?_⟩
    exact (L ⟨true, false, true⟩ φ).mpr
      ⟨fun _ => ((L ⟨true, true, false⟩ φ).mp hs).1 rfl,
        fun h => absurd h (by decide), fun _ => ((L _ φ).mp h).2.2 rfl⟩

end Effective.Necessity
