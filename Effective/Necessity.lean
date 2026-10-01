import Effective.NonCertifiable
import Log.Witnesses

/-!
# Effective.Necessity — three structural parts, jointly necessary: none can be dropped

The model carries three structural parts, each relative to exactly one of
the three trust conditions (`Determined`/certifiable/`Monotone`): the
record's growth order `⊑` (what `SnapshotSound` vs. `EnduringSound`
verify against), the verifier's bound (which stratum — oracle vs.
computable — a scheme's checker is drawn from), and the ambient `Context`
(the slot a party's word about a claim enters through, left to a delegation
logic to fill; `Context` is a bare type parameter here, never a `says`/
`speaks-for` calculus of its own). "Jointly necessary" means none of the
three can be dropped, but the theorems below establish that in different
shapes. Three of them — `drop_permanence`, `drop_checkability`,
`drop_context_unsound` — are existential, not universal: each removes
exactly one part and exhibits one claim that the full model leaves to
trust, and that reads as fully verified once that part is gone. It is not
claimed that the removed part is necessary for *every* claim, only that
some claim depends on it. `context_factor_live` is not this shape either:
it removes nothing, giving a monotone claim no scheme
reaches at any stratum, over any commitment.

The three ablation theorems each pair with a specific witness the log
(`Core.Verification.AtTheLog`, `Log.Witnesses`) or the non-certifiability
module (`Effective.NonCertifiable`) already names, and each proof is short
because the witness is not new: `drop_permanence` reuses the absence claim
(the currency-holder residue — verified at a snapshot, not enduringly
sound), `drop_checkability` reuses the stuck-divergence claim (the voucher
residue — enduringly sound at the oracle stratum, not computably
certifiable), and `drop_context_unsound` reuses
`Log.Witnesses.exists_undetermined_monotone`'s separating-context witness,
restated inline rather than cited, composed directly with the
determination gate (the witness-to-history residue: no scheme, at any
stratum, discharges a claim the record alone does not fix). The supporting
theorem takes its own route: `context_factor_live` composes
`Log.Witnesses.exists_undetermined_monotone`
with the determination gate directly. The necessity is carried entirely by
claims the development already exhibits; nothing new is posited to prove
it.
-/

namespace Effective.Necessity

open Factoring Effective Log

/-- **Drop the growth order — verify at a snapshot only.** The
    single-record absence claim (`Factoring.absenceClaim`) has a
    computable snapshot-sound scheme, so under snapshot-only verification it
    reads as fully verified; yet it is not `Monotone`
    (`Factoring.absenceClaim_not_monotone`), so it admits no
    enduringly-sound scheme at all. The full model — which verifies across
    growth, not at one snapshot — leaves this claim to whoever currently
    holds the currency the absence claim is about: the party who must
    re-attest that the entry is still absent as the record grows. -/
theorem drop_permanence {Entry Context : Type} [Primcodable Entry]
    (e : Entry) (ξ : Context) :
    ∃ φ : Claim Entry Context,
      Factoring.Verifiable computable (inferInstance : Primcodable (Record Entry))
        (idCommitment (Entry := Entry)).C Eq φ ∧
      ¬ Factoring.Verifiable oracle () (idCommitment (Entry := Entry)).C (prefixGrowth Entry).grow φ := by
  refine ⟨Factoring.absenceClaim Context e, ?_, ?_⟩
  · exact (Factoring.snapshot computable_closed idCommitment.C
      (prefix_commitment_binds idCommitment) idCommitment_C_computable
      (PrimrecPred.computablePred (Primrec.eq : PrimrecRel (@Eq (Record Entry)))) _).mpr
      ⟨Unit, inferInstance, fun w _ => e ∉ w, ComputablePred.not (entryMemComputable e),
        fun _ _ => ⟨fun h => ⟨(), h⟩, fun ⟨_, h⟩ => h⟩⟩
  · intro h
    exact Factoring.absenceClaim_not_monotone e ξ
      ((characterization_oracle idCommitment _).mp h).2

/-- **Drop the verifier's bound — the oracle stratum.** The stuck-divergence
    claim (`Effective.NonCertifiable.stuckClaim`) has an enduringly-sound
    scheme at the oracle stratum, where certifiability is determination, so under an
    unbounded verifier it reads as fully verified; yet it admits no
    enduringly-sound scheme whose verifier is computable
    (`stuckClaim_no_enduring_scheme`). The full model — which bounds the
    verifier to what it can actually check — leaves this claim to whoever
    vouches for the divergence the oracle merely posits. -/
theorem drop_checkability {Entry Context : Type} [Denumerable Entry] [Nonempty Context] :
    ∃ φ : Claim Entry Context,
      Factoring.Verifiable oracle () (idCommitment (Entry := Entry)).C (prefixGrowth Entry).grow φ ∧
      ¬ Factoring.Verifiable computable (inferInstance : Primcodable (Record Entry))
        (idCommitment (Entry := Entry)).C (prefixGrowth Entry).grow φ := by
  refine ⟨Effective.NonCertifiable.stuckClaim Context, ?_, ?_⟩
  · exact endurance_construction _ _ (Effective.NonCertifiable.stuckClaim_determined Context)
      (Effective.NonCertifiable.stuckClaim_monotone Context)
  · exact Effective.NonCertifiable.stuckClaim_no_enduring_scheme Context idCommitment.C
      idCommitment_C_computable

/-- **The context factor is live once two values exist.** With a genuinely
    separating context pair, `Log.Witnesses.exists_undetermined_monotone`
    already gives a `Monotone` claim that is not record-`Determined`, and
    the determination gate then forbids *any* scheme from reaching it, at
    any stratum, over any commitment: given two distinct contexts, some
    monotone claim is reached by no scheme at any stratum, over any
    commitment. This is why the context leg has content to drop in the
    first place. -/
theorem context_factor_live {Entry Context : Type} {Comm : Type}
    (Γ : Factoring.Commitment (prefixGrowth Entry) Comm) (hnt : ∃ ξ ξ' : Context, ξ ≠ ξ') :
    ∃ φ : Claim Entry Context, Factoring.Monotone (prefixGrowth Entry) φ ∧
      ¬ Factoring.Verifiable oracle () Γ.C Eq φ := by
  obtain ⟨φ, hnd, hm⟩ := Log.Witnesses.exists_undetermined_monotone (Entry := Entry) hnt
  exact ⟨φ, hm, determination_gate hnd⟩

/-- **Drop the context — fix it to one value, erasing whose word it carries.**
    Starting from a genuinely separating context pair (so the context factor
    is live, as above), fixing the claim's own context argument at
    `ξ₀ = ξ₁` makes the claim `ξ₁ = ξ₁` — trivially true, computably
    enduringly-sound, and so reads as fully verified — while the same claim
    left open over `Context` admits no snapshot-sound scheme at all, by the
    determination gate. The verified form is not deep; the point is that
    the full model, which lets a claim depend on the context a party's word
    enters through, leaves the open claim to that party: whoever attests
    which context, `ξ₀` or otherwise, is the one in force. This is
    the context leg's own "reads as verified" theorem, the same shape as
    `drop_permanence` and `drop_checkability`. -/
theorem drop_context_unsound {Entry Context : Type} [Primcodable Entry]
    (hnt : ∃ ξ ξ' : Context, ξ ≠ ξ') :
    ∃ (φ : Claim Entry Context) (ξ₀ : Context),
      Factoring.Verifiable computable (inferInstance : Primcodable (Record Entry))
        (idCommitment (Entry := Entry)).C (prefixGrowth Entry).grow
        (fun w (_ : Context) => φ w ξ₀) ∧
      ¬ Factoring.Verifiable oracle () (idCommitment (Entry := Entry)).C Eq φ := by
  obtain ⟨ξ₁, ξ₂, hne⟩ := hnt
  refine ⟨fun _ ξ => ξ = ξ₁, ξ₁, ?_, ?_⟩
  · refine (characterization idCommitment idCommitment_C_computable
      idCommitment_VC_computablePred _).mpr ⟨?_, fun _ _ _ h _ => h⟩
    refine ⟨Unit, inferInstance, fun _ _ => True, ?_, fun _ _ => ?_⟩
    · exact ComputablePred.computable_iff.2
        ⟨fun _ => true, Computable.const _, funext fun _ => by simp⟩
    · exact ⟨fun _ => ⟨(), trivial⟩, fun _ => rfl⟩
  · exact determination_gate fun hdet => hne (((hdet [] ξ₁ ξ₂).mp rfl).symm)

end Effective.Necessity
