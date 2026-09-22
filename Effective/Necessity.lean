import Effective.NonCertifiable
import Witness.Cells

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
some claim depends on it. The other two theorems are the context leg's
supporting facts, not this shape: `drop_context` is universal — under a
single-valued context, no claim ever fails on determination — and
`context_factor_live` removes nothing, giving a monotone claim no scheme
reaches at any stratum, over any commitment.

The three ablation theorems each pair with a specific residue the cell
table (`Witness.Cells`) or the non-certifiability module
(`Effective.NonCertifiable`) already names, and each proof is short because
the witness is not new: `drop_permanence` reuses Row 3's absence claim
(the currency-holder residue — verified at a snapshot, not enduringly
sound), `drop_checkability` reuses the stuck-divergence claim (the voucher
residue — enduringly sound at the oracle stratum, not computably
certifiable), and `drop_context_unsound` reuses
`Witness.Cells.exists_undetermined_monotone`'s separating-context witness,
restated inline rather than cited, composed directly with the
determination gate (the witness-to-history residue: no scheme, at any
stratum, discharges a claim the record alone does not fix). The two
supporting theorems take their own routes: `drop_context` composes
`Core.Axes.subsingleton_context_trivializes` with `failureMode_cases`, and
`context_factor_live` composes `Witness.Cells.exists_undetermined_monotone`
with the determination gate directly. The necessity is carried entirely by
claims the development already exhibits; nothing new is posited to prove
it.
-/

namespace Effective.Necessity

open EonEalm TrichotomyComp

/-- **Drop the growth order — verify at a snapshot only.** Row 3's
    single-record absence claim (`Witness.Cells.absenceClaim`) has a
    computable snapshot-sound scheme, so under snapshot-only verification it
    reads as fully verified; yet it is not `Monotone`
    (`Witness.Cells.absenceClaim_not_monotone`), so it admits no
    enduringly-sound scheme at all. The full model — which verifies across
    growth, not at one snapshot — leaves this claim to whoever currently
    holds the currency the absence claim is about: the party who must
    re-attest that the entry is still absent as the record grows. -/
theorem drop_permanence {Entry Context : Type} [Primcodable Entry] [Nonempty Context]
    (e : Entry) (ξ : Context) :
    ∃ φ : Claim Entry Context,
      (∃ (S : Scheme (idCommitmentPC (Entry := Entry)) φ) (_ : Primcodable S.Proof),
        SnapshotSound S ∧ ComputablePred (fun p : Record Entry × S.Proof => S.V p.1 p.2)) ∧
      ¬ ∃ S : Scheme (idCommitmentPC (Entry := Entry)) φ, EnduringSound S := by
  refine ⟨Witness.Cells.absenceClaim Context e, ?_, ?_⟩
  · exact (trichotomy_snap_COMP_iff idCommitmentPC _ idCommitmentPC_C_computable).mpr
      ⟨Witness.Cells.absenceClaim_determined e,
       by
        refine ⟨Unit, inferInstance, fun w _ => e ∉ w,
          ComputablePred.not (entryMemComputable e), fun w => ?_⟩
        simp [determinedProj, Witness.Cells.absenceClaim]⟩
  · rintro ⟨S, hS⟩
    obtain ⟨_, _, hm⟩ := (trichotomy_ALL_iff idCommitmentPC _).mp ⟨S, hS⟩
    exact Witness.Cells.absenceClaim_not_monotone e ξ hm

/-- **Drop the verifier's bound — the oracle stratum.** The stuck-divergence
    claim (`Effective.NonCertifiable.stuckClaim`) has an enduringly-sound
    scheme at the oracle stratum, where `HasChecker` is vacuous, so under an
    unbounded verifier it reads as fully verified; yet it admits no
    enduringly-sound scheme whose verifier is computable
    (`stuckClaim_no_enduring_scheme`). The full model — which bounds the
    verifier to what it can actually check — leaves this claim to whoever
    vouches for the divergence the oracle merely posits. -/
theorem drop_checkability {Entry Context : Type} [Denumerable Entry] [Nonempty Context] :
    ∃ φ : Claim Entry Context,
      (∃ S : Scheme (idCommitmentPC (Entry := Entry)) φ, EnduringSound S) ∧
      ¬ ∃ (S : Scheme (idCommitmentPC (Entry := Entry)) φ) (_ : Primcodable S.Proof),
        EnduringSound S ∧ ComputablePred (fun p : Record Entry × S.Proof => S.V p.1 p.2) := by
  refine ⟨Effective.NonCertifiable.stuckClaim Context, ?_, ?_⟩
  · exact endurance_construction _ _ (Effective.NonCertifiable.stuckClaim_determined Context)
      (Effective.NonCertifiable.stuckClaim_monotone Context) (hasChecker_trivial _)
  · exact Effective.NonCertifiable.stuckClaim_no_enduring_scheme Context idCommitmentPC
      idCommitmentPC_C_computable

/-- **Drop the context, collapse half.** If `Context` is a subsingleton —
    no second value for a party's word to disagree with — then no claim's
    failure mode is determination:
    `Core.Axes.subsingleton_context_trivializes` makes every claim
    `Determined`, and `failureMode_cases` then rules out `.determination`
    for a `Determined` claim. -/
theorem drop_context {Entry Context : Type} [Nonempty Context]
    (hsub : ∀ ξ ξ' : Context, ξ = ξ') (φ : Claim Entry Context) :
    failureMode φ ≠ some .determination := by
  intro h
  rcases failureMode_cases φ with ⟨hnd, _⟩ | ⟨_, _, heq⟩ | ⟨_, _, _, heq⟩ | ⟨_, _, _, heq⟩
  · exact hnd (subsingleton_context_trivializes hsub φ)
  all_goals (rw [heq] at h; cases h)

/-- **The context factor is live once two values exist.** With a genuinely
    separating context pair, `Witness.Cells.exists_undetermined_monotone`
    already gives a `Monotone` claim that is not record-`Determined`, and
    the determination gate then forbids *any* scheme from reaching it, at
    any stratum, over any commitment: given two distinct contexts, some
    monotone claim is reached by no scheme at any stratum, over any
    commitment. This is why the context leg has content to drop in the
    first place. -/
theorem context_factor_live {Entry Context : Type} {Comm : Type}
    (Γ : Commitment Entry Comm) (hnt : ∃ ξ ξ' : Context, ξ ≠ ξ') :
    ∃ φ : Claim Entry Context, Monotone φ ∧ ¬ ∃ S : Scheme Γ φ, SnapshotSound S := by
  obtain ⟨φ, hnd, hm⟩ := Witness.Cells.exists_undetermined_monotone (Entry := Entry) hnt
  exact ⟨φ, hm, determination_gate hnd⟩

/-- **Drop the context — fix it to one value, erasing whose word it carries.**
    Starting from a genuinely separating context pair (so the context factor
    is live, as above), fixing the claim's own context argument at
    `ξ₀ = ξ₁` makes the claim `ξ₁ = ξ₁` — trivially true, computably
    enduringly-sound, and so reads as fully verified — while the same claim
    left open over `Context` admits no snapshot-sound scheme at all, by the
    determination gate. The verified form is not deep; the point is that
    the full model, which lets a claim depend on the context a party's word
    enters through, leaves the open claim undetermined until that party
    attests which context, `ξ₀` or otherwise, is the one in force. This is
    the context leg's own "reads as verified" theorem, the same shape as
    `drop_permanence` and `drop_checkability`. -/
theorem drop_context_unsound {Entry Context : Type} [Primcodable Entry] [Nonempty Context]
    (hnt : ∃ ξ ξ' : Context, ξ ≠ ξ') :
    ∃ (φ : Claim Entry Context) (ξ₀ : Context),
      (∃ (S : Scheme (idCommitmentPC (Entry := Entry)) (fun w (_ : Context) => φ w ξ₀))
          (_ : Primcodable S.Proof),
        EnduringSound S ∧ ComputablePred (fun p : Record Entry × S.Proof => S.V p.1 p.2)) ∧
      ¬ ∃ S : Scheme (idCommitmentPC (Entry := Entry)) φ, SnapshotSound S := by
  obtain ⟨ξ₁, ξ₂, hne⟩ := hnt
  refine ⟨fun _ ξ => ξ = ξ₁, ξ₁, ?_, ?_⟩
  · refine (comp_COMP_iff idCommitmentPC _ idCommitmentPC_C_computable
      idCommitmentPC_VC_computablePred).mpr ⟨fun _ _ _ => Iff.rfl, ?_, fun _ _ _ h _ => h⟩
    refine ⟨Unit, inferInstance, fun _ _ => True, ?_, fun w => ?_⟩
    · exact ComputablePred.computable_iff.2
        ⟨fun _ => true, Computable.const _, funext fun _ => by simp⟩
    · simp [determinedProj]
  · exact determination_gate fun hdet => hne (((hdet [] ξ₁ ξ₂).mp rfl).symm)

end Effective.Necessity
