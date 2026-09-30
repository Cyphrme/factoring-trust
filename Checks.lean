import Core
import Effective
import Transport
import Witness
import Ceiling
import Instance
import Checks.Laws
import Checks.AxiomScan
import Lean.Elab.Command

/-!
# Checks — the axiom footprint evaluator and non-vacuity instances

The development adds no axiom to Lean's own three (`propext`,
`Classical.choice`, `Quot.sound`), and this file fails the build otherwise:
it pins its flagship theorems' `#print axioms` footprints within
those three and rejects any axiom declared in a project module. `Entry` and
`Context` are parameters (`Core.lean`'s module doc), and the kernel-checked
instances here show the parameters' hypotheses are jointly satisfiable.

## Why this library, and not one of the six

The flagships checked below span all six of the project's libraries
(`Core`, `Witness`, `Ceiling`, `Effective`, `Transport`, `Instance`), and
each of the six is layered so that none imports all the others — `Core` in
particular stays import-free of everything downstream, by design
(`Core.lean`'s own TCB note). A file living inside any one of them could not
import the rest without breaking that layering. `Checks` sits above all six
instead, and imports every one of them: `Core`, `Witness`, `Ceiling`,
`Effective`, `Transport` and `Instance` for the flagship footprints above,
the same `Instance` import also letting the wider axiom scan below actually
see its declarations. It is its own default-built `lean_lib` target
(`lakefile.toml`) so `lake build` always re-runs it.

## Reading the five sections

`#guard_msgs in #print axioms <name>` below is red/green: it fails the
build the moment `<name>`'s printed axiom list stops matching the exact
text recorded above it, so a foreign axiom entering any of these
flagships' proof terms is a build failure, not a silent
regression. The `#rests_on` block after them pins which laws each law's
proof is built from (`Checks.Laws`), in the same red/green way. The
instances afterward are `theorem`/`example` declarations
that apply a non-vacuity witness at concrete types with every hypothesis
discharged — `Context := Bool`, `Entry := ℕ`, and concrete alphabet chains
of varying depth for the transport/lifting witnesses — the same parameters
whose axiom-freedom this file's first section establishes are also shown
here to admit a real inhabitant. The `run_cmd` near the end checks the wider
requirement directly, independent of the flagships: no `axiom` declaration
anywhere in this project's own modules, reachable or not. The final section,
`#axiom_scan` (`Checks.AxiomScan`), closes the same directive from the other
side: not "no declared axiom", but "no declaration — flagship or not,
reachable from one or not — depends on an axiom outside the three", which is
what actually catches a stray `sorry`.
-/

/-! ## The axiom footprint, flagship by flagship -/

/--
info: 'Factoring.trichotomy' does not depend on any axioms
-/
#guard_msgs in
#print axioms Factoring.trichotomy

/--
info: 'Factoring.snapshot' does not depend on any axioms
-/
#guard_msgs in
#print axioms Factoring.snapshot

/--
info: 'EonEalm.prefix_commitment_binds' does not depend on any axioms
-/
#guard_msgs in
#print axioms EonEalm.prefix_commitment_binds

/--
info: 'Factoring.Certifiable.determined' does not depend on any axioms
-/
#guard_msgs in
#print axioms Factoring.Certifiable.determined

/--
info: 'EonEalm.certifiable_iff_proj' depends on axioms: [Classical.choice]
-/
#guard_msgs in
#print axioms EonEalm.certifiable_iff_proj

/--
info: 'TrichotomyComp.trichotomy_over' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TrichotomyComp.trichotomy_over

/--
info: 'Factoring.unique_fibred' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Factoring.unique_fibred

/--
info: 'TrichotomyComp.factoring_canonical' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TrichotomyComp.factoring_canonical

/--
info: 'Witness.Grammar.Cell.bits_iff' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Witness.Grammar.Cell.bits_iff

/--
info: 'Effective.Cells.cells_realized' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Effective.Cells.cells_realized

/--
info: 'Instance.SelfInstance.grades_machineOnly' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Instance.SelfInstance.grades_machineOnly

/--
info: 'Instance.SelfInstance.grades_readerAdmitting' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Instance.SelfInstance.grades_readerAdmitting

/--
info: 'EonEalm.presence_endures_iff_erases_nothing' depends on axioms: [Classical.choice]
-/
#guard_msgs in
#print axioms EonEalm.presence_endures_iff_erases_nothing

/--
info: 'Witness.PositionalGrammar.denote_context_blind_empty' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Witness.PositionalGrammar.denote_context_blind_empty

/--
info: 'Witness.PositionalGrammar.no_term_denotes_context_claim' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Witness.PositionalGrammar.no_term_denotes_context_claim

/--
info: 'Instance.PositionalWindow.count_certCost' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Instance.PositionalWindow.count_certCost

/--
info: 'EonEalm.snapshot_characterization' depends on axioms: [propext, Classical.choice]
-/
#guard_msgs in
#print axioms EonEalm.snapshot_characterization

/--
info: 'EonEalm.endurance_iff_monotone' depends on axioms: [propext, Classical.choice]
-/
#guard_msgs in
#print axioms EonEalm.endurance_iff_monotone

/--
info: 'EonEalm.trichotomy_at' depends on axioms: [Classical.choice]
-/
#guard_msgs in
#print axioms EonEalm.trichotomy_at

/--
info: 'EonEalm.determined_monotone_of_enduringAt' does not depend on any axioms
-/
#guard_msgs in
#print axioms EonEalm.determined_monotone_of_enduringAt

/--
info: 'TrichotomyComp.trichotomy_snap_COMP_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TrichotomyComp.trichotomy_snap_COMP_iff

/--
info: 'TrichotomyComp.certifiability_trilemma_impossibility' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TrichotomyComp.certifiability_trilemma_impossibility

/--
info: 'Effective.NonCertifiable.stuckClaim_not_computableMembership' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Effective.NonCertifiable.stuckClaim_not_computableMembership

/--
info: 'Witness.Grammar.Term.cell_surjective' does not depend on any axioms
-/
#guard_msgs in
#print axioms Witness.Grammar.Term.cell_surjective

/--
info: 'Witness.Grammar.no_term_denotes_context_claim' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Witness.Grammar.no_term_denotes_context_claim

/--
info: 'Ceiling.total_subset_provenance_floor' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Ceiling.total_subset_provenance_floor

/--
info: 'Ceiling.trustSurface_partition' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Ceiling.trustSurface_partition

/--
info: 'Ceiling.card_trustSurface_anti_snapshot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Ceiling.card_trustSurface_anti_snapshot

/--
info: 'Ceiling.distance_anti_snapshot_of_provenance_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Ceiling.distance_anti_snapshot_of_provenance_floor

/--
info: 'Ceiling.distance_diamond' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Ceiling.distance_diamond

/--
info: 'Ceiling.distance_diamond_shared' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Ceiling.distance_diamond_shared

/--
info: 'Trichotomy.Transport.forced_of_readsLift' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Trichotomy.Transport.forced_of_readsLift

/--
info: 'Effective.Lifting.lift_snapshot_scheme_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Effective.Lifting.lift_snapshot_scheme_iff

/--
info: 'Trichotomy.Transport.neutral_cannot_cure' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Trichotomy.Transport.neutral_cannot_cure

/--
info: 'Trichotomy.Transport.enduringScheme_imageSound_iff' depends on axioms: [Classical.choice]
-/
#guard_msgs in
#print axioms Trichotomy.Transport.enduringScheme_imageSound_iff

/--
info: 'Trichotomy.Transport.LiftChain.verifierOf_spec' does not depend on any axioms
-/
#guard_msgs in
#print axioms Trichotomy.Transport.LiftChain.verifierOf_spec

/--
info: 'Effective.Lifting.lift_snapshot_scheme_of_membership' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Effective.Lifting.lift_snapshot_scheme_of_membership

/--
info: 'Trichotomy.Transport.liftedAndVerifier_imageSound' does not depend on any axioms
-/
#guard_msgs in
#print axioms Trichotomy.Transport.liftedAndVerifier_imageSound

/--
info: 'Trichotomy.Transport.LiftChain.andScheme_enduringSound' depends on axioms: [propext, Classical.choice]
-/
#guard_msgs in
#print axioms Trichotomy.Transport.LiftChain.andScheme_enduringSound

/--
info: 'Effective.HonestGrammar.CTerm_no_overclaim' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Effective.HonestGrammar.CTerm_no_overclaim

/--
info: 'Effective.HonestGrammar.row1_cannot_overclaim' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Effective.HonestGrammar.row1_cannot_overclaim

/--
info: 'Effective.HonestGrammar.row3_cannot_overclaim' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Effective.HonestGrammar.row3_cannot_overclaim

/--
info: 'Effective.PositionalHonest.term_cell_positive_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Effective.PositionalHonest.term_cell_positive_sound

/--
info: 'Effective.PositionalHonest.CTerm_no_overclaim' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Effective.PositionalHonest.CTerm_no_overclaim

/--
info: 'Effective.PositionalHonest.row1_cannot_overclaim' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Effective.PositionalHonest.row1_cannot_overclaim

/--
info: 'Effective.PositionalHonest.row3_cannot_overclaim' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Effective.PositionalHonest.row3_cannot_overclaim

/--
info: 'Effective.Composition.and_closed_row1_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Effective.Composition.and_closed_row1_comp

/--
info: 'Effective.Composition.or_closed_row1_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Effective.Composition.or_closed_row1_comp

/--
info: 'Witness.Connectives.holds_and' depends on axioms: [propext, Classical.choice]
-/
#guard_msgs in
#print axioms Witness.Connectives.holds_and

/--
info: 'Witness.Connectives.holds_or' depends on axioms: [propext, Classical.choice]
-/
#guard_msgs in
#print axioms Witness.Connectives.holds_or

/--
info: 'Witness.Connectives.holds_not' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Witness.Connectives.holds_not

/--
info: 'Witness.Connectives.no_exact_rule' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Witness.Connectives.no_exact_rule

/--
info: 'Effective.Connectives.Tagged.no_overclaim' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Effective.Connectives.Tagged.no_overclaim

/--
info: 'Effective.Connectives.and_optimal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Effective.Connectives.and_optimal

/--
info: 'Effective.Connectives.or_optimal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Effective.Connectives.or_optimal

/--
info: 'Effective.Connectives.not_optimal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Effective.Connectives.not_optimal

/--
info: 'Effective.Connectives.sound_rules_below' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Effective.Connectives.sound_rules_below

/--
info: 'Witness.Positional.isLocalHom_iff_fold' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Witness.Positional.isLocalHom_iff_fold

/--
info: 'Witness.PositionalBoundary.representation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Witness.PositionalBoundary.representation

/--
info: 'Witness.PositionalBoundary.representation_fold' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Witness.PositionalBoundary.representation_fold

/--
info: 'Witness.PositionalBoundary.compactMonoid' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Witness.PositionalBoundary.compactMonoid

/--
info: 'Witness.PositionalBoundary.compactRange_prefix_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Witness.PositionalBoundary.compactRange_prefix_le

/--
info: 'Instance.Consistency.compactPrefixClaim' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Instance.Consistency.compactPrefixClaim

/--
info: 'Instance.Consistency.compactPrefixScheme_certLen' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Instance.Consistency.compactPrefixScheme_certLen

/--
info: 'Instance.Consistency.compactRoot' does not depend on any axioms
-/
#guard_msgs in
#print axioms Instance.Consistency.compactRoot

/--
info: 'Instance.Consistency.extends_of_accepted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Instance.Consistency.extends_of_accepted

/--
info: 'Instance.Consistency.entriesComb_rootBinding' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Instance.Consistency.entriesComb_rootBinding

/--
info: 'Instance.PositionalWindow.positionalWindow_representation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Instance.PositionalWindow.positionalWindow_representation

/--
info: 'Instance.PositionalWindow.compactWindow_representation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Instance.PositionalWindow.compactWindow_representation

/--
info: 'Instance.PositionalWindow.accepted_verifies' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Instance.PositionalWindow.accepted_verifies

/--
info: 'Instance.PositionalWindow.compact_nonOverRevealing' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Instance.PositionalWindow.compact_nonOverRevealing

/--
info: 'Witness.PositionalGrammar.coverage' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Witness.PositionalGrammar.coverage

/--
info: 'Witness.PositionalGrammar.coverage_moving' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Witness.PositionalGrammar.coverage_moving

/--
info: 'Witness.PositionalGrammar.coverage_flat' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Witness.PositionalGrammar.coverage_flat

/--
info: 'Witness.PositionalGrammar.adequacy_nominative' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Witness.PositionalGrammar.adequacy_nominative

/--
info: 'Witness.PositionalGrammar.checkedFixed_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Witness.PositionalGrammar.checkedFixed_sound

/--
info: 'Instance.PositionalWindow.positionalWindowScheme_certCost' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Instance.PositionalWindow.positionalWindowScheme_certCost

/--
info: 'Instance.PositionalWindow.list_not_foldBounded' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Instance.PositionalWindow.list_not_foldBounded

/--
info: 'Instance.OffImage.positionalWindowScheme_not_imageSound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Instance.OffImage.positionalWindowScheme_not_imageSound

/--
info: 'Instance.Consistency.compact_foldBounded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Instance.Consistency.compact_foldBounded

/--
info: 'Instance.Consistency.compactPrefixScheme_certCost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Instance.Consistency.compactPrefixScheme_certCost

/--
info: 'Effective.Necessity.drop_permanence' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Effective.Necessity.drop_permanence

/--
info: 'Effective.Necessity.drop_checkability' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Effective.Necessity.drop_checkability

/--
info: 'Effective.Necessity.drop_context' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Effective.Necessity.drop_context

/--
info: 'Effective.Necessity.context_factor_live' does not depend on any axioms
-/
#guard_msgs in
#print axioms Effective.Necessity.context_factor_live

/--
info: 'Effective.Necessity.drop_context_unsound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Effective.Necessity.drop_context_unsound

/--
info: 'Factoring.record_more_keeps' does not depend on any axioms
-/
#guard_msgs in
#print axioms Factoring.record_more_keeps

/--
info: 'Factoring.record_more_keeps_certifiable' does not depend on any axioms
-/
#guard_msgs in
#print axioms Factoring.record_more_keeps_certifiable

/--
info: 'Factoring.record_more_gains' does not depend on any axioms
-/
#guard_msgs in
#print axioms Factoring.record_more_gains

/--
info: 'Factoring.record_all_least_owed' does not depend on any axioms
-/
#guard_msgs in
#print axioms Factoring.record_all_least_owed

/--
info: 'Factoring.certifiableUnder_iff_given' does not depend on any axioms
-/
#guard_msgs in
#print axioms Factoring.certifiableUnder_iff_given

/--
info: 'TrichotomyComp.certifiableUnder_iff_given' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TrichotomyComp.certifiableUnder_iff_given

/--
info: 'Factoring.enforceable_iff_certifiable' does not depend on any axioms
-/
#guard_msgs in
#print axioms Factoring.enforceable_iff_certifiable

/--
info: 'Factoring.writeOnce_iff' does not depend on any axioms
-/
#guard_msgs in
#print axioms Factoring.writeOnce_iff

/--
info: 'Instance.Identity.oneView_agreement_undetermined' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Instance.Identity.oneView_agreement_undetermined

/--
info: 'Instance.Identity.divergence_enduring' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Instance.Identity.divergence_enduring

/--
info: 'Effective.Conservation.erasurePullback_certifiable_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Effective.Conservation.erasurePullback_certifiable_iff

/--
info: 'EonEalm.erases_nothing_of_presence_verifiable' depends on axioms: [Classical.choice]
-/
#guard_msgs in
#print axioms EonEalm.erases_nothing_of_presence_verifiable

/--
info: 'TrichotomyComp.presence_endures_iff_erases_nothing_COMP' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TrichotomyComp.presence_endures_iff_erases_nothing_COMP

/-! ## What each law rests on

`#rests_on` (`Checks.Laws`) reads each law's proof terms and prints the laws
it is built from, by content: a biconditional of the characterization is
charged only by the half a proof uses. The block below pins that output, so
a proof that starts or stops resting on a law fails the build. -/

/--
info: Determination: —
Certifiability: —
Endurance: —
Incompressibility: —
Erasure: Endurance, the characterization's sufficiency
Admission: Endurance
Refutation: the characterization's sufficiency
Equivocation: Determination, Endurance, Incompressibility, the characterization's sufficiency
Grounding: Determination
Least owed: —
Conservation: —
Image: —
Composition: —
Boundary: —
-/
#guard_msgs in
#rests_on

/-! ## Non-vacuity by instance -/

namespace Checks

open EonEalm

/-- (a) `exists_undetermined_claim` at `Context := Bool`: `Determined` is a
    genuine restriction over a genuinely two-valued context, not a vacuous
    one, for any entry alphabet. -/
example {Entry : Type} : ∃ φ : Claim Entry Bool, ¬ Determined φ :=
  exists_undetermined_claim ⟨true, false, by decide⟩

/-- (b), first half: the `(D, ¬C, M)` witness's non-certifiability, at
    `Entry := ℕ` under Mathlib's `Denumerable ℕ` — the alphabet hypothesis
    `Effective.NonCertifiable` needs is met by the simplest possible
    alphabet. -/
example : ¬ TrichotomyComp.ComputableMembership
    (determinedProj (Effective.NonCertifiable.stuckClaim (Entry := ℕ) Bool)
      (Effective.NonCertifiable.stuckClaim_determined Bool)) :=
  Effective.NonCertifiable.stuckClaim_not_computableMembership Bool

/-- (b), second half: the same witness lifted through a concrete computable
    injective carrier — `Record ℕ → ℕ` via `Encodable.encode`, with `CA` the
    identity and `ΓB` the computable identity commitment (`idCommitmentComp`)
    — has no computable-verifier snapshot-sound scheme either. -/
example :
    ¬ ∃ (S : Scheme (idCommitmentComp (Entry := ℕ))
          (Trichotomy.Transport.liftedClaim (Context := Bool)
            (Encodable.encode : Record ℕ → ℕ) (id : Record ℕ → Record ℕ)
            (determinedProj (Effective.NonCertifiable.stuckClaim (Entry := ℕ) Bool)
              (Effective.NonCertifiable.stuckClaim_determined Bool))))
        (_ : Primcodable S.Proof),
        SnapshotSound S ∧ ComputablePred (fun p : Record ℕ × S.Proof => S.V p.1 p.2) :=
  Effective.Lifting.stuck_lift_no_snapshot_scheme (Context := Bool)
    (Encodable.encode : Record ℕ → ℕ) Computable.encode Encodable.encode_injective
    (id : Record ℕ → Record ℕ) Computable.id (fun _ _ h => h)
    (idCommitmentComp (Entry := ℕ)) Computable.id

open Trichotomy.Transport in
/-- (c), first half: `readsLift_of` at concrete alphabets (`EA := Bool`,
    `EB := Record Bool`) with a concrete injective carrier (`id`) and a
    non-constant verifier that accepts exactly the record `[true]` — every
    hypothesis discharged, not merely named. The verifier genuinely
    discriminates: it rejects `[false]` (below), so this is not the
    always-accepting verifier in disguise. -/
example : ReadsLift (EA := Bool) (EB := Record Bool) (CommA := Record Bool)
    id id (fun w => w = [true]) ⟨Unit, fun h _ => h = [true]⟩ :=
  readsLift_of id id ⟨Unit, fun h _ => h = [true]⟩
    (fun _ hψ => ⟨(), hψ⟩) (fun h _ hv => ⟨h, rfl, hv⟩)

/-- The witness verifier above is not the always-accepting one: it provably
    rejects `[false]`. -/
example :
    ¬ (⟨Unit, fun h (_ : Unit) => h = [true]⟩ :
        Trichotomy.Transport.Verifier (Record Bool)).V [false] () := by decide

open Trichotomy.Transport in
/-- (c), second half: `liftingScheme_enduringSound` at the same concrete
    alphabets and non-constant verifier, over the computable identity
    commitment as the concrete `Γ`. -/
example :
    EnduringSound
      (liftingScheme (Context := Unit) (EA := Bool) (EB := Record Bool)
        id id (S := ⟨Unit, fun h _ => h = [true]⟩) (ψ := fun w => w = [true])
        (fun _ hψ => ⟨(), hψ⟩) (fun h _ hv => ⟨h, rfl, hv⟩)
        (idCommitmentComp (Entry := Record Bool))) :=
  liftingScheme_enduringSound (Context := Unit) id id ⟨Unit, fun h _ => h = [true]⟩
    (fun _ hψ => ⟨(), hψ⟩) (fun h _ hv => ⟨h, rfl, hv⟩)
    (idCommitmentComp (Entry := Record Bool))

/-- (d) one inclusion-claim witness at `Entry := ℕ`: row 1's verifiable
    cell, determined and monotone, over a concrete entry and context. -/
example : Determined (Witness.Cells.inclusionClaim (Entry := ℕ) Bool 3) ∧
    Monotone (Witness.Cells.inclusionClaim (Entry := ℕ) Bool 3) :=
  ⟨Witness.Cells.inclusionClaim_determined 3, Witness.Cells.inclusionClaim_monotone 3⟩

/-- (e) the positive side of `lift_snapshot_scheme_iff` at `Entry := ℕ`: a
    lifted inclusion claim (A's claim "entry 3 is in the record"), with the
    computable injective carrier `Encodable.encode` and `idCommitmentComp` —
    B then has a computable snapshot-sound scheme. With (b)'s `stuckClaim`
    instance above, both sides of the iff occur. -/
example :
    ∃ (S : Scheme (idCommitmentComp (Entry := ℕ))
          (Trichotomy.Transport.liftedClaim (Context := Bool)
            (Encodable.encode : Record ℕ → ℕ) (id : Record ℕ → Record ℕ)
            (determinedProj (TrichotomyComp.inclusionClaim (Entry := ℕ) Bool 3)
              (TrichotomyComp.inclusionClaim_determined Bool 3))))
        (_ : Primcodable S.Proof),
        SnapshotSound S ∧ ComputablePred (fun p : Record ℕ × S.Proof => S.V p.1 p.2) :=
  (Effective.Lifting.lift_snapshot_scheme_iff (Context := Bool)
      (Encodable.encode : Record ℕ → ℕ) Computable.encode Encodable.encode_injective
      (id : Record ℕ → Record ℕ) Computable.id (fun _ _ h => h)
      (determinedProj (TrichotomyComp.inclusionClaim (Entry := ℕ) Bool 3)
        (TrichotomyComp.inclusionClaim_determined Bool 3))
      (idCommitmentComp (Entry := ℕ)) Computable.id).mpr
    (TrichotomyComp.inclusionClaim_computableMembership (Entry := ℕ) Bool 3)

/-- (f) `VCImageSound` holds for the identity commitment: the
    characterization's condition is satisfiable, while
    `enduringScheme_not_imageSound` shows it is not automatic. This is
    satisfied only by surjectivity, though: `idCommitment.C = id` commits
    every value, so `VCImageSound` holds here whatever `VC` does. Instance
    (f′) below gives the condition's genuine content, where `C` is not
    surjective. -/
example : Trichotomy.Transport.VCImageSound (idCommitment (Entry := Bool)) :=
  fun _ h _ _ => ⟨h, rfl⟩

/-- (f′) A lawful commitment with `C := some`, image-sound because `VC` is
    narrowed to accept only between `some` values — never to the target
    `none`. It shares `C := some` with `enduringScheme_not_imageSound`'s
    witness and differs only in `VC`: that witness's `VC` also accepts to the
    target `none` from any source, and `none` is no record's commitment, which
    is exactly what breaks image soundness there. -/
def someImageSoundCommitment : Commitment Bool (Option (Record Bool)) where
  VCProof := Unit
  C := some
  VC := fun h₀ h _ => ∃ w₀ w, h₀ = some w₀ ∧ h = some w ∧ Ext w₀ w
  soundness := by
    rintro w₀ w h₀ h _ ⟨a, b, rfl, rfl, hab⟩ h0 hh
    simp at h0 hh; subst h0; subst hh; exact hab
  completeness := fun w₀ w hext => ⟨(), w₀, w, rfl, rfl, hext⟩

open Trichotomy.Transport in
/-- (f′), the condition itself: `someImageSoundCommitment` is `VCImageSound`. -/
example : VCImageSound someImageSoundCommitment := by
  rintro w₀ h π ⟨w₀', w, hw₀, rfl, _⟩
  exact ⟨w, rfl⟩

open Trichotomy.Transport in
/-- (g) a concrete `LiftChain` of depth two — base, step, step — at concrete
    alphabets, with the non-constant base claim and rejecting verifier from
    (c) above, threaded through two further `id` lifts. -/
def liftChainDepthTwo :
    LiftChain (Record (Record Bool)) (Record (Record (Record Bool))) id
      (lift (id : Record (Record Bool) → Record (Record Bool)) id
        (lift (id : Record Bool → Record Bool) id (fun w => w = [true]))) :=
  .step (.step (.base id (fun w => w = [true]) ⟨Unit, fun h _ => h = [true]⟩
      (fun _ hψ => ⟨(), hψ⟩) (fun h _ hv => ⟨h, rfl, hv⟩)) id id) id id

open Trichotomy.Transport in
/-- (g), first half: `verifierOf_spec` applied to the depth-two chain — the
    *explicit* verifier `liftChainDepthTwo.verifierOf`, not a bare
    existential, is complete and image-sound for the twice-lifted claim. -/
example :
    (∀ w, lift (id : Record (Record Bool) → Record (Record Bool)) id
            (lift (id : Record Bool → Record Bool) id (fun w => w = [true])) w →
      ∃ c, liftChainDepthTwo.verifierOf.V (id w) c) ∧
    ∀ h c, liftChainDepthTwo.verifierOf.V h c → ∃ w, id w = h ∧
      lift (id : Record (Record Bool) → Record (Record Bool)) id
        (lift (id : Record Bool → Record Bool) id (fun w => w = [true])) w :=
  liftChainDepthTwo.verifierOf_spec

open Trichotomy.Transport in
/-- (g), second half: the explicit depth-two verifier is not the
    always-accepting verifier — it provably rejects `[[[false]]]`. What makes
    the chain result contentful is the first half's statement, which names
    `liftChainDepthTwo.verifierOf` itself; this rejection shows that named
    verifier discriminates. -/
example : ¬ ∃ c, liftChainDepthTwo.verifierOf.V [[[false]]] c := by
  rintro ⟨⟨wB, hA, wB1, hA1, _⟩, hwB, hA_mem, hwB1, hA1_mem, hA1_eq⟩
  simp only [LiftChain.verifierOf, id] at hwB hA_mem hwB1 hA1_mem hA1_eq
  subst hwB
  have hA_eq : hA = [[false]] := List.mem_singleton.mp hA_mem
  subst hA_eq
  subst hwB1
  have hA1_eq' : hA1 = [false] := List.mem_singleton.mp hA1_mem
  rw [hA1_eq'] at hA1_eq
  exact absurd hA1_eq (by decide)

open Trichotomy.Transport in
/-- (h) a concrete `LiftChain` of depth two mixing `stepAnd` and `step`: `base`
    (Bool, the non-constant claim and rejecting verifier from (c) above),
    `stepAnd` (Record Bool, conjoining the native claim "the record has
    exactly one entry" with its own checker), then a further `step` (Record
    (Record Bool)). -/
def liftChainStepAndThenStep :
    LiftChain (Record (Record Bool)) (Record (Record (Record Bool))) id
      (lift (id : Record (Record Bool) → Record (Record Bool)) id
        (fun w => lift (id : Record Bool → Record Bool) id (fun w => w = [true]) w ∧
          w.length = 1)) :=
  .step (.stepAnd (.base id (fun w => w = [true]) ⟨Unit, fun h _ => h = [true]⟩
      (fun _ hψ => ⟨(), hψ⟩) (fun h _ hv => ⟨h, rfl, hv⟩))
    id id (fun w => w.length = 1) Unit (fun w _ => w.length = 1)
    (fun _ => ⟨fun h => ⟨(), h⟩, fun ⟨_, h⟩ => h⟩)) id id

open Trichotomy.Transport in
/-- (h), first half: `verifierOf_spec` applied to the mixed depth-two chain —
    the *explicit* verifier `liftChainStepAndThenStep.verifierOf`, built from
    `liftedAndVerifier` at the `stepAnd` hop and `liftedVerifier` at the
    `step` hop, not a bare existential, is complete and image-sound for the
    claim the chain reaches. -/
example :
    (∀ w, lift (id : Record (Record Bool) → Record (Record Bool)) id
            (fun w => lift (id : Record Bool → Record Bool) id (fun w => w = [true]) w ∧
              w.length = 1) w →
      ∃ c, liftChainStepAndThenStep.verifierOf.V (id w) c) ∧
    ∀ h c, liftChainStepAndThenStep.verifierOf.V h c → ∃ w, id w = h ∧
      lift (id : Record (Record Bool) → Record (Record Bool)) id
        (fun w => lift (id : Record Bool → Record Bool) id (fun w => w = [true]) w ∧
          w.length = 1) w :=
  liftChainStepAndThenStep.verifierOf_spec

open Trichotomy.Transport in
/-- (h′) A concrete depth-one `stepAnd` chain, isolating the native conjunct:
    A's records are over `Bool`, B's over `Record Bool`; B carries A's
    commitments (A records themselves, `CA := id`) and adds the native claim
    "B's record has exactly one entry". -/
def liftChainStepAndOnly :
    LiftChain (Record Bool) (Record (Record Bool)) id
      (fun w => lift (id : Record Bool → Record Bool) id (fun w => w = [true]) w ∧
        w.length = 1) :=
  .stepAnd (.base (id : Record Bool → Record Bool) (fun w => w = [true])
      ⟨Unit, fun h _ => h = [true]⟩ (fun _ hψ => ⟨(), hψ⟩) (fun h _ hv => ⟨h, rfl, hv⟩))
    id id (fun w => w.length = 1) Unit (fun w _ => w.length = 1)
    (fun _ => ⟨fun h => ⟨(), h⟩, fun ⟨_, h⟩ => h⟩)

open Trichotomy.Transport in
/-- (h′), the rejection: the native conjunct bites. A B record carrying the
    right A commitment twice satisfies the lift but not the native claim
    "exactly one entry", and the chain's verifier rejects it — the same
    probe as (g)'s, now against `stepAnd`'s verifier rather than a pure lift. -/
example : ¬ ∃ c, liftChainStepAndOnly.verifierOf.V [[true], [true]] c := by
  rintro ⟨⟨wB, _, _, _⟩, hwB, _, _, hlen⟩
  simp only [id] at hwB hlen
  subst hwB
  simp at hlen

/-! ### (i) the head's example: four results settled in one record, three more
verified by the next record's own scheme -/

section HeadChain

open Trichotomy.Transport
open Witness.Composition

/-- A's four readings: whether the record's entries 0 through 3 are `true`
    (`List.getD` defaults a missing entry to `false`, so a record shorter
    than the position in question fails that reading). -/
def headChainP0 (w : Record Bool) : Prop := w.getD 0 false = true
def headChainP1 (w : Record Bool) : Prop := w.getD 1 false = true
def headChainP2 (w : Record Bool) : Prop := w.getD 2 false = true
def headChainP3 (w : Record Bool) : Prop := w.getD 3 false = true

/-- A's claim: the four readings above, conjoined — four independent,
    non-constant, decidable record predicates (the four
    `headChainP*`-independence examples below each exhibit a record where
    the other three hold and it alone fails). -/
def headChainψ (w : Record Bool) : Prop :=
  headChainP0 w ∧ headChainP1 w ∧ headChainP2 w ∧ headChainP3 w

/-- A's verifier: checks all four readings of `headChainψ`. -/
def headChainS : Verifier (Record Bool) := ⟨Unit, fun h _ => headChainψ h⟩

/-- The base link of the head's chain: one record, `headChainS` checking the
    four-conjunct claim. -/
def headChainPrev : LiftChain Bool (Record Bool) id headChainψ :=
  .base id headChainψ headChainS (fun _ hψ => ⟨(), hψ⟩) (fun h _ hv => ⟨h, rfl, hv⟩)

/-- `headChainS` is not the always-accepting verifier: it provably rejects
    `[false]` — its first reading, entry 0, is `false`, not `true`. -/
example : ¬ headChainS.V [false] () := by
  unfold headChainS headChainψ headChainP0 headChainP1 headChainP2 headChainP3
  decide

/-- Independence: `headChainP0` can fail while the other three hold. -/
example :
    ¬ headChainP0 [false, true, true, true] ∧ headChainP1 [false, true, true, true] ∧
      headChainP2 [false, true, true, true] ∧ headChainP3 [false, true, true, true] := by
  unfold headChainP0 headChainP1 headChainP2 headChainP3; decide

/-- Independence: `headChainP1` can fail while the other three hold. -/
example :
    headChainP0 [true, false, true, true] ∧ ¬ headChainP1 [true, false, true, true] ∧
      headChainP2 [true, false, true, true] ∧ headChainP3 [true, false, true, true] := by
  unfold headChainP0 headChainP1 headChainP2 headChainP3; decide

/-- Independence: `headChainP2` can fail while the other three hold. -/
example :
    headChainP0 [true, true, false, true] ∧ headChainP1 [true, true, false, true] ∧
      ¬ headChainP2 [true, true, false, true] ∧ headChainP3 [true, true, false, true] := by
  unfold headChainP0 headChainP1 headChainP2 headChainP3; decide

/-- Independence: `headChainP3` can fail while the other three hold. -/
example :
    headChainP0 [true, true, true, false] ∧ headChainP1 [true, true, true, false] ∧
      headChainP2 [true, true, true, false] ∧ ¬ headChainP3 [true, true, true, false] := by
  unfold headChainP0 headChainP1 headChainP2 headChainP3; decide

/-- B's alphabet: entries are A-commitments, `Record Bool` itself (the identity
    carrier `id`, injective). -/
abbrev HeadChainB := Record Bool

/-- The A commitment all four of `headChainψ`'s readings hold at — carried by
    B's record below as the value the lift is witnessed through. -/
def headChainE1 : HeadChainB := [true, true, true, true]
def headChainE2 : HeadChainB := [false]
def headChainE3 : HeadChainB := [true, true]

theorem headChainψ_E1 : headChainψ headChainE1 := by
  unfold headChainψ headChainP0 headChainP1 headChainP2 headChainP3 headChainE1; decide

/-- B's three native claims, the `inclusionClaim` shape
    (`Effective/Trichotomy.lean`): membership of a fixed A-commitment. -/
def headChainC1 : Claim HeadChainB Bool := fun w _ => headChainE1 ∈ w
def headChainC2 : Claim HeadChainB Bool := fun w _ => headChainE2 ∈ w
def headChainC3 : Claim HeadChainB Bool := fun w _ => headChainE3 ∈ w

theorem headChainC1_det : Determined headChainC1 := fun _ _ _ => Iff.rfl
theorem headChainC2_det : Determined headChainC2 := fun _ _ _ => Iff.rfl
theorem headChainC3_det : Determined headChainC3 := fun _ _ _ => Iff.rfl

theorem headChainC1_mono : Monotone headChainC1 := by
  intro w w' _ hmem hext; obtain ⟨u, hu⟩ := hext; rw [hu]; exact List.mem_append_left u hmem
theorem headChainC2_mono : Monotone headChainC2 := by
  intro w w' _ hmem hext; obtain ⟨u, hu⟩ := hext; rw [hu]; exact List.mem_append_left u hmem
theorem headChainC3_mono : Monotone headChainC3 := by
  intro w w' _ hmem hext; obtain ⟨u, hu⟩ := hext; rw [hu]; exact List.mem_append_left u hmem

/-- Independence: B's first native claim can fail while the other two hold —
    a record carrying `headChainE2` and `headChainE3`, not `headChainE1`. -/
example :
    ¬ headChainC1 [headChainE2, headChainE3] true ∧ headChainC2 [headChainE2, headChainE3] true ∧
      headChainC3 [headChainE2, headChainE3] true := by
  unfold headChainC1 headChainC2 headChainC3 headChainE1 headChainE2 headChainE3; decide

/-- Independence: B's second native claim can fail while the other two
    hold — a record carrying `headChainE1` and `headChainE3`, not
    `headChainE2`. -/
example :
    headChainC1 [headChainE1, headChainE3] true ∧ ¬ headChainC2 [headChainE1, headChainE3] true ∧
      headChainC3 [headChainE1, headChainE3] true := by
  unfold headChainC1 headChainC2 headChainC3 headChainE1 headChainE2 headChainE3; decide

/-- Independence: B's third native claim can fail while the other two
    hold — the same record (i)'s rejection below uses, carrying
    `headChainE1` and `headChainE2`, not `headChainE3`. -/
example :
    headChainC1 [headChainE1, headChainE2] true ∧ headChainC2 [headChainE1, headChainE2] true ∧
      ¬ headChainC3 [headChainE1, headChainE2] true := by
  unfold headChainC1 headChainC2 headChainC3 headChainE1 headChainE2 headChainE3; decide

/-- B's native Core claim: the conjunction of the three. -/
def headChainφ : Claim HeadChainB Bool :=
  Claim.and (Claim.and headChainC1 headChainC2) headChainC3

theorem headChainφ_det : Determined headChainφ :=
  and_determined (and_determined headChainC1_det headChainC2_det) headChainC3_det
theorem headChainφ_mono : Monotone headChainφ :=
  and_monotone (and_monotone headChainC1_mono headChainC2_mono) headChainC3_mono

/-- The explicit paired checker for `headChainφ`'s three conjuncts. -/
def headChainChk (w : Record HeadChainB) (_ : Unit) : Prop :=
  (headChainE1 ∈ w ∧ headChainE2 ∈ w) ∧ headChainE3 ∈ w

theorem headChainφ_hnp :
    ∀ w, determinedProj headChainφ headChainφ_det w ↔ ∃ t, headChainChk w t :=
  fun _ => ⟨fun h => ⟨(), h⟩, fun ⟨_, h⟩ => h⟩

/-- The head's chain, verified at its own last record: `LiftChain.andScheme` at
    `idCommitment` over B's alphabet. -/
noncomputable def headChainScheme :
    Scheme (idCommitment (Entry := HeadChainB))
      (Claim.and (liftedClaim (Context := Bool) (id : Record Bool → HeadChainB) id headChainψ)
        headChainφ) :=
  headChainPrev.andScheme (Context := Bool) id headChainφ_det Unit headChainChk headChainφ_hnp
    (idCommitment (Entry := HeadChainB))

/-- (i), first half: `LiftChain.andScheme_enduringSound` at the concrete instance
    above — the head's example, four results settled in one record and three
    more in the next, verified by the next record's own scheme. -/
theorem headChainScheme_enduringSound : EnduringSound headChainScheme :=
  headChainPrev.andScheme_enduringSound (Context := Bool) id headChainφ_det headChainφ_mono
    Unit headChainChk headChainφ_hnp (idCommitment (Entry := HeadChainB))

/-- (i), at the rejected record: A's lifted claim holds there, carried by
    `headChainE1`, which satisfies all four of A's readings
    (`headChainψ_E1`). -/
example :
    lift (id : Record Bool → HeadChainB) id headChainψ
      ([headChainE1, headChainE2] : Record HeadChainB) :=
  ⟨headChainE1, (by unfold headChainE1 headChainE2; decide), headChainE1, rfl, headChainψ_E1⟩

/-- (i), at the rejected record: B's first native claim holds there. -/
example : headChainC1 ([headChainE1, headChainE2] : Record HeadChainB) true := by
  unfold headChainC1 headChainE1 headChainE2; decide

/-- (i), at the rejected record: B's second native claim holds there. -/
example : headChainC2 ([headChainE1, headChainE2] : Record HeadChainB) true := by
  unfold headChainC2 headChainE1 headChainE2; decide

/-- (i), second half: the scheme's verifier rejects a concrete certificate at a
    concrete commitment where the third of B's three native claims fails —
    A's lifted claim and B's first two native claims all hold at that
    record (the three facts just above), and only `headChainE3` is absent
    from `[headChainE1, headChainE2]`; every A-record-carrying prefix of it
    inherits that absence (`List.mem_append_left`). -/
example : ¬ ∃ c, headChainScheme.V ([headChainE1, headChainE2] : Record HeadChainB) c := by
  intro ⟨c, hacc⟩
  obtain ⟨wB, ⟨⟨_cA, _sp⟩, _w⟩, _vc⟩ := c
  have he3 : headChainE3 ∈ wB := hacc.1.2.2
  have hvc : wB ⊑ ([headChainE1, headChainE2] : Record HeadChainB) := hacc.2
  obtain ⟨u, hu⟩ := hvc
  have hin : headChainE3 ∈ wB ++ u := List.mem_append_left u he3
  rw [← hu] at hin
  exact absurd hin (by decide)

end HeadChain

/-- (j), first half: `no_term_denotes_context_claim` at `Context := Bool` —
    no term of the language denotes the claim `fun _ ξ => ξ = true`
    (`EonEalm.exists_undetermined_claim`'s own witness), at any `Entry`,
    `M`, `Γm`, `V` the language admits. Non-vacuity: `true ≠ false`
    genuinely separates `Bool`, so the hypothesis is satisfiable, and the
    conclusion is the nontrivial "no such `t` exists," not a claim about an
    empty type. -/
example {Entry M V : Type} {Γm : Instance.QueryProof.FoldMonoid M} :
    ¬ ∃ t : @Witness.Grammar.Term Entry Bool M Γm V,
        Witness.Grammar.denote Bool t = fun _ ξ => ξ = true :=
  Witness.Grammar.no_term_denotes_context_claim true false (by decide)

/-- (j), second half: the contrast — a term genuinely IS context-dependent
    at a nonempty record, so (j)'s first half is not "terms ignore context
    altogether" in disguise. `row2_witness_nondegenerate` at `Entry := ℕ`,
    `Context := Bool` already discharges `¬ Determined` from actual fold
    behavior at the one-entry record `[0]` (its own proof, in
    `Witness/Grammar.lean`, exhibits the separating record concretely). -/
example :
    ∃ ξ₁ : Bool,
      ¬ EonEalm.Determined
        (Witness.Grammar.denote Bool
          (Witness.Grammar.Term.worldFixed (Γm := Instance.QueryProof.listMonoid Bool)
            (fun (_ : ℕ) ξ => [ξ]) id 0 1 [ξ₁])) := by
  obtain ⟨ξ₁, _, _, hndet⟩ :=
    Witness.Grammar.row2_witness_nondegenerate (Entry := ℕ) (Context := Bool)
      ⟨true, false, by decide⟩ (0 : ℕ)
  exact ⟨ξ₁, hndet⟩

/-! ### (k) the checked/unchecked certifiability probe: a checked and an
unchecked term whose certifiability genuinely differs -/

/-- Row 1 (checked, `Entry := ℕ`, `Context := Bool`): its denotation's
    determined projection genuinely IS `ComputableMembership` — the proof its
    tag is required to carry. -/
example :
    ∃ hd : Determined (Witness.Grammar.denote Bool
        (Effective.HonestGrammar.row1Term (Entry := ℕ) (Context := Bool) 3 0 2)),
      TrichotomyComp.ComputableMembership (determinedProj _ hd) :=
  (Effective.HonestGrammar.row1CTerm (Entry := ℕ) (Context := Bool) 3 0 2).honest

/-- Row 4 (unchecked, same concrete types): its denotation's determined
    projection genuinely is NOT `ComputableMembership` — the tag is not
    required to prove this (an "unchecked" row carries no certifiability
    obligation, `certSignature .row4 = True`), but the fact holds of this
    particular witness regardless, so the two tags are not trivially
    interchangeable. -/
example :
    ∃ hd : Determined (Witness.Grammar.denote Bool
        (Effective.HonestGrammar.row4Term (Entry := ℕ) (Context := Bool))),
      ¬ TrichotomyComp.ComputableMembership (determinedProj _ hd) :=
  Effective.HonestGrammar.row4_not_certifiable

/-- Row 1 over the positional grammar (same concrete types): the flat
    witness read through `ofFlat` still carries its computable-membership
    proof, so the positional `CTerm`'s obligation is inhabited. -/
example :
    ∃ hd : Determined (Witness.PositionalGrammar.denote Bool
        (Effective.PositionalHonest.row1CTerm (Entry := ℕ) (Context := Bool) 3 0 2).term),
      TrichotomyComp.ComputableMembership (determinedProj _ hd) :=
  (Effective.PositionalHonest.row1CTerm (Entry := ℕ) (Context := Bool) 3 0 2).honest

/-! ### (l) the computable-∧ closure probe: two computably certifiable claims
whose conjunction is not trivially true -/

open Witness.Composition in
/-- Two concrete Row-1 claims (`Entry := ℕ`, membership of `3` and of `5`)
    close under `∧` at the computable stratum. -/
example :
    ∃ hand : Determined (Claim.and (TrichotomyComp.inclusionClaim (Entry := ℕ) Bool 3)
        (TrichotomyComp.inclusionClaim (Entry := ℕ) Bool 5)),
      TrichotomyComp.ComputableMembership (determinedProj _ hand) ∧
        Monotone (Claim.and (TrichotomyComp.inclusionClaim (Entry := ℕ) Bool 3)
          (TrichotomyComp.inclusionClaim (Entry := ℕ) Bool 5)) :=
  Effective.Composition.and_closed_row1_comp
    (TrichotomyComp.inclusionClaim_determined Bool 3)
    (TrichotomyComp.inclusionClaim_determined Bool 5)
    (TrichotomyComp.inclusionClaim_computableMembership Bool 3)
    (TrichotomyComp.inclusionClaim_computableMembership Bool 5)
    (TrichotomyComp.inclusionClaim_monotone Bool 3)
    (TrichotomyComp.inclusionClaim_monotone Bool 5)

open Witness.Composition in
/-- The conjunction is refuted by the empty record — not the trivially-true
    claim `and_closed_row1_comp`'s conclusion could otherwise be mistaken
    for. -/
example :
    ¬ Claim.and (TrichotomyComp.inclusionClaim (Entry := ℕ) Bool 3)
        (TrichotomyComp.inclusionClaim (Entry := ℕ) Bool 5) ([] : Record ℕ) true := by
  rintro ⟨h3, _⟩
  simp [TrichotomyComp.inclusionClaim] at h3

open Witness.Composition in
/-- ...and satisfied by a record carrying both entries — genuinely
    non-trivial in both directions. -/
example :
    Claim.and (TrichotomyComp.inclusionClaim (Entry := ℕ) Bool 3)
      (TrichotomyComp.inclusionClaim (Entry := ℕ) Bool 5) ([3, 5] : Record ℕ) true := by
  constructor <;> simp [TrichotomyComp.inclusionClaim]

/-! ### (m) the off-image counterexample at the paper's instantiation -/

/-- `positionalWindowScheme_not_imageSound` at `binaryCover` with
    `P := Aligned` — the prefix scheme's own decomposition and completeness
    predicate — over the flat list monoid at `Entry := Bool`, with
    `someCommitment`'s `none` as the digest no record produces. -/
example :=
  Instance.OffImage.positionalWindowScheme_not_imageSound
    (Witness.Positional.flat (Instance.QueryProof.listMonoid Bool))
    Instance.OffImage.someCommitment Instance.Window.binaryCover Bool
    (fun _ e => [e]) (fun x => x) (Nat.zero_le 4)
    Instance.Window.Aligned Instance.Window.binaryCover_aligned
    none Instance.OffImage.someCommitment_none_off_image

/-! ### (n) a compound tag: two honest atoms under the connective rule -/

/-- At `Entry := ℕ`, `Context := Bool`: Row 1's window membership conjoined
    with the negation of Row 3's absence claim, tagged by the rule (the meet
    of Row 1 and `Cell.neg` of Row 3, which is Row 6), meets its tag. -/
example :=
  Effective.Connectives.Tagged.no_overclaim
    (Effective.Connectives.Tagged.and
      (.flat (Effective.HonestGrammar.row1CTerm (Entry := ℕ) (Context := Bool) 3 0 2))
      (.not (.flat (Effective.HonestGrammar.row3CTerm (Entry := ℕ) (Context := Bool) 3))))

/-! ### (o) the canonical factoring and the eight cells, at `Entry := ℕ` -/

/-- The canonical factoring's existence half at the computable identity
    commitment: each of the four verification questions is its factors. -/
example := (TrichotomyComp.factoring_canonical (Context := Bool)
  (TrichotomyComp.idCommitmentPC (Entry := ℕ)) TrichotomyComp.idCommitmentPC_C_computable
  TrichotomyComp.idCommitmentPC_VC_computablePred).1

/-- An empty cell: no claim over `ℕ` is certifiable, monotone and undetermined. -/
example : ¬ ∃ φ : Claim ℕ Bool, (Determined φ ↔ false = true) ∧
    (Factoring.Certifiable TrichotomyComp.computable
      (inferInstance : Primcodable (Record ℕ)) φ ↔ true = true) ∧
    (Monotone φ ↔ true = true) :=
  fun h => absurd ((Effective.Cells.cells_realized false true true).mp h rfl) (by decide)

/-- An inhabited cell: some claim over `ℕ` is determined, monotone, and not
    computably certifiable (row 4). -/
example : ∃ φ : Claim ℕ Bool, (Determined φ ↔ true = true) ∧
    (Factoring.Certifiable TrichotomyComp.computable
      (inferInstance : Primcodable (Record ℕ)) φ ↔ false = true) ∧
    (Monotone φ ↔ true = true) :=
  (Effective.Cells.cells_realized true false true).mpr fun _ => rfl

/-! ### (p) the self-instance's cited branch, which the paper does not yet use -/

/-- A cited claim is vouched and not closed under either policy: its source's
    vouch establishes it, and nothing corroborates it. -/
example : Instance.Grades.verdicts Instance.Grades.machineOnly [("c", .cited)] = [.attestGap] ∧
    Instance.Grades.verdicts Instance.Grades.readerAdmitting [("c", .cited)] = [.attestGap] := by
  decide +kernel

/-! ### (q) the erasure lemma, both ways -/

/-- A log erases nothing: over the identity commitment to records growing by
    prefix, every presence claim endures. -/
example : ∀ e : ℕ, Factoring.Verifiable oracle () (idCommitment (Entry := ℕ)).extension.C
    (prefixGrowth ℕ).grow (present Bool e) :=
  (presence_endures_iff_erases_nothing (prefixGrowth ℕ) idCommitment.extension).mp
    fun _ _ ⟨u, hu⟩ _ he => hu ▸ List.mem_append_left u he

/-- Growth that may overwrite the record: any record may follow any other. -/
def overwriteGrowth : Factoring.Growth (Record ℕ) := ⟨fun _ _ => True, fun _ => trivial⟩

/-- The identity commitment to records that may be overwritten. -/
def overwriteCommitment : Factoring.Commitment overwriteGrowth (Record ℕ) :=
  ⟨id, Unit, fun _ _ _ => True, fun _ _ _ _ => trivial, fun _ _ _ => ⟨(), trivial⟩⟩

/-- A record that may be overwritten erases: some presence claim does not
    endure, since `[0]` may be followed by `[]`. -/
example : ¬ ∀ e : ℕ, Factoring.Verifiable oracle () overwriteCommitment.C
    overwriteGrowth.grow (present Bool e) := fun h =>
  absurd ((presence_endures_iff_erases_nothing overwriteGrowth overwriteCommitment).mpr h
    [0] [] trivial 0 (List.mem_singleton_self 0)) (by simp)

/-! ### (r) positional context-blindness at `Context := Bool` -/

/-- No positional term denotes "the context is `true`", at any carrier. -/
example {Entry V : Type} {M : Nat → Nat → Type} {Γm : Witness.Positional.PositionalMonoid M} :
    ¬ ∃ t : @Witness.PositionalGrammar.PositionalTerm Entry Bool M Γm V,
        Witness.PositionalGrammar.denote Bool t = fun _ ξ => ξ = true :=
  Witness.PositionalGrammar.no_term_denotes_context_claim true false (by decide)

/-! ### (s) the count row at a concrete opener -/

/-- The count row's hypotheses are met by the honest opener over the identity
    commitment and the binary cover: an accepted count certificate costs at most
    the cover's openings times `log₂ (b − a) + 1` bits. -/
example (p : ℕ → Bool) (a b : Nat) (w : Record ℕ)
    (c : List (Σ _ : Instance.Window.Block, Nat))
    (hacc : (Instance.PositionalWindow.positionalWindowScheme
      (Witness.Positional.flat Instance.PositionalWindow.countMonoid) idCommitment
      (Instance.Consistency.honestOpener _ idCommitment (Instance.PositionalWindow.countMeasure p))
      Instance.Window.binaryCover Bool (Instance.PositionalWindow.countMeasure p) (fun n => n)
      a b 3 (fun _ => True) (fun _ _ _ hp => ⟨_, hp, rfl, rfl⟩) (fun _ _ _ _ => trivial)).V
      (idCommitment.C w) c) :
    Instance.PositionalWindow.certCost (fun _ _ n => Nat.log2 n + 1) c ≤
      Instance.Window.binaryCover.bound a b * (Nat.log2 (b - a) + 1) :=
  Instance.PositionalWindow.count_certCost idCommitment _ p _ Bool (fun n => n) a b 3 _ _
    (fun _ _ _ _ => trivial) (Instance.Consistency.honestOpener_sound _ _ _) w c hacc

/-! ### (t) the least design, at the computable stratum

A counter record growing by `≤`, and a context of a number the domain can record
and a bit it cannot. -/

/-- Growth by `≤` on a counter. -/
def counterGrowth : Factoring.Growth ℕ := ⟨(· ≤ ·), Nat.le_refl⟩

/-- The domain can record the number, and not the bit. -/
def recNumber : ℕ → ℕ × Bool → ℕ := fun _ ξ => ξ.1

/-- Recording the number gains a claim that recording nothing does not
    determine. -/
example : ∃ φ : ℕ → ℕ × Bool → Prop,
    Factoring.DeterminedUnder recNumber φ ∧ ¬ Factoring.Determined φ :=
  let ⟨φ, h, hn⟩ := Factoring.record_more_gains (o := fun _ _ => ()) (w := 0)
    (ξ := (0, true)) (ξ' := (1, true)) rfl (by decide)
  ⟨φ, h, fun hd => hn (Factoring.determinedUnder_const_iff.mpr hd)⟩

/-- Under the design that records the number, the claim that it is `0` owes
    nothing. -/
example : ∀ k, ¬ Factoring.Owes TrichotomyComp.computable (inferInstance : Primcodable ℕ)
    (inferInstance : Primcodable (ℕ × Bool)) counterGrowth recNumber (fun _ ξ => ξ.1 = 0) k
  | .witness => fun h => h fun _ _ _ ho => by simp only [recNumber] at ho; simp only [ho]
  | .voucher => fun h => h ⟨Unit, inferInstance, fun p _ => p.2.1 = 0,
      PrimrecPred.computablePred (Primrec.eq.comp
        (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) (Primrec.const 0)),
      fun _ _ => ⟨fun h => ⟨(), h⟩, fun ⟨_, h⟩ => h⟩⟩
  | .watcher => fun h => h fun _ _ _ h _ => h

/-- Under the design that records nothing, the same claim owes a witness. -/
example : Factoring.Owes TrichotomyComp.computable (inferInstance : Primcodable ℕ)
    (inferInstance : Primcodable (ℕ × Bool)) counterGrowth
    (fun w ξ => (fun _ => ()) (w, recNumber w ξ)) (fun _ ξ => ξ.1 = 0) .witness :=
  fun h => absurd ((h 0 (0, true) (1, true) rfl).mp rfl) (by decide)

/-- The claim that the bit is set owes a witness under every design that
    records a function of the record and the number: the witness for what the
    domain cannot record is irreducible. -/
example (D : Type) (d : ℕ × ℕ → D) :
    Factoring.Owes TrichotomyComp.computable (inferInstance : Primcodable ℕ)
      (inferInstance : Primcodable (ℕ × Bool)) counterGrowth (fun w ξ => d (w, recNumber w ξ))
      (fun _ ξ => ξ.2 = true) .witness :=
  Factoring.record_all_least_owed counterGrowth recNumber d _ .witness
    fun h => absurd ((h 0 (0, true) (0, false) rfl).mp rfl) (by decide)

/-- A claim about a fact the domain cannot record, such as who holds a key,
    here that the bit is set: under the design that records nothing it owes a
    witness and nothing else, since a checker given the context decides it and
    growth cannot revoke it. Certifiability under the design fails for it, and
    still no voucher is owed. -/
example : Factoring.Owes TrichotomyComp.computable (inferInstance : Primcodable ℕ)
      (inferInstance : Primcodable (ℕ × Bool)) counterGrowth
      (fun w ξ => (fun _ => ()) (w, recNumber w ξ)) (fun _ ξ => ξ.2 = true) .witness ∧
    ¬ Factoring.Owes TrichotomyComp.computable (inferInstance : Primcodable ℕ)
      (inferInstance : Primcodable (ℕ × Bool)) counterGrowth
      (fun w ξ => (fun _ => ()) (w, recNumber w ξ)) (fun _ ξ => ξ.2 = true) .voucher ∧
    ¬ Factoring.Owes TrichotomyComp.computable (inferInstance : Primcodable ℕ)
      (inferInstance : Primcodable (ℕ × Bool)) counterGrowth
      (fun w ξ => (fun _ => ()) (w, recNumber w ξ)) (fun _ ξ => ξ.2 = true) .watcher ∧
    ¬ Factoring.CertifiableUnder TrichotomyComp.computable (inferInstance : Primcodable ℕ)
      (inferInstance : Primcodable Unit)
      (fun w ξ => (fun _ => ()) (w, recNumber w ξ)) (fun _ ξ => ξ.2 = true) :=
  have hw : ¬ Factoring.DeterminedUnder (fun w ξ => (fun _ => ()) (w, recNumber w ξ))
      (fun (_ : ℕ) (ξ : ℕ × Bool) => ξ.2 = true) :=
    fun h => absurd ((h 0 (0, true) (0, false) rfl).mp rfl) (by decide)
  ⟨hw,
    fun h => h ⟨Unit, inferInstance, fun p _ => p.2.2 = true,
      PrimrecPred.computablePred (Primrec.eq.comp
        (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) (Primrec.const true)),
      fun _ _ => ⟨fun h => ⟨(), h⟩, fun ⟨_, h⟩ => h⟩⟩,
    fun h => h fun _ _ _ h _ => h,
    fun h => hw h.determinedUnder⟩

/-- A claim no checker decides even given its context owes a voucher under
    every design: that some entry of the record diverges, with a bit the
    domain can record as context. -/
example (D : Type) (d : Record ℕ × Bool → D) :
    Factoring.Owes TrichotomyComp.computable (inferInstance : Primcodable (Record ℕ))
      (inferInstance : Primcodable Bool) (prefixGrowth ℕ)
      (fun w ξ => d (w, (fun (_ : Record ℕ) (ξ : Bool) => ξ) w ξ))
      (fun w _ => ∃ e ∈ w, Effective.NonCertifiable.Diverges e) .voucher := by
  refine Factoring.record_all_least_owed (prefixGrowth ℕ) (fun _ ξ => ξ) d _ .voucher ?_
  rintro ⟨W, eW, Chk, hChk, hφ⟩
  letI := eW
  exact Effective.NonCertifiable.stuckClaim_not_computableMembership Bool
    ⟨W, eW, fun w t => Chk (w, true) t,
      TrichotomyComp.ComputablePred.comp hChk
        ((Computable.fst.pair (Computable.const true)).pair Computable.snd),
      fun w => hφ (w, true) ()⟩

/-- Over the computable design that records the number, the claim that it is
    `0` is determined, so a checker given the context yields one reading the
    designed record alone: `Owes` charges no voucher, and none is owed. -/
example : Factoring.CertifiableUnder TrichotomyComp.computable (inferInstance : Primcodable ℕ)
    (inferInstance : Primcodable ℕ) recNumber (fun _ ξ => ξ.1 = 0) :=
  (TrichotomyComp.certifiableUnder_iff_given (o := recNumber)
      (Computable.fst.comp Computable.snd)
      fun _ _ _ ho => by simp only [recNumber] at ho; simp only [ho]).mpr
    ⟨Unit, inferInstance, fun p _ => p.2.1 = 0,
      PrimrecPred.computablePred (Primrec.eq.comp
        (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) (Primrec.const 0)),
      fun _ _ => ⟨fun h => ⟨(), h⟩, fun ⟨_, h⟩ => h⟩⟩

/-! ### (u) Admission (A2) non-vacuity, at the oracle stratum over `ℕ`
growing by `≤`, exercised THROUGH `writeOnce_iff` rather than its
`Certifiable`/`Monotone` hypotheses alone: the always-true claim's
write-once check exists (certifiable and monotone), and "is `0`"'s does
not (certifiable, but not monotone — a genuine restriction on both sides
of the conjunction `writeOnce_iff` rearranges). -/

open Factoring in
example :
    Verifiable oracle () id (⟨(· ≤ ·), Nat.le_refl⟩ : Growth ℕ).grow
      (fun (_ : ℕ) (_ : Unit) => True) ∧
    ¬ Verifiable oracle () id (⟨(· ≤ ·), Nat.le_refl⟩ : Growth ℕ).grow
      (fun (n : ℕ) (_ : Unit) => n = 0) := by
  have hcertTrue : Certifiable oracle () (fun (_ : ℕ) (_ : Unit) => True) :=
    ⟨Unit, (), fun _ _ => True, trivial, fun _ _ => ⟨fun _ => ⟨(), trivial⟩, fun _ => trivial⟩⟩
  have hmonoTrue : Monotone (⟨(· ≤ ·), Nat.le_refl⟩ : Growth ℕ) (fun (_ : ℕ) (_ : Unit) => True) :=
    fun _ _ _ _ _ => trivial
  have hcertZero : Certifiable oracle () (fun (n : ℕ) (_ : Unit) => n = 0) :=
    ⟨Unit, (), fun n _ => n = 0, trivial, fun n _ => ⟨fun h => ⟨(), h⟩, fun ⟨_, h⟩ => h⟩⟩
  have hnmonoZero : ¬ Monotone (⟨(· ≤ ·), Nat.le_refl⟩ : Growth ℕ) (fun (n : ℕ) (_ : Unit) => n = 0) :=
    fun h => absurd (h 0 1 () rfl (Nat.zero_le 1)) (by decide)
  exact ⟨(writeOnce_iff _ () _).mpr ⟨hcertTrue, hmonoTrue⟩,
    fun h => hnmonoZero ((writeOnce_iff _ () _).mp h).2⟩

/-! ### (v) Equivocation (Q1–Q3) non-vacuity, at `Entry := Bool`,
`Context := Unit`: the lone view is undetermined; disagreement under the
identity tag is determined and monotone, and it has an enduring scheme at
the oracle stratum over the identity commitment. -/

open Instance.Identity in
example :
    ¬ Determined (Entry := Bool) (Context := Record Bool)
        (fun w ξ => viewsConsistent w ξ) ∧
    Determined (splitDiverge (Entry := Bool) (Context := Unit) id) ∧
    Monotone (splitDiverge (Entry := Bool) (Context := Unit) id) ∧
    ∃ S : Scheme (idCommitment (Entry := Bool)) (splitDiverge (Context := Unit) id),
      EnduringSound S :=
  ⟨oneView_agreement_undetermined (by decide : (true : Bool) ≠ false),
    splitDiverge_determined id, divergence_monotone id,
    divergence_enduring (idCommitment (Entry := Bool)) id⟩

end Checks

/-! ## The directive, closed independent of the flagships

The footprint scan above only sees axioms reachable from the
named flagships; a foreign `axiom` sitting in a module nothing here calls
would pass it untouched. `#print axioms` cannot answer "does an axiom exist
anywhere in this project," only "does this one declaration depend on one."
The command below closes that directive directly: it walks every constant
in the current environment whose *module* falls under this project's own
prefixes (`Core`, `Witness`, `Ceiling`, `Instance`, `Effective`, `Transport`,
`Checks`) — independent of whether any flagship reaches it — and fails
elaboration, hence `lake build`, the moment one of them is an `axiom`. -/

open Lean Elab Meta in
run_cmd do
  let env ← getEnv
  let prefixes : List String :=
    ["Core", "Witness", "Ceiling", "Instance", "Effective", "Transport", "Checks"]
  let ownModule (n : Name) : Bool :=
    match env.getModuleIdxFor? n with
    | some idx => prefixes.any (fun p => (toString env.header.moduleNames[idx]!).startsWith p)
    | none => true -- declared directly in this file
  let axioms := env.constants.toList.filterMap fun (n, ci) =>
    if ci.isAxiom && ownModule n then some n else none
  if axioms.isEmpty then
    logInfo "no axiom declarations anywhere in this project"
  else
    throwError "axiom declarations remain in project modules: {axioms}"

/-! ## The full axiom footprint, independent of any flagship

The `run_cmd` above only catches a project module that itself *declares* an
`axiom`; a `sorry` anywhere leaves no such declaration; it is `sorryAx`,
reached only by *tracing* what a proof depends on. `#axiom_scan`
(`Checks.AxiomScan`) runs that trace over every `def`, `theorem` and
`opaque` this project declares, not only the flagships pinned above, so a
stray axiom fails the build whether or not any flagship's proof happens to
reach it. -/

/--
info: all 3026 project declarations use at most propext, Classical.choice, Quot.sound
-/
#guard_msgs in
#axiom_scan
