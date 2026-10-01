import Core
import Log
import Effective
import Evidence
import Checks.Roots
import Checks.Laws
import Checks.AxiomScan
import Checks.ListsOnly
import Checks.Directions
import Checks.Strength
import Lean.Elab.Command

/-!
# Checks — the axiom footprint evaluator and non-vacuity instances

The development adds no axiom to Lean's own three (`propext`,
`Classical.choice`, `Quot.sound`), and this file fails the build otherwise:
it pins its flagship theorems' `#print axioms` footprints within
those three and rejects any axiom declared in a project module. `Entry` and
`Context` are parameters (`Core.lean`'s module doc), and the kernel-checked
instances here show the parameters' hypotheses are jointly satisfiable.

## Why this library, and not one of the four

The flagships checked below span all four of the project's libraries
(`Core`, `Log`, `Evidence`, `Effective`), and each of the four is layered so
that none imports all the others — `Core` in particular stays import-free of
everything downstream, by design (`Core.lean`'s own TCB note). A file living
inside any one of them could not import the rest without breaking that
layering. `Checks` sits above all four instead, and imports every one of
them, for the flagship footprints above and so that the wider axiom scan
below sees every declaration. It is its own default-built `lean_lib` target
(`lakefile.toml`) so `lake build` always re-runs it.

## Reading the six sections

`#guard_msgs in #print axioms <name>` below is red/green: it fails the
build the moment `<name>`'s printed axiom list stops matching the exact
text recorded above it, so a foreign axiom entering any of these
flagships' proof terms is a build failure, not a silent
regression. The `#rests_on` block after them pins which laws each law's
proof is built from (`Checks.Laws`), in the same red/green way. The
instances that show the parameters' hypotheses jointly satisfiable sit
beside the theorems they exercise, in each part's modules. The `run_cmd` near the end checks the wider
requirement directly, independent of the flagships: no `axiom` declaration
anywhere in this project's own modules, reachable or not. The final section,
`#axiom_scan` (`Checks.AxiomScan`), closes the same directive from the other
side: not "no declared axiom", but "no declaration — flagship or not,
reachable from one or not — depends on an axiom outside the three", which is
what actually catches a stray `sorry`. The last section runs the structural
gates: `#roots_guard` (`Checks.Roots`), which keeps every scan's notion of
"this project" equal to the libraries the build has, `#lists_only`
(`Checks.ListsOnly`), which keeps the list model out of `Core`'s general
modules, and `#directions` (`Checks.Directions`), which keeps two results
stated without the stratum's closure and Admission underived from the
characterization. `Checks.Strength`, imported above, holds the old
statements re-derived from their generalizations.
-/

/-! ## The axiom footprint, flagship by flagship -/

/--
info: 'Factoring.characterization' does not depend on any axioms
-/
#guard_msgs in
#print axioms Factoring.characterization

/--
info: 'Factoring.Verifiable.collapse' does not depend on any axioms
-/
#guard_msgs in
#print axioms Factoring.Verifiable.collapse

/--
info: 'Factoring.characterization_of_writeOnce' does not depend on any axioms
-/
#guard_msgs in
#print axioms Factoring.characterization_of_writeOnce

/--
info: 'Factoring.binding_iff_antisymm' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Factoring.binding_iff_antisymm

/--
info: 'Factoring.prefix_commitment_binds' does not depend on any axioms
-/
#guard_msgs in
#print axioms Factoring.prefix_commitment_binds

/--
info: 'Factoring.Certifiable.determined' does not depend on any axioms
-/
#guard_msgs in
#print axioms Factoring.Certifiable.determined

/--
info: 'Effective.characterization' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Effective.characterization

/--
info: 'Factoring.unique_fibred' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Factoring.unique_fibred

/--
info: 'Effective.Profiles.cube_realized' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Effective.Profiles.cube_realized

/--
info: 'Effective.Profiles.cells_of_cube' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Effective.Profiles.cells_of_cube

/--
info: 'Effective.Profiles.profile_minimal_sufficient' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Effective.Profiles.profile_minimal_sufficient

/--
info: 'Evidence.SelfInstance.grades_machineOnly' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Evidence.SelfInstance.grades_machineOnly

/--
info: 'Evidence.SelfInstance.grades_readerAdmitting' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Evidence.SelfInstance.grades_readerAdmitting

/--
info: 'Factoring.presence_endures_iff_erases_nothing' depends on axioms: [Classical.choice]
-/
#guard_msgs in
#print axioms Factoring.presence_endures_iff_erases_nothing

/--
info: 'Log.PositionalGrammar.denote_context_blind_empty' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Log.PositionalGrammar.denote_context_blind_empty

/--
info: 'Log.PositionalGrammar.no_term_denotes_context_claim' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Log.PositionalGrammar.no_term_denotes_context_claim

/--
info: 'Log.PositionalWindow.count_certCost' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Log.PositionalWindow.count_certCost

/--
info: 'Effective.NonCertifiable.stuckClaim_not_certifiable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Effective.NonCertifiable.stuckClaim_not_certifiable

/--
info: 'Evidence.total_subset_provenance_threshold' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Evidence.total_subset_provenance_threshold

/--
info: 'Evidence.openSurface_partition' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Evidence.openSurface_partition


/--
info: 'Evidence.distance_anti_evidence_of_provenance_threshold' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Evidence.distance_anti_evidence_of_provenance_threshold

/--
info: 'Evidence.total_necessary' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Evidence.total_necessary

/--
info: 'Evidence.distance_diamond_shared' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Evidence.distance_diamond_shared

/--
info: 'Factoring.forced_of_readsLift' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Factoring.forced_of_readsLift

/--
info: 'Factoring.conservation_determined_iff' depends on axioms: [Quot.sound]
-/
#guard_msgs in
#print axioms Factoring.conservation_determined_iff

/--
info: 'Factoring.conservation_monotone_iff' depends on axioms: [Quot.sound]
-/
#guard_msgs in
#print axioms Factoring.conservation_monotone_iff

/--
info: 'Factoring.conservation_certifiable_iff' depends on axioms: [Quot.sound]
-/
#guard_msgs in
#print axioms Factoring.conservation_certifiable_iff

/--
info: 'Factoring.divergence_monotone' does not depend on any axioms
-/
#guard_msgs in
#print axioms Factoring.divergence_monotone

/--
info: 'Effective.Lifting.lift_snapshot_scheme_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Effective.Lifting.lift_snapshot_scheme_iff

/--
info: 'Effective.NormalForm.log_normal_form' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Effective.NormalForm.log_normal_form

/--
info: 'Effective.NormalForm.incl_normal_form' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Effective.NormalForm.incl_normal_form

/--
info: 'Effective.Pins.stuck_pinned' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Effective.Pins.stuck_pinned

/--
info: 'Effective.Pins.joint_not_certifiable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Effective.Pins.joint_not_certifiable

/--
info: 'Effective.NoBestRepair.no_least_above' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Effective.NoBestRepair.no_least_above

/--
info: 'Effective.NoBestRepair.no_greatest_below' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Effective.NoBestRepair.no_greatest_below

/--
info: 'Effective.Clocks.iInter_member_not_certifiable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Effective.Clocks.iInter_member_not_certifiable

/--
info: 'Factoring.enduringScheme_imageSound_iff' depends on axioms: [Classical.choice]
-/
#guard_msgs in
#print axioms Factoring.enduringScheme_imageSound_iff

/--
info: 'Factoring.LiftChain.verifierOf_spec' does not depend on any axioms
-/
#guard_msgs in
#print axioms Factoring.LiftChain.verifierOf_spec

/--
info: 'Factoring.LiftChain.andScheme_enduringSound' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Factoring.LiftChain.andScheme_enduringSound

/--
info: 'Effective.PositionalHonest.term_positive_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Effective.PositionalHonest.term_positive_sound

/--
info: 'Effective.PositionalHonest.HonestPositionalTerm.no_overclaim' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Effective.PositionalHonest.HonestPositionalTerm.no_overclaim

/--
info: 'Effective.PositionalHonest.checkedFixed_cannot_overclaim' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Effective.PositionalHonest.checkedFixed_cannot_overclaim

/--
info: 'Effective.PositionalHonest.checkedMoving_cannot_overclaim' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Effective.PositionalHonest.checkedMoving_cannot_overclaim

/--
info: 'Factoring.holdsG_and' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Factoring.holdsG_and

/--
info: 'Factoring.holdsG_or' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Factoring.holdsG_or

/--
info: 'Factoring.holdsG_not' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Factoring.holdsG_not

/--
info: 'Factoring.no_exact_rule' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Factoring.no_exact_rule

/--
info: 'Effective.Profiles.no_exact_ruleG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Effective.Profiles.no_exact_ruleG

/--
info: 'Factoring.and_det_summary_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Factoring.and_det_summary_injective

/--
info: 'Factoring.and_mono_summary_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Factoring.and_mono_summary_injective

/--
info: 'Factoring.or_det_summary_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Factoring.or_det_summary_injective

/--
info: 'Factoring.exact_not_rule' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Factoring.exact_not_rule

/--
info: 'Effective.PositionalHonest.TaggedG.no_overclaim' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Effective.PositionalHonest.TaggedG.no_overclaim

/--
info: 'Effective.PositionalHonest.terms_realize_profiles' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Effective.PositionalHonest.terms_realize_profiles

/--
info: 'Effective.Profiles.and_optimalG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Effective.Profiles.and_optimalG

/--
info: 'Effective.Profiles.or_optimalG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Effective.Profiles.or_optimalG

/--
info: 'Effective.Profiles.not_optimalG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Effective.Profiles.not_optimalG

/--
info: 'Effective.Profiles.sound_rules_belowG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Effective.Profiles.sound_rules_belowG

/--
info: 'Log.Positional.isLocalHom_iff_fold' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Log.Positional.isLocalHom_iff_fold

/--
info: 'Log.PositionalBoundary.representation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Log.PositionalBoundary.representation

/--
info: 'Log.PositionalBoundary.representation_flat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Log.PositionalBoundary.representation_flat

/--
info: 'Log.Width.width_iff' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Log.Width.width_iff

/--
info: 'Log.Width.pointScheme_enduringSound' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Log.Width.pointScheme_enduringSound

/--
info: 'Log.Width.pointScheme_cost' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Log.Width.pointScheme_cost

/--
info: 'Log.Width.twoPointEq_width' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Log.Width.twoPointEq_width


/--
info: 'Log.PositionalBoundary.compactMonoid' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Log.PositionalBoundary.compactMonoid

/--
info: 'Log.PositionalBoundary.compactRange_prefix_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Log.PositionalBoundary.compactRange_prefix_le

/--
info: 'Log.PositionalBoundary.peak_count_not_flat' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Log.PositionalBoundary.peak_count_not_flat

/--
info: 'Log.Consistency.compactPrefixClaim' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Log.Consistency.compactPrefixClaim

/--
info: 'Log.Consistency.compactPrefixScheme_certLen' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Log.Consistency.compactPrefixScheme_certLen

/--
info: 'Log.Consistency.compactRoot' does not depend on any axioms
-/
#guard_msgs in
#print axioms Log.Consistency.compactRoot

/--
info: 'Log.Consistency.extends_of_accepted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Log.Consistency.extends_of_accepted

/--
info: 'Log.Consistency.entriesComb_rootBinding' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Log.Consistency.entriesComb_rootBinding


/--
info: 'Log.PositionalWindow.compactWindow_representation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Log.PositionalWindow.compactWindow_representation

/--
info: 'Log.PositionalWindow.accepted_verifies' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Log.PositionalWindow.accepted_verifies

/--
info: 'Log.PositionalWindow.compact_nonOverRevealing' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Log.PositionalWindow.compact_nonOverRevealing

/--
info: 'Log.PositionalGrammar.coverage' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Log.PositionalGrammar.coverage

/--
info: 'Log.PositionalGrammar.coverage_moving' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Log.PositionalGrammar.coverage_moving

/--
info: 'Log.PositionalGrammar.adequacy_nominative' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Log.PositionalGrammar.adequacy_nominative


/--
info: 'Log.PositionalWindow.positionalWindowScheme_certCost' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Log.PositionalWindow.positionalWindowScheme_certCost

/--
info: 'Log.PositionalWindow.list_not_foldBounded' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Log.PositionalWindow.list_not_foldBounded

/--
info: 'Log.OffImage.positionalWindowScheme_not_imageSound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Log.OffImage.positionalWindowScheme_not_imageSound

/--
info: 'Log.Consistency.compact_foldBounded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Log.Consistency.compact_foldBounded

/--
info: 'Log.Consistency.compactPrefixScheme_certCost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Log.Consistency.compactPrefixScheme_certCost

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
info: 'Factoring.non_crossing' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Factoring.non_crossing

/--
info: 'Factoring.owes_iff_setting' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Factoring.owes_iff_setting

/--
info: 'Factoring.verdicts_iff_profile' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Factoring.verdicts_iff_profile

/--
info: 'Factoring.determination_face' does not depend on any axioms
-/
#guard_msgs in
#print axioms Factoring.determination_face

/--
info: 'Factoring.stratum_face' does not depend on any axioms
-/
#guard_msgs in
#print axioms Factoring.stratum_face

/--
info: 'Factoring.growth_face' does not depend on any axioms
-/
#guard_msgs in
#print axioms Factoring.growth_face

/--
info: 'Factoring.repair_determination' does not depend on any axioms
-/
#guard_msgs in
#print axioms Factoring.repair_determination

/--
info: 'Factoring.repair_monotone' does not depend on any axioms
-/
#guard_msgs in
#print axioms Factoring.repair_monotone

/--
info: 'Factoring.repair_certifiable' does not depend on any axioms
-/
#guard_msgs in
#print axioms Factoring.repair_certifiable

/--
info: 'Factoring.design_S_G' does not depend on any axioms
-/
#guard_msgs in
#print axioms Factoring.design_S_G

/--
info: 'Factoring.design_S_Eq' does not depend on any axioms
-/
#guard_msgs in
#print axioms Factoring.design_S_Eq

/--
info: 'Factoring.design_oracle_G' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Factoring.design_oracle_G

/--
info: 'Factoring.design_oracle_Eq' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Factoring.design_oracle_Eq

/--
info: 'Factoring.owes_witness_iff' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Factoring.owes_witness_iff

/--
info: 'Factoring.asOf_joint_monotone' does not depend on any axioms
-/
#guard_msgs in
#print axioms Factoring.asOf_joint_monotone

/--
info: 'Factoring.asOfStar_verifiable' does not depend on any axioms
-/
#guard_msgs in
#print axioms Factoring.asOfStar_verifiable

/--
info: 'Factoring.normal_form' does not depend on any axioms
-/
#guard_msgs in
#print axioms Factoring.normal_form

/--
info: 'Factoring.certifiableUnder_iff_given' does not depend on any axioms
-/
#guard_msgs in
#print axioms Factoring.certifiableUnder_iff_given

/--
info: 'Factoring.certifiable_iff_det_given_at' does not depend on any axioms
-/
#guard_msgs in
#print axioms Factoring.certifiable_iff_det_given_at

/--
info: 'Factoring.verifiable_positive_closure' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Factoring.verifiable_positive_closure

/--
info: 'Factoring.writeOnce_iff' does not depend on any axioms
-/
#guard_msgs in
#print axioms Factoring.writeOnce_iff

/--
info: 'Factoring.oneView_agreement_undetermined' does not depend on any axioms
-/
#guard_msgs in
#print axioms Factoring.oneView_agreement_undetermined

/--
info: 'Effective.Conservation.erasurePullback_certifiable_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Effective.Conservation.erasurePullback_certifiable_iff

/--
info: 'Evidence.Endures.closed_endures' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Evidence.Endures.closed_endures

/--
info: 'Evidence.Endures.endures_not_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Evidence.Endures.endures_not_closed

/--
info: 'Factoring.refuted_verifiable' does not depend on any axioms
-/
#guard_msgs in
#print axioms Factoring.refuted_verifiable

/--
info: 'Evidence.closedClaim_monotone' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Evidence.closedClaim_monotone




/--
info: 'Evidence.linRealization' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Evidence.linRealization

/--
info: 'Evidence.openSurface_of_linRecord' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Evidence.openSurface_of_linRecord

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
Composition: Determination
Boundary: —
-/
#guard_msgs in
#rests_on

/-! ## The paper's own grades, identified

The paper graded by its own grades (`Evidence.SelfInstance`, generated from
its claim markers) numbers its parts positionally, so its closure is
identified: no two members share an id. -/

example : Evidence.Identified (Evidence.Grades.paper Evidence.SelfInstance.claims) := by
  decide +kernel

/-! ## The directive, closed independent of the flagships

The footprint scan above only sees axioms reachable from the
named flagships; a foreign `axiom` sitting in a module nothing here calls
would pass it untouched. `#print axioms` cannot answer "does an axiom exist
anywhere in this project," only "does this one declaration depend on one."
The command below closes that directive directly: it walks every constant
in the current environment whose *module* has a root in this project's own
libraries (`Checks.Roots.projectRoots`) — independent of whether any
flagship reaches it — and fails elaboration, hence `lake build`, the moment
one of them is an `axiom`. -/

open Lean Elab Meta in
run_cmd do
  let env ← getEnv
  let ownModule (n : Name) : Bool :=
    match env.getModuleIdxFor? n with
    | some idx => Checks.Roots.projectRoots.contains env.header.moduleNames[idx]!.getRoot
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
info: every project declaration uses at most propext, Classical.choice, Quot.sound
-/
#guard_msgs in
#axiom_scan

/-! ## The structural gates

Each gate's module states its rule. Each fails the build on a violation,
and the message pinned above it is what it prints when it passes. -/

/--
info: every imported module's root is a project or dependency root, and the lakefile's libraries and default targets are the project roots
-/
#guard_msgs in
#roots_guard

/--
info: the list model appears only at the log
-/
#guard_msgs in
#lists_only

/--
info: D1 and D2 hold
-/
#guard_msgs in
#directions
