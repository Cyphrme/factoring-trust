import Core
import Log
import Effective
import Monimic
import Docimastic
import Instance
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

## Why this library, and not one of the six

The flagships checked below span all six of the project's libraries
(`Core`, `Log`, `Monimic`, `Docimastic`, `Effective`, `Instance`), and
each of the six is layered so that none imports all the others — `Core` in
particular stays import-free of everything downstream, by design
(`Core.lean`'s own TCB note). A file living inside any one of them could not
import the rest without breaking that layering. `Checks` sits above all six
instead, and imports every one of them: `Core`, `Log`, `Monimic`, `Docimastic`,
`Effective` and `Instance` for the flagship footprints above,
the same `Instance` import also letting the wider axiom scan below actually
see its declarations. It is its own default-built `lean_lib` target
(`lakefile.toml`) so `lake build` always re-runs it.

## Reading the six sections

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
info: 'Monimic.Grammar.Cell.bits_iff' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Monimic.Grammar.Cell.bits_iff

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
info: 'Factoring.presence_endures_iff_erases_nothing' depends on axioms: [Classical.choice]
-/
#guard_msgs in
#print axioms Factoring.presence_endures_iff_erases_nothing

/--
info: 'Monimic.PositionalGrammar.denote_context_blind_empty' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Monimic.PositionalGrammar.denote_context_blind_empty

/--
info: 'Monimic.PositionalGrammar.no_term_denotes_context_claim' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Monimic.PositionalGrammar.no_term_denotes_context_claim

/--
info: 'Instance.PositionalWindow.count_certCost' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Instance.PositionalWindow.count_certCost

/--
info: 'Effective.NonCertifiable.stuckClaim_not_certifiable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Effective.NonCertifiable.stuckClaim_not_certifiable

/--
info: 'Monimic.Grammar.Term.cell_surjective' does not depend on any axioms
-/
#guard_msgs in
#print axioms Monimic.Grammar.Term.cell_surjective

/--
info: 'Monimic.Grammar.no_term_denotes_context_claim' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Monimic.Grammar.no_term_denotes_context_claim

/--
info: 'Docimastic.total_subset_provenance_floor' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Docimastic.total_subset_provenance_floor

/--
info: 'Docimastic.openSurface_partition' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Docimastic.openSurface_partition

/--
info: 'Docimastic.card_openSurface_anti_evidence' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Docimastic.card_openSurface_anti_evidence

/--
info: 'Docimastic.distance_anti_evidence_of_provenance_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Docimastic.distance_anti_evidence_of_provenance_floor

/--
info: 'Docimastic.distance_diamond_shared' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Docimastic.distance_diamond_shared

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
info: 'Effective.Lifting.lift_snapshot_scheme_of_certifiable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Effective.Lifting.lift_snapshot_scheme_of_certifiable

/--
info: 'Factoring.LiftChain.andScheme_enduringSound' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Factoring.LiftChain.andScheme_enduringSound

/--
info: 'Effective.HonestGrammar.HonestTerm.no_overclaim' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Effective.HonestGrammar.HonestTerm.no_overclaim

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
info: 'Effective.PositionalHonest.HonestPositionalTerm.no_overclaim' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Effective.PositionalHonest.HonestPositionalTerm.no_overclaim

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
info: 'Monimic.Connectives.holds_and' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Monimic.Connectives.holds_and

/--
info: 'Monimic.Connectives.holds_or' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Monimic.Connectives.holds_or

/--
info: 'Monimic.Connectives.holds_not' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Monimic.Connectives.holds_not

/--
info: 'Monimic.Connectives.no_exact_rule' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Monimic.Connectives.no_exact_rule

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
info: 'Monimic.Connectives.exact_not_rule' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Monimic.Connectives.exact_not_rule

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
info: 'Monimic.Positional.isLocalHom_iff_fold' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Monimic.Positional.isLocalHom_iff_fold

/--
info: 'Monimic.PositionalBoundary.representation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Monimic.PositionalBoundary.representation

/--
info: 'Monimic.PositionalBoundary.representation_fold' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Monimic.PositionalBoundary.representation_fold

/--
info: 'Monimic.PositionalBoundary.compactMonoid' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Monimic.PositionalBoundary.compactMonoid

/--
info: 'Monimic.PositionalBoundary.compactRange_prefix_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Monimic.PositionalBoundary.compactRange_prefix_le

/--
info: 'Monimic.PositionalBoundary.peak_count_not_flat' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Monimic.PositionalBoundary.peak_count_not_flat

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
info: 'Monimic.PositionalGrammar.coverage' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Monimic.PositionalGrammar.coverage

/--
info: 'Monimic.PositionalGrammar.coverage_moving' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Monimic.PositionalGrammar.coverage_moving

/--
info: 'Monimic.PositionalGrammar.coverage_flat' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Monimic.PositionalGrammar.coverage_flat

/--
info: 'Monimic.PositionalGrammar.adequacy_nominative' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Monimic.PositionalGrammar.adequacy_nominative

/--
info: 'Monimic.PositionalGrammar.checkedFixed_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Monimic.PositionalGrammar.checkedFixed_sound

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
info: 'Effective.certifiableUnder_iff_given' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Effective.certifiableUnder_iff_given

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
info: 'Effective.presence_endures_iff_erases_nothing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Effective.presence_endures_iff_erases_nothing

/--
info: 'Instance.MonimicGrade.closed_endures' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Instance.MonimicGrade.closed_endures

/--
info: 'Instance.MonimicGrade.endures_not_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Instance.MonimicGrade.endures_not_closed

/--
info: 'Factoring.refuted_verifiable' does not depend on any axioms
-/
#guard_msgs in
#print axioms Factoring.refuted_verifiable

/--
info: 'Docimastic.closedClaim_monotone' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Docimastic.closedClaim_monotone

/--
info: 'Docimastic.closedClaim_verifiable' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Docimastic.closedClaim_verifiable

/--
info: 'Docimastic.vouch_refutation_endures' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Docimastic.vouch_refutation_endures

/--
info: 'Docimastic.provenanceFloorByBasis_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Docimastic.provenanceFloorByBasis_iff

/--
info: 'Docimastic.linRealization' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Docimastic.linRealization

/--
info: 'Docimastic.openSurface_of_linRecord' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Docimastic.openSurface_of_linRecord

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

/-! ## Non-vacuity by instance -/

namespace Checks

open Factoring

/-- (a) `exists_undetermined_claim` at `Context := Bool`: `Determined` is a
    genuine restriction over a genuinely two-valued context, not a vacuous
    one, for any entry alphabet. -/
example {Entry : Type} : ∃ φ : Claim Entry Bool, ¬ Factoring.Determined φ :=
  exists_undetermined_claim [] ⟨true, false, by decide⟩

/-- (b), first half: the `(D, ¬C, M)` witness's non-certifiability, at
    `Entry := ℕ` under Mathlib's `Denumerable ℕ` — the alphabet hypothesis
    `Effective.NonCertifiable` needs is met by the simplest possible
    alphabet. -/
example : ¬ Factoring.Certifiable Effective.computable (inferInstance : Primcodable (Record ℕ))
    (Effective.NonCertifiable.stuckClaim (Entry := ℕ) Bool) :=
  Effective.NonCertifiable.stuckClaim_not_certifiable Bool

/-- (c), first half: `readsLift_of` at concrete alphabets (`EA := Bool`,
    `EB := Record Bool`) with a concrete injective carrier (`id`) and a
    non-constant verifier that accepts exactly the record `[true]` — every
    hypothesis discharged, not merely named. The verifier genuinely
    discriminates: it rejects `[false]` (below), so this is not the
    always-accepting verifier in disguise. -/
example : ReadsLift (EA := Bool) (EB := Record Bool) (CommA := Record Bool)
    id id (fun w => w = [true]) (fun h (_ : Unit) => h = [true]) :=
  readsLift_of id id (fun h (_ : Unit) => h = [true])
    (fun _ hψ => ⟨(), hψ⟩) (fun h _ hv => ⟨h, rfl, hv⟩)

/-- The witness verifier above is not the always-accepting one: it provably
    rejects `[false]`. -/
example : ¬ (fun (h : Record Bool) (_ : Unit) => h = [true]) [false] () := by decide

/-- (c), second half: `liftingScheme_enduringSound` at the same concrete
    alphabets and non-constant verifier, over the computable identity
    commitment as the concrete `Γ`. -/
example :
    EnduringSound (prefixGrowth (Record Bool))
      (liftingScheme (Context := Unit) (EA := Bool) (EB := Record Bool)
        id id (V := fun h (_ : Unit) => h = [true]) (ψ := fun w => w = [true])
        (fun _ hψ => ⟨(), hψ⟩) (fun h _ hv => ⟨h, rfl, hv⟩)
        (idCommitment (Entry := Record Bool))) :=
  liftingScheme_enduringSound (Context := Unit) prefix_erases_nothing id id
    (fun h (_ : Unit) => h = [true])
    (fun _ hψ => ⟨(), hψ⟩) (fun h _ hv => ⟨h, rfl, hv⟩)
    (idCommitment (Entry := Record Bool))

/-- (d) one inclusion-claim witness at `Entry := ℕ`: row 1's verifiable
    cell, determined and monotone, over a concrete entry and context. -/
example : Factoring.Determined (present (Entry := ℕ) Bool 3) ∧
    Factoring.Monotone (prefixGrowth ℕ) (present (Entry := ℕ) Bool 3) :=
  ⟨present_determined 3, present_monotone 3⟩

/-- (e) `lift_snapshot_scheme_iff` at `Entry := ℕ`: a
    lifted inclusion claim (A's claim "entry 3 is in the record"), with the
    computable injective carrier `Encodable.encode` and `idCommitment` —
    B then has a snapshot verifier with a computable check. -/
example :
    Verifiable Effective.computable (inferInstance : Primcodable (Record ℕ))
      (idCommitment (Entry := ℕ)).C Eq
      (Factoring.liftedClaim (Context := Bool)
        (Encodable.encode : Record ℕ → ℕ) (id : Record ℕ → Record ℕ)
        (determinedProj (present (Entry := ℕ) Bool 3) (present_determined 3))) :=
  (Effective.Lifting.lift_snapshot_scheme_iff (Context := Bool)
      (Encodable.encode : Record ℕ → ℕ) Computable.encode Encodable.encode_injective
      (id : Record ℕ → Record ℕ) Computable.id (fun _ _ h => h)
      (determinedProj (present (Entry := ℕ) Bool 3) (present_determined 3))
      (idCommitment (Entry := ℕ)) Computable.id).mpr
    (Effective.present_certifiable (Entry := ℕ) Bool 3)

/-- (f) `VCImageSound` holds for the identity commitment: the
    characterization's condition is satisfiable, while
    `enduringScheme_not_imageSound` shows it is not automatic. This is
    satisfied only by surjectivity, though: `idCommitment.C = id` commits
    every value, so `VCImageSound` holds here whatever `VC` does. Instance
    (f′) below gives the condition's genuine content, where `C` is not
    surjective. -/
example : Factoring.VCImageSound (idCommitment (Entry := Bool)) :=
  fun _ h _ _ => ⟨h, rfl⟩

/-- (f′) A lawful commitment with `C := some`, image-sound because `VC` is
    narrowed to accept only between `some` values — never to the target
    `none`. It shares `C := some` with `enduringScheme_not_imageSound`'s
    witness and differs only in `VC`: that witness's `VC` also accepts to the
    target `none` from any source, and `none` is no record's commitment, which
    is exactly what breaks image soundness there. -/
def someImageSoundCommitment : Factoring.Commitment (prefixGrowth Bool) (Option (Record Bool)) where
  C := some
  VCProof := Unit
  VC h₀ h _ := ∃ w₀ w, h₀ = some w₀ ∧ h = some w ∧ Ext w₀ w
  sound := by
    rintro w₀ w _ ⟨a, b, h0, hh, hab⟩
    obtain rfl := Option.some.inj h0
    obtain rfl := Option.some.inj hh
    exact hab
  complete w₀ w hext := ⟨(), w₀, w, rfl, rfl, hext⟩

/-- (f′), the condition itself: `someImageSoundCommitment` is `VCImageSound`. -/
example : VCImageSound someImageSoundCommitment := by
  rintro w₀ h π ⟨w₀', w, hw₀, rfl, _⟩
  exact ⟨w, rfl⟩

/-! ### (i) the head's example: four results settled in one record, three more
verified by the next record's own scheme -/

section TwoRecord


/-- A's four readings: whether the record's entries 0 through 3 are `true`
    (`List.getD` defaults a missing entry to `false`, so a record shorter
    than the position in question fails that reading). -/
def twoRecordP0 (w : Record Bool) : Prop := w.getD 0 false = true
def twoRecordP1 (w : Record Bool) : Prop := w.getD 1 false = true
def twoRecordP2 (w : Record Bool) : Prop := w.getD 2 false = true
def twoRecordP3 (w : Record Bool) : Prop := w.getD 3 false = true

/-- A's claim: the four readings above, conjoined — four independent,
    non-constant, decidable record predicates (the four
    `twoRecordP*`-independence examples below each exhibit a record where
    the other three hold and it alone fails). -/
def twoRecordψ (w : Record Bool) : Prop :=
  twoRecordP0 w ∧ twoRecordP1 w ∧ twoRecordP2 w ∧ twoRecordP3 w

/-- A's scheme: its verifier checks all four readings of `twoRecordψ`. -/
def twoRecordS : Scheme oracle () (id : Record Bool → Record Bool) (fun w (_ : Unit) => twoRecordψ w)
    where
  Proof := Unit
  eP := ()
  V := fun h _ => twoRecordψ h
  dec := trivial
  complete := fun _ _ hψ => ⟨(), hψ⟩

/-- The base link of the head's chain: one record, `twoRecordS` checking the
    four-conjunct claim, image-sound since its commitment is the identity. -/
def twoRecordPrev : LiftChain Bool (Record Bool) id twoRecordψ :=
  .base id twoRecordψ twoRecordS (fun h _ hv => ⟨h, rfl, fun _ => hv⟩)

/-- `twoRecordS` is not the always-accepting verifier: it provably rejects
    `[false]` — its first reading, entry 0, is `false`, not `true`. -/
example : ¬ twoRecordS.V [false] () := by
  unfold twoRecordS twoRecordψ twoRecordP0 twoRecordP1 twoRecordP2 twoRecordP3
  decide

/-- Independence: `twoRecordP0` can fail while the other three hold. -/
example :
    ¬ twoRecordP0 [false, true, true, true] ∧ twoRecordP1 [false, true, true, true] ∧
      twoRecordP2 [false, true, true, true] ∧ twoRecordP3 [false, true, true, true] := by
  unfold twoRecordP0 twoRecordP1 twoRecordP2 twoRecordP3; decide

/-- Independence: `twoRecordP1` can fail while the other three hold. -/
example :
    twoRecordP0 [true, false, true, true] ∧ ¬ twoRecordP1 [true, false, true, true] ∧
      twoRecordP2 [true, false, true, true] ∧ twoRecordP3 [true, false, true, true] := by
  unfold twoRecordP0 twoRecordP1 twoRecordP2 twoRecordP3; decide

/-- Independence: `twoRecordP2` can fail while the other three hold. -/
example :
    twoRecordP0 [true, true, false, true] ∧ twoRecordP1 [true, true, false, true] ∧
      ¬ twoRecordP2 [true, true, false, true] ∧ twoRecordP3 [true, true, false, true] := by
  unfold twoRecordP0 twoRecordP1 twoRecordP2 twoRecordP3; decide

/-- Independence: `twoRecordP3` can fail while the other three hold. -/
example :
    twoRecordP0 [true, true, true, false] ∧ twoRecordP1 [true, true, true, false] ∧
      twoRecordP2 [true, true, true, false] ∧ ¬ twoRecordP3 [true, true, true, false] := by
  unfold twoRecordP0 twoRecordP1 twoRecordP2 twoRecordP3; decide

/-- B's alphabet: entries are A-commitments, `Record Bool` itself (the identity
    carrier `id`, injective). -/
abbrev TwoRecordB := Record Bool

/-- The A commitment all four of `twoRecordψ`'s readings hold at — carried by
    B's record below as the value the lift is witnessed through. -/
def twoRecordE1 : TwoRecordB := [true, true, true, true]
def twoRecordE2 : TwoRecordB := [false]
def twoRecordE3 : TwoRecordB := [true, true]

theorem twoRecordψ_E1 : twoRecordψ twoRecordE1 := by
  unfold twoRecordψ twoRecordP0 twoRecordP1 twoRecordP2 twoRecordP3 twoRecordE1; decide

/-- B's three native claims, the `present` shape: membership of a fixed
    A-commitment. -/
def twoRecordC1 : Claim TwoRecordB Bool := fun w _ => twoRecordE1 ∈ w
def twoRecordC2 : Claim TwoRecordB Bool := fun w _ => twoRecordE2 ∈ w
def twoRecordC3 : Claim TwoRecordB Bool := fun w _ => twoRecordE3 ∈ w

theorem twoRecordC1_det : Factoring.Determined twoRecordC1 := fun _ _ _ => Iff.rfl
theorem twoRecordC2_det : Factoring.Determined twoRecordC2 := fun _ _ _ => Iff.rfl
theorem twoRecordC3_det : Factoring.Determined twoRecordC3 := fun _ _ _ => Iff.rfl

theorem twoRecordC1_mono : Factoring.Monotone (prefixGrowth TwoRecordB) twoRecordC1 := by
  intro w w' _ hmem hext; obtain ⟨u, hu⟩ := hext; rw [hu]; exact List.mem_append_left u hmem
theorem twoRecordC2_mono : Factoring.Monotone (prefixGrowth TwoRecordB) twoRecordC2 := by
  intro w w' _ hmem hext; obtain ⟨u, hu⟩ := hext; rw [hu]; exact List.mem_append_left u hmem
theorem twoRecordC3_mono : Factoring.Monotone (prefixGrowth TwoRecordB) twoRecordC3 := by
  intro w w' _ hmem hext; obtain ⟨u, hu⟩ := hext; rw [hu]; exact List.mem_append_left u hmem

/-- Independence: B's first native claim can fail while the other two hold —
    a record carrying `twoRecordE2` and `twoRecordE3`, not `twoRecordE1`. -/
example :
    ¬ twoRecordC1 [twoRecordE2, twoRecordE3] true ∧ twoRecordC2 [twoRecordE2, twoRecordE3] true ∧
      twoRecordC3 [twoRecordE2, twoRecordE3] true := by
  unfold twoRecordC1 twoRecordC2 twoRecordC3 twoRecordE1 twoRecordE2 twoRecordE3; decide

/-- Independence: B's second native claim can fail while the other two
    hold — a record carrying `twoRecordE1` and `twoRecordE3`, not
    `twoRecordE2`. -/
example :
    twoRecordC1 [twoRecordE1, twoRecordE3] true ∧ ¬ twoRecordC2 [twoRecordE1, twoRecordE3] true ∧
      twoRecordC3 [twoRecordE1, twoRecordE3] true := by
  unfold twoRecordC1 twoRecordC2 twoRecordC3 twoRecordE1 twoRecordE2 twoRecordE3; decide

/-- Independence: B's third native claim can fail while the other two
    hold — the same record (i)'s rejection below uses, carrying
    `twoRecordE1` and `twoRecordE2`, not `twoRecordE3`. -/
example :
    twoRecordC1 [twoRecordE1, twoRecordE2] true ∧ twoRecordC2 [twoRecordE1, twoRecordE2] true ∧
      ¬ twoRecordC3 [twoRecordE1, twoRecordE2] true := by
  unfold twoRecordC1 twoRecordC2 twoRecordC3 twoRecordE1 twoRecordE2 twoRecordE3; decide

/-- B's native Core claim: the conjunction of the three. -/
def twoRecordφ : Claim TwoRecordB Bool :=
  Claim.and (Claim.and twoRecordC1 twoRecordC2) twoRecordC3

theorem twoRecordφ_det : Factoring.Determined twoRecordφ :=
  and_determined (and_determined twoRecordC1_det twoRecordC2_det) twoRecordC3_det
theorem twoRecordφ_mono : Factoring.Monotone (prefixGrowth TwoRecordB) twoRecordφ :=
  and_monotone (and_monotone twoRecordC1_mono twoRecordC2_mono) twoRecordC3_mono

/-- The explicit paired checker for `twoRecordφ`'s three conjuncts. -/
def twoRecordChk (w : Record TwoRecordB) (_ : Unit) : Prop :=
  (twoRecordE1 ∈ w ∧ twoRecordE2 ∈ w) ∧ twoRecordE3 ∈ w

theorem twoRecordφ_checker : ∀ w ξ, twoRecordφ w ξ ↔ ∃ t, twoRecordChk w t :=
  fun _ _ => ⟨fun h => ⟨(), h⟩, fun ⟨_, h⟩ => h⟩

/-- The head's chain, verified at its own last record: `LiftChain.andScheme` at
    `idCommitment` over B's alphabet. -/
noncomputable def twoRecordScheme :
    Scheme oracle () (idCommitment (Entry := TwoRecordB)).C
      (Claim.and (liftedClaim (Context := Bool) (id : Record Bool → TwoRecordB) id twoRecordψ)
        twoRecordφ) :=
  twoRecordPrev.andScheme (Context := Bool) id Unit twoRecordChk twoRecordφ_checker
    (idCommitment (Entry := TwoRecordB))

/-- (i), first half: `LiftChain.andScheme_enduringSound` at the concrete instance
    above — the head's example, four results settled in one record and three
    more in the next, verified by the next record's own scheme. -/
theorem twoRecordScheme_enduringSound : EnduringSound (prefixGrowth TwoRecordB) twoRecordScheme :=
  twoRecordPrev.andScheme_enduringSound (Context := Bool) prefix_erases_nothing id twoRecordφ_mono
    Unit twoRecordChk twoRecordφ_checker (idCommitment (Entry := TwoRecordB))

/-- (i), at the rejected record: A's lifted claim holds there, carried by
    `twoRecordE1`, which satisfies all four of A's readings
    (`twoRecordψ_E1`). -/
example :
    lift (id : Record Bool → TwoRecordB) id twoRecordψ
      ([twoRecordE1, twoRecordE2] : Record TwoRecordB) :=
  ⟨twoRecordE1, (by unfold twoRecordE1 twoRecordE2; decide), twoRecordE1, rfl, twoRecordψ_E1⟩

/-- (i), at the rejected record: B's first native claim holds there. -/
example : twoRecordC1 ([twoRecordE1, twoRecordE2] : Record TwoRecordB) true := by
  unfold twoRecordC1 twoRecordE1 twoRecordE2; decide

/-- (i), at the rejected record: B's second native claim holds there. -/
example : twoRecordC2 ([twoRecordE1, twoRecordE2] : Record TwoRecordB) true := by
  unfold twoRecordC2 twoRecordE1 twoRecordE2; decide

/-- (i), second half: the scheme's verifier rejects a concrete certificate at a
    concrete commitment where the third of B's three native claims fails —
    A's lifted claim and B's first two native claims all hold at that
    record (the three facts just above), and only `twoRecordE3` is absent
    from `[twoRecordE1, twoRecordE2]`; every A-record-carrying prefix of it
    inherits that absence (`List.mem_append_left`). -/
example : ¬ ∃ c, twoRecordScheme.V ([twoRecordE1, twoRecordE2] : Record TwoRecordB) c := by
  intro ⟨c, hacc⟩
  obtain ⟨wB, ⟨⟨_cA, _sp⟩, _w⟩, _vc⟩ := c
  have he3 : twoRecordE3 ∈ wB := hacc.1.2.2
  have hvc : wB ⊑ ([twoRecordE1, twoRecordE2] : Record TwoRecordB) := hacc.2
  obtain ⟨u, hu⟩ := hvc
  have hin : twoRecordE3 ∈ wB ++ u := List.mem_append_left u he3
  rw [← hu] at hin
  exact absurd hin (by decide)

end TwoRecord

/-- (j), first half: `no_term_denotes_context_claim` at `Context := Bool` —
    no term of the language denotes the claim `fun _ ξ => ξ = true`
    (`Factoring.exists_undetermined_claim`'s own witness), at any `Entry`,
    `M`, `Γm`, `V` the language admits. Non-vacuity: `true ≠ false`
    genuinely separates `Bool`, so the hypothesis is satisfiable, and the
    conclusion is the nontrivial "no such `t` exists," not a claim about an
    empty type. -/
example {Entry M V : Type} {Γm : Instance.QueryProof.FoldMonoid M} :
    ¬ ∃ t : @Monimic.Grammar.Term Entry Bool M Γm V,
        Monimic.Grammar.denote Bool t = fun _ ξ => ξ = true :=
  Monimic.Grammar.no_term_denotes_context_claim true false (by decide)

/-- (j), second half: the contrast — a term genuinely IS context-dependent
    at a nonempty record, so (j)'s first half is not "terms ignore context
    altogether" in disguise. `row2_nondegenerate` at `Entry := ℕ`,
    `Context := Bool` already discharges `¬ Determined` from actual fold
    behavior at the one-entry record `[0]` (its own proof, in
    `Monimic/Grammar.lean`, exhibits the separating record concretely). -/
example :
    ∃ ξ₁ : Bool,
      ¬ Factoring.Determined
        (Monimic.Grammar.denote Bool
          (Monimic.Grammar.Term.worldFixed (Γm := Instance.QueryProof.listMonoid Bool)
            (fun (_ : ℕ) ξ => [ξ]) id 0 1 [ξ₁])) := by
  obtain ⟨ξ₁, _, _, hndet⟩ :=
    Monimic.Grammar.row2_nondegenerate (Entry := ℕ) (Context := Bool)
      ⟨true, false, by decide⟩ (0 : ℕ)
  exact ⟨ξ₁, hndet⟩

/-! ### (k) the checked/unchecked certifiability probe: a checked and an
unchecked term whose certifiability genuinely differs -/

/-- Row 1 (checked, `Entry := ℕ`, `Context := Bool`): its denotation genuinely
    IS computably certifiable — the proof its tag is required to carry. -/
example :
    Factoring.Certifiable Effective.computable (inferInstance : Primcodable (Record ℕ))
      (Monimic.Grammar.denote Bool
        (Effective.HonestGrammar.row1Term (Entry := ℕ) (Context := Bool) 3 0 2)) :=
  (Effective.HonestGrammar.row1HonestTerm (Entry := ℕ) (Context := Bool) 3 0 2).honest

/-- Row 4 (unchecked, same concrete types): its denotation is determined and
    genuinely NOT computably certifiable — the tag is not required to prove
    this (an "unchecked" row carries no certifiability obligation,
    `certSignature .row4 = True`), but the fact holds of this particular
    witness regardless, so the two tags are not trivially interchangeable. -/
example :
    Factoring.Determined (Monimic.Grammar.denote Bool
        (Effective.HonestGrammar.row4Term (Entry := ℕ) (Context := Bool))) ∧
      ¬ Factoring.Certifiable Effective.computable (inferInstance : Primcodable (Record ℕ))
        (Monimic.Grammar.denote Bool
          (Effective.HonestGrammar.row4Term (Entry := ℕ) (Context := Bool))) :=
  Effective.HonestGrammar.row4_not_certifiable

/-- Row 1 over the positional grammar (same concrete types): the flat
    witness read through `ofFlat` still carries its computable certifiability
    proof, so the positional `HonestPositionalTerm`'s obligation is inhabited. -/
example :
    Factoring.Certifiable Effective.computable (inferInstance : Primcodable (Record ℕ))
      (Monimic.PositionalGrammar.denote Bool
        (Effective.PositionalHonest.row1HonestTerm (Entry := ℕ) (Context := Bool) 3 0 2).term) :=
  (Effective.PositionalHonest.row1HonestTerm (Entry := ℕ) (Context := Bool) 3 0 2).honest

/-! ### (l) the computable-∧ closure probe: two computably certifiable claims
whose conjunction is not trivially true -/

/-- Two concrete Row-1 claims (`Entry := ℕ`, membership of `3` and of `5`)
    close under `∧` at the computable stratum. -/
example :
    Factoring.Certifiable Effective.computable (inferInstance : Primcodable (Record ℕ))
        (Claim.and (present (Entry := ℕ) Bool 3)
          (present (Entry := ℕ) Bool 5)) ∧
      Factoring.Monotone (prefixGrowth ℕ) (Claim.and (present (Entry := ℕ) Bool 3)
        (present (Entry := ℕ) Bool 5)) :=
  Effective.Composition.and_closed_row1_comp
    (Effective.present_certifiable Bool 3)
    (Effective.present_certifiable Bool 5)
    (present_monotone 3)
    (present_monotone 5)

/-- The conjunction is refuted by the empty record — not the trivially-true
    claim `and_closed_row1_comp`'s conclusion could otherwise be mistaken
    for. -/
example :
    ¬ Claim.and (present (Entry := ℕ) Bool 3)
        (present (Entry := ℕ) Bool 5) ([] : Record ℕ) true := by
  rintro ⟨h3, _⟩
  simp [present] at h3

/-- ...and satisfied by a record carrying both entries — genuinely
    non-trivial in both directions. -/
example :
    Claim.and (present (Entry := ℕ) Bool 3)
      (present (Entry := ℕ) Bool 5) ([3, 5] : Record ℕ) true := by
  constructor <;> simp [present]

/-! ### (m) the off-image counterexample at the paper's instantiation -/

/-- `positionalWindowScheme_not_imageSound` at `binaryCover` with
    `P := Aligned` — the prefix scheme's own decomposition and completeness
    predicate — over the flat list monoid at `Entry := Bool`, with
    `someCommitment`'s `none` as the digest no record produces. -/
example :=
  Instance.OffImage.positionalWindowScheme_not_imageSound
    (Monimic.Positional.flat (Instance.QueryProof.listMonoid Bool))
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
      (.flat (Effective.HonestGrammar.row1HonestTerm (Entry := ℕ) (Context := Bool) 3 0 2))
      (.not (.flat (Effective.HonestGrammar.row3HonestTerm (Entry := ℕ) (Context := Bool) 3))))

/-! ### (o) the canonical factoring and the eight cells, at `Entry := ℕ` -/

/-- The canonical factoring's existence half at the computable identity
    commitment: each of the four verification questions is its factors. -/
example := (Effective.factoring_canonical (Context := Bool)
  (idCommitment (Entry := ℕ)) Effective.idCommitment_C_computable
  Effective.idCommitment_VC_computablePred).1

/-- An empty cell: no claim over `ℕ` is certifiable, monotone and undetermined. -/
example : ¬ ∃ φ : Claim ℕ Bool, (Factoring.Determined φ ↔ false = true) ∧
    (Factoring.Certifiable Effective.computable
      (inferInstance : Primcodable (Record ℕ)) φ ↔ true = true) ∧
    (Factoring.Monotone (prefixGrowth ℕ) φ ↔ true = true) :=
  fun h => absurd ((Effective.Cells.cells_realized false true true).mp h rfl) (by decide)

/-- An inhabited cell: some claim over `ℕ` is determined, monotone, and not
    computably certifiable (row 4). -/
example : ∃ φ : Claim ℕ Bool, (Factoring.Determined φ ↔ true = true) ∧
    (Factoring.Certifiable Effective.computable
      (inferInstance : Primcodable (Record ℕ)) φ ↔ false = true) ∧
    (Factoring.Monotone (prefixGrowth ℕ) φ ↔ true = true) :=
  (Effective.Cells.cells_realized true false true).mpr fun _ => rfl

/-! ### (o′) the order of failure, at the computable stratum -/

/-- The order of failure stops at certifiability for a claim that is
    determined and monotone but has no computable checker: at the computable
    stratum, over prefix growth, `failureMode`'s middle branch is inhabited. -/
example : failureMode Effective.computable (inferInstance : Primcodable (Record ℕ))
    (prefixGrowth ℕ) (Effective.NonCertifiable.stuckClaim (Entry := ℕ) Bool) =
      some .certifiability := by
  rcases failureMode_cases Effective.computable (inferInstance : Primcodable (Record ℕ))
      (prefixGrowth ℕ) (Effective.NonCertifiable.stuckClaim (Entry := ℕ) Bool) with
    ⟨hnd, _⟩ | ⟨_, _, h⟩ | ⟨hc, _, _⟩ | ⟨hc, _, _⟩
  · exact absurd (Effective.NonCertifiable.stuckClaim_determined Bool) hnd
  · exact h
  · exact absurd hc (Effective.NonCertifiable.stuckClaim_not_certifiable Bool)
  · exact absurd hc (Effective.NonCertifiable.stuckClaim_not_certifiable Bool)

/-! ### (p) the self-instance's vouched branch, which the paper does not yet use -/

/-- A vouched claim is vouched and not closed under either policy: its
    source's vouch establishes it, and nothing corroborates it. -/
example : Instance.Grades.verdicts Instance.Grades.machineOnly [("c", .vouched)] = [.vouched] ∧
    Instance.Grades.verdicts Instance.Grades.readerAdmitting [("c", .vouched)] = [.vouched] := by
  decide +kernel

/-! ### (q) the erasure lemma: the log's side

Its other side, growth that overwrites, is part 2's own instance
(`Factoring.overwrite_erases`, `Factoring.overwrite_presence_not_verifiable`). -/

/-- Prefix growth erases nothing: appending keeps every entry, so a log is a
    monimograph. -/
example : ErasesNothing (prefixGrowth ℕ) := by
  rintro w _ ⟨u, rfl⟩ e he
  exact List.mem_append_left u he

/-- Inclusion growth erases nothing, by definition: a fact base is a
    monimograph. -/
example : ErasesNothing (inclGrowth ℕ) := fun _ _ h => h

/-- A log erases nothing: over the identity commitment to records growing by
    prefix, every presence claim endures. -/
example : ∀ e : ℕ, Factoring.Verifiable oracle () (idCommitment (Entry := ℕ)).C
    (prefixGrowth ℕ).grow (present Bool e) :=
  (presence_endures_iff_erases_nothing (prefixGrowth ℕ) idCommitment).mp
    fun _ _ ⟨u, hu⟩ _ he => hu ▸ List.mem_append_left u he

/-! ### (r) positional context-blindness at `Context := Bool` -/

/-- No positional term denotes "the context is `true`", at any carrier. -/
example {Entry V : Type} {M : Nat → Nat → Type} {Γm : Monimic.Positional.PositionalMonoid M} :
    ¬ ∃ t : @Monimic.PositionalGrammar.PositionalTerm Entry Bool M Γm V,
        Monimic.PositionalGrammar.denote Bool t = fun _ ξ => ξ = true :=
  Monimic.PositionalGrammar.no_term_denotes_context_claim true false (by decide)

/-! ### (s) the count row at a concrete opener -/

/-- The count row's hypotheses are met by the honest opener over the identity
    commitment and the binary cover: an accepted count certificate costs at most
    the cover's openings times `log₂ (b − a) + 1` bits. -/
example (p : ℕ → Bool) (a b : Nat) (w : Record ℕ)
    (c : List (Σ _ : Instance.Window.Block, Nat))
    (hacc : (Instance.PositionalWindow.positionalWindowScheme
      (Monimic.Positional.flat Instance.PositionalWindow.countMonoid) idCommitment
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
example : ∀ k, ¬ Factoring.Owes Effective.computable (inferInstance : Primcodable ℕ)
    (inferInstance : Primcodable (ℕ × Bool)) counterGrowth recNumber (fun _ ξ => ξ.1 = 0) k
  | .determination => fun h => h fun _ _ _ ho => by simp only [recNumber] at ho; simp only [ho]
  | .certifiability => fun h => h ⟨Unit, inferInstance, fun p _ => p.2.1 = 0,
      PrimrecPred.computablePred (Primrec.eq.comp
        (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) (Primrec.const 0)),
      fun _ _ => ⟨fun h => ⟨(), h⟩, fun ⟨_, h⟩ => h⟩⟩
  | .monotonicity => fun h => h fun _ _ _ h _ => h

/-- Under the design that records nothing, the same claim owes a witness. -/
example : Factoring.Owes Effective.computable (inferInstance : Primcodable ℕ)
    (inferInstance : Primcodable (ℕ × Bool)) counterGrowth
    (fun w ξ => (fun _ => ()) (w, recNumber w ξ)) (fun _ ξ => ξ.1 = 0) .determination :=
  fun h => absurd ((h 0 (0, true) (1, true) rfl).mp rfl) (by decide)

/-- The claim that the bit is set owes a witness under every design that
    records a function of the record and the number: the witness for what the
    domain cannot record is irreducible. -/
example (D : Type) (d : ℕ × ℕ → D) :
    Factoring.Owes Effective.computable (inferInstance : Primcodable ℕ)
      (inferInstance : Primcodable (ℕ × Bool)) counterGrowth (fun w ξ => d (w, recNumber w ξ))
      (fun _ ξ => ξ.2 = true) .determination :=
  Factoring.record_all_least_owed counterGrowth recNumber d _ .determination
    fun h => absurd ((h 0 (0, true) (0, false) rfl).mp rfl) (by decide)

/-- A claim about a fact the domain cannot record, such as who holds a key,
    here that the bit is set: under the design that records nothing it owes a
    witness and nothing else, since a checker given the context decides it and
    growth cannot revoke it. Certifiability under the design fails for it, and
    still no voucher is owed. -/
example : Factoring.Owes Effective.computable (inferInstance : Primcodable ℕ)
      (inferInstance : Primcodable (ℕ × Bool)) counterGrowth
      (fun w ξ => (fun _ => ()) (w, recNumber w ξ)) (fun _ ξ => ξ.2 = true) .determination ∧
    ¬ Factoring.Owes Effective.computable (inferInstance : Primcodable ℕ)
      (inferInstance : Primcodable (ℕ × Bool)) counterGrowth
      (fun w ξ => (fun _ => ()) (w, recNumber w ξ)) (fun _ ξ => ξ.2 = true) .certifiability ∧
    ¬ Factoring.Owes Effective.computable (inferInstance : Primcodable ℕ)
      (inferInstance : Primcodable (ℕ × Bool)) counterGrowth
      (fun w ξ => (fun _ => ()) (w, recNumber w ξ)) (fun _ ξ => ξ.2 = true) .monotonicity ∧
    ¬ Factoring.CertifiableUnder Effective.computable (inferInstance : Primcodable ℕ)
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
    Factoring.Owes Effective.computable (inferInstance : Primcodable (Record ℕ))
      (inferInstance : Primcodable Bool) (prefixGrowth ℕ)
      (fun w ξ => d (w, (fun (_ : Record ℕ) (ξ : Bool) => ξ) w ξ))
      (fun w _ => ∃ e ∈ w, Effective.NonCertifiable.Diverges e) .certifiability := by
  refine Factoring.record_all_least_owed (prefixGrowth ℕ) (fun _ ξ => ξ) d _ .certifiability ?_
  rintro ⟨W, eW, Chk, hChk, hφ⟩
  letI := eW
  exact Effective.NonCertifiable.stuckClaim_not_certifiable Bool
    ⟨W, eW, fun w t => Chk (w, true) t,
      Effective.ComputablePred.comp hChk
        ((Computable.fst.pair (Computable.const true)).pair Computable.snd),
      fun w _ => hφ (w, true) ()⟩

/-- Over the computable design that records the number, the claim that it is
    `0` is determined, so a checker given the context yields one reading the
    designed record alone: `Owes` charges no voucher, and none is owed. -/
example : Factoring.CertifiableUnder Effective.computable (inferInstance : Primcodable ℕ)
    (inferInstance : Primcodable ℕ) recNumber (fun _ ξ => ξ.1 = 0) :=
  (Effective.certifiableUnder_iff_given (o := recNumber)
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
  exact ⟨(writeOnce_iff (S := oracle) _ () _).mpr ⟨hcertTrue, hmonoTrue⟩,
    fun h => hnmonoZero ((writeOnce_iff (S := oracle) _ () _).mp h).2⟩

/-! ### (v) Equivocation (Q1–Q3) non-vacuity, at `Entry := Bool`,
`Context := Unit`: the lone view is undetermined; disagreement under the
identity tag is determined and monotone, and it has an enduring scheme at
the oracle stratum over the identity commitment. -/

example :
    ¬ Factoring.Determined (R := Record Bool) (X := Record Bool)
        (fun w ξ => viewsConsistent w ξ) ∧
    Factoring.Determined (splitDiverge (Entry := Bool) (Context := Unit) id) ∧
    Factoring.Monotone (prefixGrowth Bool) (splitDiverge (Entry := Bool) (Context := Unit) id) ∧
    Verifiable oracle () (idCommitment (Entry := Bool)).C (prefixGrowth Bool).grow
      (splitDiverge (Context := Unit) id) :=
  ⟨oneView_agreement_undetermined (prefixGrowth Bool)
      (singleton_not_consistent (by decide : (true : Bool) ≠ false)),
    splitDiverge_determined id, splitDiverge_monotone id,
    divergence_enduring (idCommitment (Entry := Bool)) id⟩

/-! ### (w) evidence names a part: `Identified` both ways. The artifact
instance's witness closure and the paper graded by its own grades, whose parts are
numbered positionally, are identified; the closure behind
`provenanceFloor_basis_keyed_admits_anonymous`, two members sharing `id = 1`,
is not, which is the hypothesis `provenanceFloorByBasis_iff` needs. -/

example : Docimastic.Identified Docimastic.wNode := by decide +kernel

example : Docimastic.Identified (Instance.Grades.paper Instance.SelfInstance.claims) := by
  decide +kernel

example : ¬ Docimastic.Identified
    (Docimastic.Node.derived (Payload := Bool) 2 true
      [Docimastic.Node.derived 1 true [], Docimastic.Node.derived 1 false []]) := by decide +kernel

end Checks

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
