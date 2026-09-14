import Core
import Effective
import Transport
import Witness
import Ceiling

/-!
# Checks — the axiom footprint evaluator

`Entry`, `Context`, and the former `Context.inhabited`/`Context.nontrivial`
axioms are parameters now (`Core.lean`'s module doc), so nothing in this
development should add an axiom of its own: `#print axioms` on any
declaration should show only a subset of Lean's own three
(`propext`, `Classical.choice`, `Quot.sound`). This file is the evaluator
for that claim.

## Why this library, and not one of the six

The flagships checked below span all six libraries (`Core`, `Witness`,
`Ceiling`, `Effective`, `Transport`; `Instance`'s domain lives one level
down but is not itself checked here), and each of the six is layered so
that none imports all the others — `Core` in particular stays import-free
of everything downstream, by design (`Core.lean`'s own TCB note). A file
living inside any one of them could not import the rest without breaking
that layering. `Checks` sits above all six instead, imports the ones the
flagship list actually needs, and is its own default-built `lean_lib`
target (`lakefile.toml`) so `lake build` always re-runs it.

## Reading it

`#guard_msgs in #print axioms <name>` below is red/green: it fails the
build the moment `<name>`'s printed axiom list stops matching the exact
text recorded above it, so a foreign axiom entering any flagship's proof
term is a build failure, not a silent regression.
-/

/-! ## The axiom footprint, flagship by flagship -/

/--
info: 'EonEalm.snapshot_characterization' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms EonEalm.snapshot_characterization

/--
info: 'EonEalm.endurance_iff_monotone' depends on axioms: [propext, Classical.choice]
-/
#guard_msgs in
#print axioms EonEalm.endurance_iff_monotone

/--
info: 'TrichotomyComp.trichotomy_snap_COMP_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TrichotomyComp.trichotomy_snap_COMP_iff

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
info: 'Ceiling.total_subset_provenance_floor' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Ceiling.total_subset_provenance_floor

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
