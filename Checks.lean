import Core
import Effective
import Transport
import Witness
import Ceiling

/-!
# Checks — the axiom footprint evaluator and non-vacuity instances

`Entry`, `Context`, and the former `Context.inhabited`/`Context.nontrivial`
axioms are parameters now (`Core.lean`'s module doc), so nothing in this
development should add an axiom of its own: `#print axioms` on any
declaration should show only a subset of Lean's own three
(`propext`, `Classical.choice`, `Quot.sound`). This file is the evaluator
for that claim, plus the kernel-checked instances showing the parameters'
hypotheses are jointly satisfiable rather than vacuous.

## Why this library, and not one of the six

The flagships checked below span all six libraries (`Core`, `Witness`,
`Ceiling`, `Instance`'s domain lives one level down but is not itself
checked here, `Effective`, `Transport`), and each of the six is layered so
that none imports all the others — `Core` in particular stays import-free
of everything downstream, by design (`Core.lean`'s own TCB note). A file
living inside any one of them could not import the rest without breaking
that layering. `Checks` sits above all six instead, imports the ones the
flagship list actually needs, and is its own default-built `lean_lib`
target (`lakefile.toml`) so `lake build` always re-runs it.

## Reading the two sections

`#guard_msgs in #print axioms <name>` below is red/green: it fails the
build the moment `<name>`'s printed axiom list stops matching the exact
text recorded above it, so a foreign axiom entering any flagship's proof
term is a build failure, not a silent regression. The instances afterward
are `theorem`/`example` declarations that apply a non-vacuity witness at
concrete types with every hypothesis discharged — `Context := Bool`,
`Entry := ℕ`, and two concrete alphabets for the transport/lifting
witnesses — so the parameters this file's first half exonerates of adding
axioms are also shown, here, to admit a real inhabitant.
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
    `EB := Record Bool`) with a concrete injective carrier (`id`) and the
    trivial always-accepting verifier — every hypothesis discharged, not
    merely named. -/
example : ReadsLift (EA := Bool) (EB := Record Bool) (CommA := Record Bool)
    id id (fun _ => True) ⟨Unit, fun _ _ => True⟩ :=
  readsLift_of id id ⟨Unit, fun _ _ => True⟩
    (fun _ _ => ⟨(), trivial⟩) (fun h _ _ => ⟨h, rfl, trivial⟩)

open Trichotomy.Transport in
/-- (c), second half: `liftingScheme_enduringSound` at the same concrete
    alphabets and verifier, over the computable identity commitment as the
    concrete `Γ`. -/
example :
    EnduringSound
      (liftingScheme (Context := Unit) (EA := Bool) (EB := Record Bool)
        id id (S := ⟨Unit, fun _ _ => True⟩) (ψ := fun _ => True)
        (fun _ _ => ⟨(), trivial⟩) (fun h _ _ => ⟨h, rfl, trivial⟩)
        (idCommitmentComp (Entry := Record Bool))) :=
  liftingScheme_enduringSound (Context := Unit) id id ⟨Unit, fun _ _ => True⟩
    (fun _ _ => ⟨(), trivial⟩) (fun h _ _ => ⟨h, rfl, trivial⟩)
    (idCommitmentComp (Entry := Record Bool))

/-- (d) one inclusion-claim witness at `Entry := ℕ`: row 1's verifiable
    cell, determined and monotone, over a concrete entry and context. -/
example : Determined (Witness.Cells.inclusionClaim (Entry := ℕ) Bool 3) ∧
    Monotone (Witness.Cells.inclusionClaim (Entry := ℕ) Bool 3) :=
  ⟨Witness.Cells.inclusionClaim_determined 3, Witness.Cells.inclusionClaim_monotone 3⟩

end Checks
