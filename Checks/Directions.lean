import Checks.Laws
import Lean.Elab.Command

/-!
# Checks.Directions — which way the proofs run

Two results are stated without the stratum's closure, and must stay so, and
one result must not be derived from the characterization. `#directions`
fails the build when either direction is reversed.

* **D1.** The readings of a verifiable claim as determined and as monotone
  hold at any stratum. Their statements use neither `Stratum.Closed` nor
  `Stratum.Fn`: they are not conditions of the closure the
  characterization needs.
* **D2.** Admission is its own law, not a corollary of the
  characterization. The statements of its declarations use neither closure
  constant, and `Factoring.characterization` is not reached from their
  proofs by the traversal `#rests_on` runs (`Checks.Laws`): a project
  declaration is entered unless it is registered, as a law's declaration or
  as a biconditional, and a registered one stops the traversal. The
  characterization is itself registered, so it is reached exactly when a
  proof uses it, directly or through unregistered declarations.

"Uses" is direct use: a constant the statement's own term names. Both
readings are about a verifiable claim, and `Verifiable` mentions the
stratum's maps in its definition; what D1 forbids is a hypothesis on the
statement, not the stratum the statement is about.

## The governed names are data

The gates name no declaration. They read `table`, whose rows are the D1
readings, the D2 declarations, the closure constants and the
characterization. A row is dropped only by a signed cut that names its
successor, and the successor takes the row. An empty row fails the build, so
a gate cannot pass by governing nothing.
-/

namespace Checks.Directions

open Lean Elab Command

/-- The names the direction gates govern. -/
structure Table where
  /-- D1: readings stated without the closure. -/
  readings : Array Name
  /-- D2: the Admission declarations. -/
  admission : Array Name
  /-- The constants of the closure the characterization needs. -/
  closure : Array Name
  /-- The theorem D2's proofs must not reach. -/
  characterization : Name

/-- The governed names. -/
def table : Table where
  readings := #[``Factoring.Verifiable.determined, ``Factoring.Verifiable.monotone]
  admission := #[``Factoring.writeOnce_iff, ``Factoring.enforceable_iff_certifiable]
  closure := #[``Factoring.Stratum.Closed, ``Factoring.Stratum.Fn]
  characterization := ``Factoring.characterization

/-- The closure constants the statement of `n` names directly. -/
def closureIn (env : Environment) (n : Name) : Array Name :=
  match env.find? n with
  | some ci => table.closure.filter ci.type.getUsedConstants.contains
  | none => #[]

/-- Whether `target` is reached from the proofs of `law`'s declarations,
    entering exactly the declarations `Checks.Laws.role` enters. -/
partial def reaches (env : Environment) (law : Checks.Laws.Law) (target : Name) : Bool :=
  go (law.decls.filterMap fun d => (env.find? d).bind (·.value?)).toList {}
where
  go : List Expr → NameSet → Bool
    | [], _ => false
    | v :: rest, entered => Id.run do
      let mut todo := rest
      let mut entered := entered
      for c in v.getUsedConstants do
        if c == target then return true
        if let .enter := Checks.Laws.role env law c then
          unless entered.contains c do
            entered := entered.insert c
            if let some w := (env.find? c).bind (·.value?) then todo := w :: todo
      return go todo entered

/-- `#directions`: D1 and D2 over `table`, as the module documentation
    states. -/
elab "#directions" : command => do
  let env ← getEnv
  let t := table
  if t.readings.isEmpty || t.admission.isEmpty || t.closure.isEmpty then
    throwError "directions: a row of the table is empty, so a gate governs nothing"
  let mut problems : Array MessageData := #[]
  for (gate, names) in [("D1", t.readings), ("D2", t.admission)] do
    for n in names do
      for c in closureIn env n do
        problems := problems.push m!"{gate}: the statement of {n} uses {c}"
  if reaches env { name := "D2", decls := t.admission } t.characterization then
    problems := problems.push
      m!"D2: {t.characterization} is reached from the proofs of {t.admission.toList}"
  unless problems.isEmpty do
    throwError m!"directions:\n{MessageData.joinSep problems.toList "\n"}"
  logInfo "D1 and D2 hold"

end Checks.Directions
