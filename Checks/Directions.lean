import Checks.Laws
import Lean.Elab.Command

/-!
# Checks.Directions — which way the proofs run

Three claims of the development are about its form rather than its
content: which hypotheses a statement carries, and which results a proof
rests on. Each relates results within one rank, so none is a rank fact;
that nothing rests on a higher rank is `#rank_guard`'s
(`Checks.Tags`), and no direction here repeats it. D1 and D2 are checked
here; D3 is pinned where the statements are.

* **D1. The collapse's supporting form holds at every stratum.** A
  verifiable claim collapses to a scheme that decides it through the record
  and keeps it along growth (`Factoring.Verifiable.collapse`), and its
  readings as determined and as monotone follow. The statement uses neither
  `Stratum.Closed` nor `Stratum.Fn`: these are not conditions of the closure the
  characterization needs. "Uses" is direct use, a constant the statement's
  own term names; `Verifiable` mentions the stratum's maps in its
  definition, and what D1 forbids is a hypothesis on the statement, not the
  stratum the statement is about.
* **D2. Write-once is a corollary of the collapse, not of the
  characterization.** The statements of its declarations use neither
  closure constant, and no proof reached from theirs names
  `Factoring.characterization`. The proofs reached are the ones `#rests_on`
  enters (`Checks.Laws`): a project declaration is entered unless it is
  registered, as a law's declaration or as a biconditional, and a
  registered one stops the traversal, so the walk stops at the collapse,
  `Factoring.verifiable_iff_pullback`, which Write-once is registered a
  corollary of. A name counts whether or not the proof uses it, so D2 fails
  on everything `#rests_on` would charge to the characterization and also
  on a mention it would not, such as an unused `have`.
* **D3. Each setting carries only its own premises.** Each of
  `non_crossing`'s eight lines, and each of the four lines of a design
  (`Core.Maps.DesignReduction`), is pinned with its statement in
  `Checks.lean`'s foundation and maps pins, so a hypothesis moving onto a
  line it does not belong to fails the build.

`#directions` fails the build when D1 or D2 is reversed. It names no
declaration itself: it reads `table`, whose rows are the collapse, the
Write-once declarations, the closure constants and the characterization. A
row with nothing in it fails the build, so the gate cannot pass by governing
nothing.
-/

namespace Checks.Directions

open Lean Elab Command

/-- The names the direction gates govern. -/
structure Table where
  /-- D1: readings stated without the closure. -/
  readings : Array Name
  /-- D2: the Write-once declarations. -/
  admission : Array Name
  /-- The constants of the closure the characterization needs. -/
  closure : Array Name
  /-- The theorem D2's proofs must not reach. -/
  characterization : Name

/-- The governed names. -/
def table : Table where
  readings := #[``Factoring.Verifiable.collapse]
  admission := #[``Factoring.writeOnce_iff]
  closure := #[``Factoring.Stratum.Closed, ``Factoring.Stratum.Fn]
  characterization := ``Factoring.characterization

/-- The closure constants the statement of `n` names directly. -/
def closureIn (env : Environment) (n : Name) : Array Name :=
  match env.find? n with
  | some ci => table.closure.filter ci.type.getUsedConstants.contains
  | none => #[]

/-- Whether `target` is named in the proofs of `law`'s declarations or of
    any declaration they reach, entering exactly the declarations
    `Checks.Laws.role` enters. -/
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
  if reaches env { name := "D2", rank := .foundation, decls := t.admission }
      t.characterization then
    problems := problems.push
      m!"D2: {t.characterization} is named in the proofs reached from {t.admission.toList}"
  unless problems.isEmpty do
    throwError m!"directions:\n{MessageData.joinSep problems.toList "\n"}"
  logInfo "D1 and D2 hold"

end Checks.Directions
