import Core
import Effective
import Transport
import Monimic
import Docimastic
import Instance

/-!
# Checks.Strength — no statement lost strength

When a declaration's statement changes for any reason other than a rename,
this module states the old statement again and proves it from the new
declaration. A generalization that quietly weakened then fails the build.

The rule, with `docs/paper/tools/lean-renames.tsv` as its data:

* a row of kind `generalized` or `replaced` whose old name is a theorem
  gets a theorem here, named `Checks.Strength.<old name>`;
* its statement is the old statement, with the map's `rename` rows applied
  to the names it mentions, and every frozen name sent to its copy (below);
* its proof uses the row's new declaration.

`Checks/moves.py` checks all three against the declarations at the node's
start: the theorem exists, its statement is the old one up to that mapping,
and its proof names the new declaration. The build checks the proof.

A theorem rather than an `example`, because an `example` never enters the
environment, so no tool could find it by the row it answers. Inside
`Checks.Strength.Factoring.x`, the name `Factoring.x` resolves to that
theorem itself, so its proof names the new declaration from the root,
`_root_.Factoring.x`.

## Re-typed definitions

When a node changes the type or value of a definition, structure or
inductive whose name it keeps, or removes one, every statement that
mentions it changes too, and could not be restated over the new one. So the
base declaration is frozen: a verbatim copy is declared as
`Checks.Strength.Base.<old>`, with a `frozen` row in the map. A frozen
copy's type and value are the base's, with every constant that is itself
frozen mapped to its `Base` copy, and every other constant mapped through
the map's `rename` rows. Each frozen definition carries one bridge,
`Checks.Strength.Base.<old>.bridge`, relating it to its successor:

* a `↔` for a proposition-valued definition;
* for a type, maps both ways that preserve the predicates the statements
  use.

A declaration whose statement changes only because a definition it
mentions was frozen owes a theorem `Checks.Strength.<old>` when it is
registered, guarded, generalized by the plan, or cited by the paper. That
theorem states its base statement over the frozen copies and proves it from
the declaration at the tip, through the bridges. Every other such
declaration takes a `retyped` row, and the reviewer reads its statement
before and after.

## Lifetime

The frozen copies and the strength theorems are evidence for the pass, not
part of the artifact: a frozen copy of the old model is a second model.
`Checks/moves.py` checks them at every checkpoint through the last
mathematical one; then they are deleted in one commit citing the last
checkpoint at which `moves.py` exited 0. Until then nothing here is weakened
or removed without the maintainer's consent.
-/
