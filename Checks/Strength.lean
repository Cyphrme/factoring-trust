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
* its statement is the old statement, with only the map's `rename` rows
  applied to the names it mentions;
* its proof uses the row's new declaration.

`Checks/moves.py` checks all three against the declarations at the node's
start: the theorem exists, its statement is the old one up to the renames,
and its proof names the new declaration. The build checks the proof.

A theorem rather than an `example`, because an `example` never enters the
environment, so no tool could find it by the row it answers. Inside
`Checks.Strength.Factoring.x`, the name `Factoring.x` resolves to that
theorem itself, so its proof names the new declaration from the root,
`_root_.Factoring.x`.

The module starts empty. Nothing here is ever weakened or removed without
the maintainer's consent.
-/
