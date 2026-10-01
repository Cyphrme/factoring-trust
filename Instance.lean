import Instance.SuretyLite
import Instance.Trace
import Instance.Grades
import Instance.SelfInstance
import Instance.MonimicGrade

/-!
# Instance — the generality witnesses over Core, and the artifact instance's domains

Mathlib-free (imports `Core`/`Docimastic` only, transitively — a
TCB line the paper states): `Instance.SuretyLite` is a domain of the artifact
instance (`Docimastic`) and states its seed residue there, over the
determination failure (genuineness). Equivocation, the monotonicity failure
between two views, is part 5's (`Core.Carrying.Equivocation`). Neither inhabits the
certifiability failure: its mechanized witnesses are
`Effective.NonCertifiable`'s divergence claims, and generator degeneracy,
cited and not modelled, is its cited one. `Effective.Profiles.cube_realized`
realizes every profile.

## Module map

* `Instance.SuretyLite` — the light source-establishment instance: the
  three-field `LitePayload` guard and the surety ceiling.
* `Instance.Trace` — one concrete eight-member closure of the artifact instance,
  traced admission by admission: the computed source of the paper's
  interval figure, with the floor and ceiling snapshots kernel-checked.
* `Instance.Grades` — the reviewer's guide's grades read as the artifact
  instance's verdicts on the paper: the paper one derived node over its claims,
  each claim's node and evidence fixed by its grade, and two admission
  policies, machine-only and reader-admitting.
* `Instance.SelfInstance` — generated from the paper's claim markers by
  `docs/paper/tools/make_appendices.py`: every claim's grade is
  `Docimastic.classify`'s verdict on it, under both policies, by kernel
  evaluation.
* `Instance.MonimicGrade` — the artifact instance over parts whose payloads
  are claims of the list model, its closure test asking that a part's claim
  endure: a closed part's claim is certifiable, hence determined, and
  monotone, and an enduring claim with no evidence is not closed. A
  classical domain, `noncomputable` by design.
-/
