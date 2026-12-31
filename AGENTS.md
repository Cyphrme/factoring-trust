# Factoring Trust — project boundary

## Goal
The canonical, self-contained, machine-checked Lean artifact and paper for
**Factoring Trust: An Exact Representation of Verification**. The result: trust is the complement of verifiability, and given the two
grants the model stands on, that complement FACTORS — verification fails for
exactly three reasons (determination, certifiability, monotonicity), each
failure naming the trust owed, whom you must trust and what the repair costs,
with the "exactly" carried by a machine-checked biconditional, the
characterization.

This repository is the CANONICAL home of that contribution — a stand-alone
result, independent of any product — built for a reviewer: one small repository
that is exactly the artifact plus the paper.

## The prime directive — MINIMAL REPRESENTATION, not preservation
The mathematics is already proven true elsewhere; this repository exists to
present it MINIMALLY, for an elegant, exhaustive, reviewer-legible exposition.
**Optimize on minimality and reviewer clarity alone. Never preserve structure
for its own sake.** The question is always "what is the minimal, most legible
form" — never "what already exists." This is the single most important
instruction here: the default pull is to preserve prior code, and that default
is wrong for this artifact.

## Scope — the flagship
- The structure: one object, trust owed, studied at four ranks. Rank is what
  varies, the claim being held last, and each rank holds fixed what the next
  varies: the foundation (the characterization, its collapse and legs, the
  representation, faithfulness and forcedness), the given (what the
  commitment function and the growth must be: cohesion, with
  Incompressibility, and Erasure; the deployed commitment as the grant's
  form), the maps (the formers and the calculus, the exits, the design,
  reindexing and carrying) and the structures (the log, the evidence record
  and the computable stratum, each contributing only what no lower rank
  gives). Each declaration has a rank, read off its module's path, and each
  flagship a role: theorem, corollary, realization, necessity witness or
  domain reading. The build checks the hierarchy (`#rank_guard`,
  `#rank_check`, `#corollary_check`).
- The one theorem: the characterization, stated once over any verifier
  stratum closed under the operations its proof uses and any growth relation,
  over a commitment function cohesive along it
  (`Factoring.characterization_cohesive`, with its snapshot leg
  `Factoring.snapshot`); over a commitment, the deployed verifier's object,
  it is `Factoring.characterization`, and the oracle
  (`Log.characterization_oracle`) and computable
  (`Effective.characterization`) strata are its instances. The polynomial
  stratum is future work, and the model says so
  (`Core/Foundation/Model.lean`).
- Corollaries: EON and EALM, as specializations of the one theorem at the log
  (`Log.eon_trilemma_impossibility`, `Log.endurance_iff_monotone`); the eight
  settings of the representation theorem (`Factoring.non_crossing`), each line
  carrying only its own premises, at which the commitment function is no
  fourth parameter (`Factoring.verdictAt_commitment_invariant`);
  faithfulness, two claims receiving the same verdicts at a fully admissible
  instance exactly when they have the same profile
  (`Factoring.verdicts_iff_profile`); completeness
  as the image of the representation, the verdict vectors at fully
  admissible instances being exactly the local vectors
  (`Effective.Profiles.completeness`, with each vector the live pattern of
  the claim's profile, `Factoring.verdictVector_eq_live`,
  `Factoring.profileOf`); and the cube's
  three directions, one per condition (`Factoring.determination_face`,
  `Factoring.stratum_face`, `Factoring.growth_face`), where CAP and EON are
  read at determination and at growth.
- Trust owed: a claim that fails a condition owes one party for it, a
  witness, a voucher or a watcher (`Factoring.Owes`); the duality is exact —
  verifying at a setting is the absence of such owed trust
  (`Factoring.verdictAt_iff_nothing_owed`), each party owed exactly where its
  own single-condition setting fails (`Factoring.owes_iff_only_fails`), and
  verifying at a setting is verifying at each of its live single-condition
  settings (`Factoring.verdictAt_iff_each_only`), a case of locality, general
  over any relation between limitations and claims (`Factoring.Local`,
  `Factoring.verdictAt_local`), read on one claim's eight verdicts as the
  local vectors, which are exactly the eight live patterns
  (`Factoring.localVector_iff`), every claim's verdicts being one at a fully
  admissible instance (`Factoring.verdictVector_eq_live`) and every live
  pattern some claim's at the computable stratum
  (`Effective.Profiles.completeness`, `Effective.Profiles.verdicts_complete`),
  with each parameter moving a
  verdict (`Effective.Profiles.each_parameter_moves`). The failure relation has
  Boolean rank three (`Factoring.three_cover`, `Factoring.no_two_cover`,
  `Factoring.three_cover_unique`). The design that records every recordable
  fact is least in trust owed (`Factoring.record_all_least_owed`).
- The laws: fourteen, each registered at its rank by the declarations that
  state it, with what it is a corollary of where it is one
  (`Checks/Laws.lean`), and what each rests on pinned in the build.
- The monimic calculus: the calculated typing over a host
  (`Core/Maps/Calculus.lean`), built from atoms by ∧, ∨, ¬ and ◆, sound as
  the conditions' stability iterated (`Factoring.Term.sound`) and forced:
  each rule is the best sound one and the typing the least sound
  compositional typing (`Effective.Language.typing_least`), each former's
  law being exact as its image at the computable stratum
  (`Effective/Profiles.lean`). At the log's fold host (`Log/Calculus.lean`)
  its atoms earn certifiability by being written in the stratum's language
  — at the computable stratum a deep-embedded one, and a complete one at
  which every claim is typed exactly (`Effective/Language.lean`). Its own
  incompleteness is
  `Log.Calculus.no_exact_profile_rule`, at any stratum (`Factoring.no_exact_rule`
  is the Composition law's general form, over certifiability from the
  record alone); and the boundary theorem characterizes the window queries
  checkable by recombination (`Log.BoundaryIff.boundary_iff`), which are
  exactly the summaries of its fold atoms (`Log.BoundaryIff.foldQuery_scheme`
  with `Log.BoundaryIff.necessity`).
- The evidence record (`Evidence`): the general results read for what a
  finite set of artifacts stands on, the claim that a part is closed over an
  evidence record growing by inclusion. Only determination varies there: a
  part's provenance is a claim its content does not fix, so it owes a
  witness, and the grades are the stages of discharging that witness
  (anonymous, attested, closed, and given for a declared seed; the Lean
  keeps `vouched` for attested). Its law is Grounding: the seeds are
  the least the open surface can be (`Evidence.seeds_least`), and a finite
  set of artifacts, given by its roots, stands on its seeds
  (`Evidence.StandsOnSeeds`) at an evidence record when every part it stands
  on is closed there or a declared seed, and meets the provenance threshold
  when every such non-seed part is established; an artifact is the one-root
  case. Some evidence brings a set of roots there exactly under
  `Evidence.attainable_iff`'s conditions. Standing endures along the
  evidence record (`Evidence.standsOnSeeds_enduring`), and the closure
  theorem is the coupling corollary: the closing check couples standing to
  endurance (`Evidence.standsOnSeeds_verifiable`), that check is forced
  (`Effective.Language.owesNothing_forced`), and who stands and whether the
  claim endures are independent (`Evidence.Endures.endures_not_closed`). The
  provenance threshold and the distance stand first among the named
  thresholds; the
  threshold is not forced, and it is characterized by the party relied on
  (`Evidence.provenanceThreshold_iff_reliedOn_determined`). Admission reads
  the same closure by how each step was admitted: a list of roots is
  bounded when every part is a declared seed or a step offered as entailed,
  and defeasible when some part is a presumption kept only while unrefuted —
  exclusive classes (`Evidence.not_bounded_and_defeasible`) that cover every
  list past the provenance threshold
  (`Evidence.bounded_or_defeasible_of_provenanceThreshold`), where an
  admitted refutation of any part strikes the presumptions beneath it or
  contradicts a bounded part (`Evidence.strikes_or_contradicts`). The
  identifiable faults — circular, shadowed, equivocal, unentailed, inflated
  and accommodated — are fault checks, each an ∃ over the same closure
  exhibiting its failing part, with a fault-free core for the per-part ones
  among them (`Evidence.core`, `Evidence.core_faultFree`).
- The domains: equivocation over the log, two views of one history, which
  the paper's identity instance reads at a chain of key events
  (`Log/Equivocation.lean`); the Certificate-Transparency-style
  consistency claim (`Log/Consistency.lean`); and, over the evidence record,
  a deliberately light surety instance (`Evidence/SuretyLite.lean`; the
  surety instance is not fully exposited, its empirical treatment is a
  follow-up paper, cited not included), the paper's own grades
  (`Evidence/Grades.lean`, with `Evidence/SelfInstance.lean` originally
  generated from the legacy CSF draft's claim markers and retained as a
  placeholder to regenerate for the final Papers 1--3 claim audit, or prune if
  superseded, once Paper 3 is complete), one
  closure traced admission by admission (`Evidence/Trace.lean`), and parts
  whose payloads are terms of the log's calculus (`Evidence/Endures.lean`;
  the release instance, at the computable stratum, in `Effective/Release.lean`).
- The two grants: the deployed commitment function is cohesive along the
  reach (`Factoring.Cohesive`), binding at equality
  (`Factoring.cohesive_discrete_iff_binding`) and at the log
  (`Factoring.prefix_cohesive_iff_binding`); and the verifier that runs is
  the verifier specified. Admissibility is the grant and the verifier
  running (`Factoring.premises_iff`). The deployed object, a commitment with
  an exact extension check, supplies the grant, and at a transitive growth,
  as at a log, is exactly what it asks (`Factoring.deployed_instance`);
  collision extraction relates its check to computational binding
  (`Factoring.collision_extraction_reduction`,
  `Factoring.enduring_sound_or_distinguishable_collision`). Without binding,
  verification is at the pullback along the commitment function
  (`Factoring.verifiable_iff_pullback`). Where a grant is unmechanized, the
  paper states it as prose and says so.

NOT in this artifact — cited, never vendored, to keep the reviewer's trusted base
minimal: the full surety/build model, the deployment (eml) bridge, and the
companion engine. The paper reports the engine's scale run of the bounded
construction in one paragraph, cited as a companion artifact, measured rather
than proved; everything else those artifacts do is follow-up work.

## Structure
A single self-contained Lean workspace, one object studied at four ranks; the
reading order is `Checks.lean`'s front matter, and each library's root module
maps its modules by rank.
- `Core.lean`, `Core/` — the first three ranks, no Mathlib, over any record,
  context, growth relation and stratum:
  - `Core/Foundation/` (rank 0, the predicate): the model, the three
    conditions and the characterization, with the collapse and its legs
    (`Model.lean`, `Characterization.lean`), and trust owed with the
    representation theorem, its commitment invariance, duality, locality,
    local vectors, faithfulness, rank three and faces
    (`Representation.lean`). It is the headline's core path.
  - `Core/Given/` (rank 1, the parameters): why the model is what it is,
    opening with the component table in `Signature.lean`; cohesion with
    Incompressibility (`Cohesion.lean`); the deployed commitment
    (`Deployed.lean`); and Erasure (`Erasure.lean`).
  - `Core/Maps/` (rank 2, transport): the formers (`Formers.lean`), the
    exits with once, as-of and Refutation (`Exits.lean`), the calculus
    (`Calculus.lean`), the design with Least owed and its reduction
    (`Design.lean`, `DesignReduction.lean`), reindexing with Conservation
    (`Reindex.lean`) and the lift (`Image.lean`).
  - Each rank closes with its running example, the log, in a module named
    `AtTheLog`.
- `Log.lean`, `Log/` — rank 3, no Mathlib: the log. On the verdict side the
  lower ranks read at the oracle stratum (`Log/ListModel.lean`), the log's
  fold host (`Log/Calculus.lean`) and two views of one history
  (`Log/Equivocation.lean`); on the certificate side, a second measure,
  certificate size, that trust owed does not record: folds over indexed
  entries (`Log/Indexed.lean`), the window schemes (`Log/Window.lean`,
  `Log/WindowScheme.lean`), the boundary theorem (`Log/Boundary.lean`, as a
  characterization in `Log/BoundaryIff.lean`), the compact range, the
  consistency claim, and bounded width.
- `Evidence.lean`, `Evidence/` — rank 3, no Mathlib: the evidence record,
  what an artifact stands on, admission, and its domains.
- `Effective.lean`, `Effective/` — rank 3, the one library that imports
  Mathlib: the computable stratum.
- `Checks.lean`, `Checks/` — the front matter (reading order, names, laws)
  and every flagship pinned by its statement and its axiom footprint; it
  imports every library, so it is a library of its own. Its gates:
  `Checks/AxiomScan.lean` (`#axiom_scan`, `#flagship`),
  `Checks/Laws.lean` (the law registry, `#rests_on`, `#rank_check` and
  `#corollary_check`), `Checks/Tags.lean` (every declaration's rank and every
  flagship's role, `#rank_guard` and `#tag_scan`), `Checks/Hypotheses.lean`
  (every flagship hypothesis classified, `#hypothesis_scan`),
  `Checks/Roots.lean` (the Mathlib-free libraries), `Checks/ListsOnly.lean`
  (the list model stays at the log), `Checks/Directions.lean` (which way the
  proofs run) and `Checks/CorePath.lean` (`#core_path_guard`: the headline
  rests on `Core/Foundation/` and on nothing higher).
- `docs/paper-1/` — Paper 1 (LaTeX `lmcs.cls`, from `docs/paper-1/main.tex`,
  with TikZ figures in `docs/paper-1/figs/` and `docs/paper-1/Makefile`; the
  earlier CSF 2027 Quarto draft is preserved on tag `csf-2027-submission`).
- `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` — the build;
  `lean.nix` and `shell.nix` — the Lean shell and the paper's shell.

## Toolchain, build, acceptance
Lean `leanprover/lean4:v4.29.1` (pinned in `lean-toolchain`); build with
`lake build` (`nix-shell lean.nix --run "lake build"`). Acceptance bar for any
change: `lake build` clean with zero warnings. `Entry` and `Context` are
parameters, so the development declares no axiom of its own, and
`Checks.lean` enforces that inside the build: it pins each flagship's
statement and axiom footprint (`#flagship`), scans every project
declaration's own axiom footprint (Lean's own three at most, never
`sorryAx`), and fails on any axiom declaration in a project module. The
build also fails when `Core`, `Log` or `Evidence` reaches Mathlib, when a
general `Core` module uses the list model, when a law's pinned dependencies
move, when a direction the development claims is reversed, or when the
headline's import closure is no longer `Core/Foundation/`
(`#core_path_guard`), when a declaration uses one of a higher rank
(`#rank_guard`), when a law rests on a higher rank (`#rank_check`) or a
registered corollary is not a one-line reading of what it names
(`#corollary_check`), when a flagship carries a hypothesis the registry has
not classified (`Checks/Hypotheses.lean`'s `#hypothesis_scan`), or when a
project declaration is `opaque`, `unsafe`, `@[extern]` or
`@[implemented_by]` (`#trust_escape_scan`). A change that adds a flagship
adds its pin and its role there. Paper 1 builds cleanly with
`nix-shell --run "make -C docs/paper-1"` (and `arxiv-bundle` for standalone
arXiv upload) with zero LaTeX or BibTeX warnings.

## Names
"The characterization" is the theorem (`Factoring.characterization_cohesive`,
over a commitment `Factoring.characterization`); "Factoring Trust" is the
work. A claim is *enduring* when it verifies for good: its verification
endures (`Factoring.EnduringSound`); the three *legs* are the necessity
direction of the characterization, one per condition. The paper's *trust owed*
is the complement of the Lean `Factoring.Profile`, the conditions met; the
eight-setting theorem is *the representation theorem*
(`Factoring.non_crossing`). In the Lean, `Factoring.Certifiable` is
certifiable from the record, which at a closed stratum is determination
together with certifiability given the context, and
`Factoring.CertifiableGiven` is the paper's bare certifiable. Claims over a
record carry no coined name; the enduring claims are the geometric fragment
over the topology of growth, credited to the home literature. The *monimic
calculus* is the calculated typing over a host (`Factoring.Term`) at the log's
fold host (`Log.Calculus.foldHost`): its atoms, the type each reads off its
form, and the typing's soundness, forcedness, optimality at ◆ and
incompleteness. The
evidence record (`Evidence`) is an instance of the general results, not a
calculus. A declaration's *rank* is its module's: the foundation
(`Core/Foundation`), the given (`Core/Given`), the maps (`Core/Maps`) or the
structures (`Log`, `Evidence`, `Effective`). A finite set of artifacts, given
by its roots, *stands on its seeds* (`Evidence.StandsOnSeeds`) when its open
surface holds nothing but seeds, and meets *the provenance threshold*
(`Evidence.ProvenanceThreshold`) when every non-seed part it stands on is
established; an artifact is the one-root case, and *everything the set stands
on* names `Evidence.parts`. The paper says *attestation*, *attested* and
*attester* where the Lean says `vouch`, `vouched` and the policy's voucher
(`Evidence.Item.vouch`, `Evidence.Bucket.vouched`,
`Evidence.Policy.admittedVoucher`); the Lean names stay because *voucher* also
names the party owed when certifiability fails. The *surety ceiling* is the
trust owed at the seeds at the build domain (the follow-up paper). The full
list, one entry per word the paper uses with the Lean it names, is the Names
section of `Checks.lean`.
