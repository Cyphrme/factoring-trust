# Publication Plan: Post-CSF Strategy & Three-Paper Split

Status: **Agreed plan (2026-12-19)** — Paper 1 is the immediate priority.

## 1. Diagnosis of the CSF 2027 Reviews

The CSF 2027 submission (`reviews`) received two Rejects and one Shepherding Needed (reviewer expertise: `2, 1, 2` — *Some* / *No familiarity*). Crucially, **no reviewer found a mathematical error**; Reviews B and C both recognized the precision of the characterization and the Lean 4 mechanization.

What sank the paper was unanimous: **all three reviewers rated Editorial Quality `1 / Below par`**. Four concrete causes drove that outcome:

1. **Monograph compressed into 12 two-column pages.** Cramming the foundation, representation, monimic calculus, polylogarithmic window proofs, artifact provenance, 14 ranked laws, and six system sketches into 12 pages forced extreme sentence density, heavy qualification chains, and high simultaneous terminology load.
2. **First-impression failure (Review A).** Hyper-compressed abstract prose, inline grey audit superscripts (`\claim{...}`, `[\mathsf{D}n]`), and a blanket AI acknowledgment ("used in every section") triggered a knee-jerk dismissal on a rapid conference skim.
3. **Unanswered "so what?" and scope questions (Review C, echoed by B).** These critiques are substantive and will recur with *any* serious technical reader (arXiv, journal, or book):
   - What *new operational insight* does the representation theorem give beyond the independence of $D, C, M$?
   - Which model assumptions (unbounded certificates, zero error, non-interactivity, abstract strata) do real work, and where does the framework genuinely apply vs. merely analogize?
   - The abstract needs to be grounded early in concrete examples — specifically bringing the 8-combination table into the main text and working **one** real system end-to-end as a formal instance rather than sketching six systems lightly.
4. **Venue mismatch and double-blind bottleneck.** CSF is a tight-page security-protocol conference; double-blind submission rules blocked public repository release and open development while waiting on a poor-fit review cycle.

---

## 2. Strategic Decision

1. **Drop double-blind conference embargoes for the foundational core.** Formal peer review is compatible with open development when targeting **arXiv + single-blind, page-limit-free archival journals** (e.g., *Logical Methods in Computer Science* [LMCS], *Journal of Automated Reasoning* [JAR], *Journal of Computer Security* [JCS]). Review runs passively in the background while the repository, preprint, and downstream engineering proceed openly.
2. **Split the monolith into three focused papers**, each matched to its natural audience and given room to breathe.
3. **Maintain a strict firebreak between the technical papers and the books** (*Principia Dedomenica* / *Practical Apodictics*). The technical papers establish the mathematics cleanly and with restraint; the books build the broader epistemology, exposition, and ethics *on top of* the published technical work rather than substituting for it.

### The Three-Paper Partition

| Paper | Focus & Contribution | Lean Libraries | Existing Paper Sources | Target Venues |
| :--- | :--- | :--- | :--- | :--- |
| **Paper 1 (Immediate)** | **Factoring Trust: An Exact Representation of Verification.** The complete semantic theory: model, grants/cohesion & collision extraction, characterization ($D \cap C \cap M$), representation theorem (faithfulness, uniqueness, Boolean rank 3, locality, commitment invariance), computable completeness (all 8 vertices at $\Delta^0_1$), Erasure (*monimograph*), structural transport (Exits/Refutation, Design/Least owed, Reindex/Conservation), three faces (CAP / Rice / EON) & parties (witness / voucher / watcher), classical coincidences ($H(\varphi \mid x)=0$ / noninterference, Kleene normal form, Scott-openness), and **one** deeply worked formal system instance: **Certificate/Key Transparency Logs (Equivocation, Gossip & Revocation)**. | `Core/Foundation/`, `Core/Given/`, `Core/Maps/` (`Exits`, `Design`, `DesignReduction`, `Reindex`), `Effective/Profiles.lean`, `Log/Equivocation.lean`, `Log/ListModel.lean` | `_01-introduction.qmd` through `_05-repair.qmd`, `_A-foundation.qmd` (de-compressed & restructured) | **Primary:** arXiv (`cs.LO`, cross-listed `cs.CR`, `cs.DC`) + **LMCS** (diamond OA, single-blind, `lmcs.cls`, soft cap 50 pp). **Backups:** JAR, JCS |
| **Paper 2** | **The Monimic Calculus & Polylogarithmic Proofs for Eusynoptic Log Queries.** The log fold host, typed calculus (soundness, forcedness, optimality, incompleteness), bounded-summary (*eusynoptic*) queries, polylogarithmic window schemes, exact boundary characterization, and companion-engine measurements. | `Core/Maps/Calculus.lean`, `Log/` (`Calculus`, `Indexed`, `Window*`, `Boundary*`, `Consistency`), `Effective/Language.lean` | `_06-log.qmd`, `_07-calculus.qmd`, `_C-calculus.qmd`, `_D-certificates.qmd` | Security/systems conference (CCS, IEEE S&P, CSF, NDSS) or journal |
| **Paper 3** | **Groundable & Defeasible Provenance Closures.** Evidence records, grounding, provenance threshold, bounded vs. defeasible admission, fault-free core, and full build/supply-chain (surety) application. | `Evidence/`, `Effective/Release.lean` + follow-up surety/build formalization | `_08-evidence.qmd`, `_E-evidence.qmd` | Supply-chain / software security / verification venue |

---

## 3. Terminology & Coinage Policy

Intentional coinages are **kept, not apologized for**, because existing field terms do not carry their exact mathematical weight. What failed at CSF was not coining terms per se, but introducing *all* of them simultaneously inside 12 hyper-compressed pages without room to motivate them.

- **Budget per paper:** Introduce only the coinages that do active structural work in *that* paper, defining each cleanly at first use with a concise explanation of why standard terms are imprecise.
- **`monimograph` (locked into Paper 1):** Earned by mathematical symmetry in Rank 1 (`Core/Given/`). Exact verdicts force two dual parameter constraints: cohesion/binding on $\kappa$ (*Incompressibility*) and erasure-freedom on $\sqsubseteq$ (*Erasure*, `presence_endures_iff_erases_nothing`). *Monimograph* names the exact class of erasure-free growth structures — covering append-only logs, grow-only sets/CRDTs, CALM's inflationary stores, and write-once storage under one theorem.
- **`eusynoptic` (locked into Paper 2):** Belongs strictly to bounded-summary folds and the boundary characterization for polylogarithmic window proofs.
- Broader philosophical/disciplinary coinages (*dedomenics*, *apodictics*, etc.) remain exclusively in the books.

### Decided Scope Boundary for Paper 1 (2026-12-19)

- **IN:**
  - **Rank 0 (`Core/Foundation/`):** Model, characterization, pullback without binding, representation, duality (`Owes`), locality, faithfulness, forcedness, Boolean rank 3, three faces (CAP / Rice / EON) & parties.
  - **Rank 1 (`Core/Given/`):** Component table (`Signature`), Cohesion & Incompressibility, Deployed commitment & collision extraction (bridges to computational hash binding), Erasure & *monimograph*.
  - **Rank 2 (structural transport only):** `Exits` (two exits, `◆` reflector, `asOf` / Refutation), `Design` + `DesignReduction` (Least owed), `Reindex` (Conservation — appendix candidate if length grows).
  - **Rank 3:** `Effective/Profiles.lean` (computable completeness, all 8 vertices at $\Delta^0_1$, `each_parameter_moves`) + **Anchor worked example (locked):** **Certificate/Key Transparency Logs (Equivocation, Gossip & Revocation)** via `Core/Foundation/AtTheLog.lean`, `Core/Given/AtTheLog.lean`, `Log/ListModel.lean`, and `Log/Equivocation.lean` (`oneView_agreement_no_scheme`, `no_enduring_scheme_for_view_consistency`, `agreement_snapshot`, `divergence_enduring`, `divergence_monotone_needs_downLinear`, plus *Refutation* for append-only revocation).
  - **Classical coincidences (stated as crisp corollaries/identifications, letting readers draw the wider implications themselves):** Determination $\leftrightarrow$ noninterference / zero conditional entropy $H(\varphi \mid x) = 0$ (under full support); Certifiability $\leftrightarrow$ Kleene's certificate form ($\Sigma^0_1$ / $\Delta^0_1$); Monotonicity $\leftrightarrow$ Scott-open / upward-closed sets under growth.
- **OUT:**
  - **Paper 2:** `Formers`, `Calculus`, `Image`, `Log/Calculus`, `Log/Fold`, `Log/Indexed`, `Log/Window*`, `Log/Boundary*`, `Log/Consistency`, `Log/Width`, `Effective/Language` (everything syntactic, compositional, or certificate-size-related).
  - **Paper 3:** `Evidence/`, `Effective/Release.lean` (provenance closures, grounding, defeasible admission, fault-free core, surety/build).
  - **Cut / Books:** Standalone "14 laws" meta-registry section (state Paper 1's own laws inline where proved) and rapid-fire informal sketches of Nix, Bitcoin, zkVMs, and Federal Rules of Evidence.

---

## 4. Paper 1: Mandatory Revisions Before Release

Paper 1 is the urgent deliverable: getting a clean, authoritative, readable Paper 1 onto arXiv and into single-blind journal review unblocks everything downstream.

Before publishing Paper 1 (even as an arXiv preprint), execute these six concrete changes:

1. **De-compress into a breathing single-column layout (~20–30 pages).**
   Rewrite prose sequentially for a human reader. Strip the obligation-tightening scar tissue (nested caveats, overloaded appositive chains) that made the 12-page draft exhausting.
2. **Remove inline audit tags from body prose.**
   Strip `\claim{...}` and `[\mathsf{D}n]` superscripts from the main text. Keep the full claim-to-Lean traceability table in `reviewers-guide.md` and/or a clean appendix table so the paper reads like mathematics rather than a machine-generated compliance report.
3. **Answer Review C's "so what?" and defeat the "three knobs in, three bits out" objection in Sections 1–2.**
   - Foreground the four mathematical teeth that defeat tautology skepticism: (i) **no fourth knob** ($\kappa$ is invariant once admissible and oracle exactness forces cohesion); (ii) **no cross-terms or collapse** (exact locality `verdictAt_iff_each_only`, irreducibility `no_two_cover`, uniqueness `three_cover_unique` / `verdictAt_forced`); (iii) **non-trivial surjectivity** (all 8 vertices realized at $\Delta^0_1$ on one concrete monimograph); (iv) **provable coincidences with classical invariants** (noninterference / $H(\varphi \mid x)=0$, Kleene normal form, Scott-openness).
   - State operationally what the factoring *forbids*: no stronger checker cures a Determination failure; no larger log cures a Monotonicity failure; every repair must match the failed axis or explicitly accept the corresponding trusted party.
   - Draw the exact scope boundary early: state plainly what unbounded certificates, zero error, and non-interactivity assume, where computational binding enters via collision extraction (`Deployed.lean`), and what is left for bounded-error/PPT work.
   - Tone discipline for LMCS: prove the links and let the reader draw the wider disciplinary implications themselves; avoid rhetorical overclaiming in prose.
4. **Move the 8-combination concrete table into the main text.**
   Walk through all 8 profiles on one concrete, intuitive running domain (e.g., a build/transparency log), demonstrating explicitly how relaxing a single parameter flips a verdict.
5. **Replace the multi-system tour with one deeply worked formal instance.**
   Drop the brief interpretive sketches of Nix, Bitcoin, zkVMs, and Federal Rules of Evidence from Paper 1. Instead, work **one** real system (e.g., transparency-log equivocation & gossip, or a concrete log-backed build claim) end-to-end as a direct theorem instance, explicitly distinguishing *formal instances* from *interpretive readings*.
6. **Direct human prose voice + factual, concise AI disclosure.**
   Edit the prose in a direct, clear, unstilted human voice. Keep the Lean 4 artifact's zero-custom-axiom, machine-checked verification front and center as the credibility anchor, with a concise factual AI acknowledgment appropriate to the target venue.

---

## 5. Next Steps & Open Decisions

### Decisions Locked & Open Before Drafting Paper 1
- [x] **Title:** Keep *Factoring Trust: An Exact Representation of Verification*.
- [x] **Target journal for Paper 1:** **LMCS** (*Logical Methods in Computer Science*) — diamond open access, arXiv-native (`cs.LO`, cross-listed `cs.CR` / `cs.DC`), single-blind, `lmcs.cls` single-column, soft cap 50 pp. Backups: JAR, JCS.
- [x] **Scope & `monimograph` placement:** Locked to Ranks 0 + 1 + structural Rank 2 (`Exits`, `Design`, `Reindex`) + `Effective/Profiles.lean` + one worked formal system. `monimograph` debuts in Paper 1 via Erasure; `eusynoptic` and all syntax/calculus/certificate-size results move to Paper 2; `Evidence/` moves to Paper 3.
- [x] **Anchor worked example for Paper 1:** **Certificate/Key Transparency Logs (Equivocation, Gossip & Revocation)** — unified running thread from §1 through the 8-case cube (`Effective/Profiles.lean`) and culminating formal case study (`Log/Equivocation.lean`, including the non-obvious `DownLinear` necessity witness, plus *Refutation* for append-only revocation). Zero unmechanized steps.
- [x] **Formatting & build pipeline (`lmcs.cls`):** **Native LaTeX (`lmcs.cls`)** — no Quarto/Pandoc filter stack for Paper 1. Follows LMCS's strict arXiv-source rules (`lmcs.cls` built on `amsart`, abstract before `\maketitle`, no font-override packages, built-in `thm`/`defi`/`prop`/`cor`/`lem`/`exa`/`rem` environments, BibTeX with `alphaurl` + DOIs, zero internal `<!-- obl:... -->` comments or inline audit superscripts). Reuses existing TikZ figures (`fig-venn.tex`, `fig-cube.tex`) and `references.bib`.
- [x] **Repository layout:** Keep the **Lean 4 workspace unified** (all three papers cite one canonical verified library). Tag the CSF 2027 commit (`csf-2027-submission`), author Paper 1 as a self-contained arXiv-ready LaTeX directory in **`docs/paper-1/`** (Papers 2 and 3 later in `docs/paper-2/`, `docs/paper-3/`), and remove legacy `docs/paper/` plus untracked scratch (`reviews`, `things`) before going public.
- [x] **Lean 4 scope:** **No new Lean proof work required for Paper 1.** Every theorem in Paper 1's scope (`Core/Foundation/`, `Core/Given/`, `Core/Maps/{Exits,Design,DesignReduction,Reindex}`, `Effective/Profiles.lean`, `Log/ListModel.lean`, `Log/Equivocation.lean`) is already mechanized and axiom-checked. Paper 1 is pure mathematical exposition plus a clean Lean cross-reference table.
- [ ] **arXiv endorsement & LMCS Handling Editor (post-draft outreach):** Neither co-author currently holds `cs.LO` endorsement privileges. Once Paper 1's PDF and Lean 4 repo are polished, conduct targeted outreach to one active Lean/logic/formal-methods researcher for `cs.LO` endorsement, and select a matching LMCS Handling Editor from the editorial board.

### Minimal Execution Sequence for Paper 1
1. Tag the CSF 2027 submission commit (`csf-2027-submission`) so git history and `practical-apodictics`'s submodule pin stay cleanly labeled.
2. Scaffold `docs/paper-1/` with official `lmcs.cls`, `alphaurl.bst`, `references.bib`, and migrated TikZ figures; verify clean `pdflatex` + `bibtex` compilation with zero overfull hboxes.
3. Lock Paper 1's section-by-section blueprint (theorem map, 8-case concrete log table, Transparency Log equivocation/revocation case study, single coinage `monimograph`).
4. Draft Sections 1–2 (Introduction, unified transparency-log thread, scope & four mathematical teeth) first and run a fresh-reader clarity check before drafting the remaining sections.
5. Draft remaining sections (model & grants, characterization & cohesion/erasure, representation & 8-case completeness, faces/exits/design, formal transparency-log equivocation case study, related work, concise AI disclosure, Lean cross-reference appendix).
6. Secure `cs.LO` arXiv endorsement via outreach with the finished PDF + Lean repo, clean legacy CSF clutter, open the repository, post to arXiv (`cs.LO`, cross-list `cs.CR` / `cs.DC`), and submit to LMCS with a chosen Handling Editor.
