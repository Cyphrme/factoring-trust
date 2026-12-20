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
| **Paper 1 (Immediate)** | **Factoring Trust: Characterization and Representation of Enduring Verification.** The model, grants/cohesion, characterization ($D \cap C \cap M$), representation theorem, uniqueness & completeness, three faces (CAP / Rice / EON) & parties (witness / voucher / watcher), and **one** deeply worked formal system instance. | `Core/Foundation/`, `Core/Given/`, selected `Core/Maps/` (exits, design/least-owed), `Effective/Profiles.lean`, one worked domain (`Log/Equivocation.lean` or `Log/ListModel.lean`) | `_01-introduction.qmd` through `_05-repair.qmd`, `_A-foundation.qmd` (de-compressed & restructured) | arXiv (`cs.LO` / `cs.CR`) + single-blind journal (LMCS, JAR, or JCS); optional ITP/CPP for mechanization |
| **Paper 2** | **The Monimic Calculus & Polylogarithmic Proofs for Eusynoptic Log Queries.** The log fold host, typed calculus (soundness, forcedness, optimality, incompleteness), bounded-summary (*eusynoptic*) queries, polylogarithmic window schemes, exact boundary characterization, and companion-engine measurements. | `Core/Maps/Calculus.lean`, `Log/` (`Calculus`, `Indexed`, `Window*`, `Boundary*`, `Consistency`), `Effective/Language.lean` | `_06-log.qmd`, `_07-calculus.qmd`, `_C-calculus.qmd`, `_D-certificates.qmd` | Security/systems conference (CCS, IEEE S&P, CSF, NDSS) or journal |
| **Paper 3** | **Groundable & Defeasible Provenance Closures.** Evidence records, grounding, provenance threshold, bounded vs. defeasible admission, fault-free core, and full build/supply-chain (surety) application. | `Evidence/`, `Effective/Release.lean` + follow-up surety/build formalization | `_08-evidence.qmd`, `_E-evidence.qmd` | Supply-chain / software security / verification venue |

---

## 3. Terminology & Coinage Policy

Intentional coinages are **kept, not apologized for**, because existing field terms do not carry their exact mathematical weight. What failed at CSF was not coining terms per se, but introducing *all* of them simultaneously inside 12 hyper-compressed pages without room to motivate them.

- **Budget per paper:** Introduce only the coinages that do active structural work in *that* paper, defining each cleanly at first use with a concise explanation of why standard terms are imprecise.
- **`eusynoptic`** defers cleanly to **Paper 2** (it belongs strictly to bounded-summary folds and window proofs).
- **`monimograph`** (open decision for Paper 1 vs. Paper 2):
  - *Include in Paper 1* if Paper 1 includes Erasure (`Core/Given/Erasure.lean`) and frames the erasure-free growth structure as the canonical object of the running example.
  - *Defer to Paper 2* if Paper 1 stays strictly on abstract growth + a standard log example and introduces the monimic calculus and monimographs together in Paper 2.
- Broader philosophical/disciplinary coinages (*dedomenics*, *apodictics*, etc.) remain exclusively in the books.

---

## 4. Paper 1: Mandatory Revisions Before Release

Paper 1 is the urgent deliverable: getting a clean, authoritative, readable Paper 1 onto arXiv and into single-blind journal review unblocks everything downstream.

Before publishing Paper 1 (even as an arXiv preprint), execute these six concrete changes:

1. **De-compress into a breathing single-column layout (~20–30 pages).**
   Rewrite prose sequentially for a human reader. Strip the obligation-tightening scar tissue (nested caveats, overloaded appositive chains) that made the 12-page draft exhausting.
2. **Remove inline audit tags from body prose.**
   Strip `\claim{...}` and `[\mathsf{D}n]` superscripts from the main text. Keep the full claim-to-Lean traceability table in `reviewers-guide.md` and/or a clean appendix table so the paper reads like mathematics rather than a machine-generated compliance report.
3. **Answer Review C's "so what?" in Sections 1–2.**
   - State operationally what the factoring *forbids*: no stronger checker cures a Determination failure; no larger log cures a Monotonicity failure; every repair must match the failed axis or explicitly accept the corresponding trusted party.
   - Draw the exact scope boundary early: state plainly what unbounded certificates, zero error, and non-interactivity assume, what still holds under computational binding (collision extraction), and what is left for bounded-error/PPT work.
4. **Move the 8-combination concrete table into the main text.**
   Walk through all 8 profiles on one concrete, intuitive running domain (e.g., a build/transparency log), demonstrating explicitly how relaxing a single parameter flips a verdict.
5. **Replace the multi-system tour with one deeply worked formal instance.**
   Drop the brief interpretive sketches of Nix, Bitcoin, zkVMs, and Federal Rules of Evidence from Paper 1. Instead, work **one** real system (e.g., transparency-log equivocation & gossip, or a concrete log-backed build claim) end-to-end as a direct theorem instance, explicitly distinguishing *formal instances* from *interpretive readings*.
6. **Direct human prose voice + factual, concise AI disclosure.**
   Edit the prose in a direct, clear, unstilted human voice. Keep the Lean 4 artifact's zero-custom-axiom, machine-checked verification front and center as the credibility anchor, with a concise factual AI acknowledgment appropriate to the target venue.

---

## 5. Next Steps & Open Decisions

### Open Decisions to Settle Before Drafting Paper 1
- [ ] **Target journal for Paper 1:** Choose primary target (recommended: *LMCS* — diamond open access, arXiv-native, single-blind, strong logic/CS prestige; alternatives: *JAR* or *JCS*).
- [ ] **arXiv endorsement:** Confirm endorser for `cs.LO` / `cs.CR` (e.g., via colleague) so the preprint can go live immediately upon draft completion.
- [ ] **Placement of `monimograph`:** Decide whether Erasure + `monimograph` debut in Paper 1 or move together with the monimic calculus to Paper 2.
- [ ] **Anchor worked example for Paper 1:** Pick the single formal system instance to develop in full (strongest candidates: transparency-log equivocation/gossip via `Log/Equivocation.lean`, or build-log claims via `Log/ListModel.lean` + `Effective/Profiles.lean`).
- [ ] **Repository layout for the split:** Decide whether Paper 1 replaces `docs/paper/` on a new branch (preserving the CSF submission tag as-is) or lives under `docs/paper-1/` alongside the archived CSF snapshot.

### Minimal Execution Sequence for Paper 1
1. Tag/archive the CSF 2027 submission state (keep `practical-apodictics`'s submodule pin unbroken).
2. Lock Paper 1's outline (section-by-section map, theorem list, single worked example, coinage list).
3. Strip inline claim superscripts from Paper 1's Quarto pipeline (keeping `reviewers-guide.md` generation intact).
4. Draft/de-compress Sections 1–2 (Introduction, concrete running example, scope & "so what?") first and sanity-check readability with a fresh reader before rewriting the remaining sections.
5. De-compress the remaining sections (model, characterization, representation + 8-case table, faces/exits, worked formal instance, related work).
6. Post Paper 1 to arXiv, make the repository public, and submit to the chosen single-blind journal.
