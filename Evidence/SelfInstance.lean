import Evidence.Grades

/-!
# Evidence.SelfInstance — the three companion manuscripts, graded by their own model

Structured claim-provenance audit covering all three companion manuscripts
in the unified Lean 4 workspace:

* *Factoring Trust: An Exact Representation of Verification* (`p1:*`, 52 entries)
* *Composing Trust: A Claim Calculus, Cross-Log Carrying, and Bounded Certificates* (`p2:*`, 39 entries)
* *Grounding Trust: Provenance Closures and Defeasible Admission* (`p3:*`, 45 entries)

Together, the 136 entries comprise 108 entries covering all 107 numbered
formal environments across the three manuscripts in document order (splitting
*Factoring Trust*'s Proposition 4.7 into its cited conditional-entropy subclaim
and its mechanized computability/topology subclaims) alongside 28 major
unnumbered claim blocks (declared grants, scope boundaries, kernel-checked
traces, explicit prose analyses, falsifiable theses, and external literature
claims). The self-audit verdict itself has no dedicated entry in `claims`,
avoiding circular self-inclusion.

The first two theorems verify by kernel evaluation that every claim's grade
matches `Evidence.classify`'s verdict under `Evidence.Grades`: once admitting
only the Lean build as corroborator (`machineOnly`), and once admitting the
reader's check of prose-to-Lean correspondence and text arguments as well
(`readerAdmitting`). The third theorem, `verdict`, verifies both bucket tallies
and proves that the corpus meets `ProvenanceThreshold` under both policies
while honestly remaining short of `StandsOnSeeds` (because cited external
literature claims remain attested-open on the surface).
-/

namespace Evidence.SelfInstance

open Evidence Evidence.Grades

/-- Audited claim inventory across *Factoring Trust* (`p1:*`),
    *Composing Trust* (`p2:*`), and *Grounding Trust* (`p3:*`):
    stable obligation id and honest `Grade`. -/
def claims : List (String × Grade) := [
  -- ==========================================================================
  -- Paper 1: Factoring Trust (45 numbered envs, 1 split + 6 unnumbered = 52)
  -- ==========================================================================
  ("p1:def:stratum", .given),                  -- Def. 2.1 (Stratum and closure)
  ("p1:def:scheme", .given),                   -- Def. 2.2 (Scheme and verifiability)
  ("p1:def:conditions", .given),               -- Def. 2.3 (D, C, M conditions)
  ("p1:def:cohesive", .given),                 -- Def. 2.4 (Cohesion)
  ("p1:def:deployed", .given),                 -- Def. 2.5 (Deployed commitment & NbhdEq)
  ("p1:prop:ker-nbhd", .mechanized),           -- Prop. 2.6 (Kernel, exact check, binding)
  ("p1:exa:triad", .mechanized),               -- Exa. 2.7 (Binding without antisymmetry)
  ("p1:thm:deployed", .mechanized),            -- Thm. 2.8 (Deployed instance & collision extraction)
  ("p1:rem:merkle-bridge", .vouched),          -- Rem. 2.9 (Merkle reduction bridge; cited)
  ("p1:lem:collapse", .mechanized),            -- Lem. 3.1 (Collapse and three necessity legs)
  ("p1:thm:pullback", .mechanized),            -- Thm. 3.2 (Pullback verification without binding)
  ("p1:cor:write-once", .mechanized),          -- Cor. 3.3 (Identity-commitment specialization)
  ("p1:lem:split-cert", .mechanized),          -- Lem. 3.4 (Splitting record-alone certifiability)
  ("p1:thm:char", .mechanized),                -- Thm. 3.5 (The Characterization)
  ("p1:thm:cohesion", .mechanized),            -- Thm. 3.6 (Cohesion necessity & Incompressibility)
  ("p1:prop:growth-closure", .mechanized),     -- Prop. 3.7 (Closure invariance of growth)
  ("p1:prop:erasure", .mechanized),            -- Prop. 3.8 (Erasure)
  ("p1:def:monimograph", .given),              -- Def. 3.9 (Monimograph)
  ("p1:prop:log-basics", .mechanized),         -- Prop. 3.10 (The append-only log)
  ("p1:def:admissible-owed", .given),          -- Def. 4.1 (Admissible setting & trust owed)
  ("p1:thm:rep", .mechanized),                 -- Thm. 4.2 (Exact Representation Theorem)
  ("p1:cor:rep-structure", .mechanized),       -- Cor. 4.3 (Locality, faithfulness, rank three)
  ("p1:rem:hidden-face", .mechanized),         -- Rem. 4.4 (Hidden-context face collapse)
  ("p1:thm:completeness", .mechanized),        -- Thm. 4.5 (Computable Completeness)
  ("p1:rem:necessity-general", .mechanized),   -- Rem. 4.6 (Structural necessity beyond Bool)
  ("p1:prop:coincidences-entropy", .vouched),  -- Prop. 4.7(1) (Zero conditional entropy; cited)
  ("p1:prop:coincidences-comp-top", .mechanized), -- Prop. 4.7(2)-(3) (Sigma^0_1 & Alexandroff)
  ("p1:thm:faces", .mechanized),               -- Thm. 5.1 (Three impossibility faces)
  ("p1:rem:exits", .mechanized),               -- Rem. 5.2 (Two exits, or trust owed)
  ("p1:def:once", .given),                     -- Def. 5.3 (Monotone reflector once)
  ("p1:prop:once", .mechanized),               -- Prop. 5.4 (Universal property of once)
  ("p1:prop:no-best-repair", .mechanized),     -- Prop. 5.5 (Adjoint asymmetry at Delta^0_1)
  ("p1:thm:refutation", .mechanized),          -- Thm. 5.6 (As-of pinning and Refutation)
  ("p1:rem:nonuniform-pins", .mechanized),     -- Rem. 5.7 (Non-uniformity of pins at Delta^0_1)
  ("p1:def:design", .given),                   -- Def. 5.8 (Design & trust owed under design)
  ("p1:prop:design", .mechanized),             -- Prop. 5.9 (Design reduction & certifiability)
  ("p1:prop:least-owed", .mechanized),         -- Prop. 5.10 (Least Owed)
  ("p1:prop:conservation", .mechanized),       -- Prop. 5.11 (Reindexing & Conservation)
  ("p1:def:views", .given),                    -- Def. 6.1 (View consistency & down-linearity)
  ("p1:lem:prefix-downlinear", .mechanized),   -- Lem. 6.2 (Log prefix down-linearity)
  ("p1:lem:div-monotone", .mechanized),        -- Lem. 6.3 (Monotonicity of disagreement)
  ("p1:thm:equivocation", .mechanized),        -- Thm. 6.4 (Equivocation & consistency)
  ("p1:cor:equivocation-computable", .mechanized), -- Cor. 6.5 (Computable equivocation)
  ("p1:prop:downlinear-necessary", .mechanized), -- Prop. 6.6 (Necessity of down-linearity)
  ("p1:rem:consensus-scope", .reasoned),       -- Rem. 6.7 (Consensus scope & per-principal logs)
  ("p1:rem:logs-scope", .given),               -- Rem. 6.8 (Case-study scope boundaries)
  ("p1:grants", .given),                       -- Grants 1-2, fixed-z decoupling, Table 1 frame
  ("p1:scope-strata", .given),                 -- Unbounded-cert scope & deferred P/NP/PPT strata
  ("p1:prose-corollaries", .reasoned),         -- Kleene/NP analysis, Scott=Alexandroff, Table 4
  ("p1:thesis", .reasoned),                    -- Sec. 7.3 falsifiable scope-adequacy thesis
  ("p1:lit-trust-logs", .vouched),             -- Cited external trust, CT/KT, logic, CRDT lit.
  ("p1:mech-gates", .mechanized),              -- Lean 4 v4.29.1 mechanization & audit gates

  -- ==========================================================================
  -- Paper 2: Composing Trust (29 numbered envs + 10 unnumbered = 39)
  -- ==========================================================================
  ("p2:prop:p1-interface", .mechanized),       -- Prop. 2.1 (Foundational interface)
  ("p2:rem:polarity", .given),                 -- Rem. 2.2 (De Morgan polarity dictionary)
  ("p2:def:host-calc", .given),                -- Def. 3.1 (Host, terms, calculated typing)
  ("p2:prop:connectives-asym", .mechanized),   -- Prop. 3.2 (Disjunction closure & neg asymmetry)
  ("p2:thm:calc-sound", .mechanized),          -- Thm. 3.3 (Soundness & conditional once optimality)
  ("p2:def:foldhost", .given),                 -- Def. 3.4 (Fold monoids, windows, Lang, FAtom)
  ("p2:prop:foldhost-props", .mechanized),     -- Prop. 3.5 (Fold host, exact pres., anchor interval)
  ("p2:thm:no-exact", .mechanized),            -- Thm. 3.6 (Inherent & 3-bit incompleteness vs 5-bit neg)
  ("p2:prop:eff-lang", .mechanized),           -- Prop. 4.1 (Computable connectives, lang, codeLang)
  ("p2:thm:class-eq", .mechanized),            -- Thm. 4.2 (Class equation at Delta^0_1)
  ("p2:prop:former-images", .mechanized),      -- Prop. 4.3 (Exact semantic images at Delta^0_1)
  ("p2:thm:forcing", .mechanized),             -- Thm. 4.4 (Typing leastness & owesNothing forcing)
  ("p2:rem:complexity-boundary", .reasoned),   -- Rem. 4.5 (Complexity-stratum P/NP/coNP boundary)
  ("p2:def:lift-reads", .given),               -- Def. 5.1 (Carries, lift, ReadsLift, ImageSound)
  ("p2:thm:reads-lift", .mechanized),          -- Thm. 5.2 (Forced image-soundness for carrying)
  ("p2:prop:lift-chains", .mechanized),        -- Prop. 5.3 (Monotonicity, asymmetry, LiftChain)
  ("p2:prop:anchor-image", .mechanized),       -- Prop. 5.4 (Anchor image-soundness criterion)
  ("p2:thm:image", .mechanized),               -- Thm. 5.5 (Computable lift invariance)
  ("p2:prop:local-hom", .mechanized),          -- Prop. 6.1 (Window-local homs are indexed folds)
  ("p2:def:window-scheme", .given),            -- Def. 6.2 (Blocks, binaryCover, openers, eusynoptic)
  ("p2:prop:window-scheme", .mechanized),      -- Prop. 6.3 (Dyadic bounds, soundness, certCost)
  ("p2:prop:boundary-rep", .mechanized),       -- Prop. 6.4 (Homomorphic extraction)
  ("p2:thm:boundary-iff", .mechanized),        -- Thm. 6.5 (Exact recombining boundary & Myhill)
  ("p2:thm:compact", .mechanized),             -- Thm. 7.1 (Compact-range confluence & flat separation)
  ("p2:prop:consistency-bounds", .mechanized), -- Prop. 7.2 (Three log2 n + 1 bounds & prefix ext.)
  ("p2:prop:consistency-bagging", .mechanized),-- Prop. 7.3 (Peak bagging cost & binding non-vacuity)
  ("p2:rem:hash-monoid", .reasoned),           -- Rem. 7.4 (Algebraic hashes vs dyadic Merkle trees)
  ("p2:thm:width", .mechanized),               -- Thm. 7.5 (Width DNF normal form & twoPointEq)
  ("p2:thm:offimage", .mechanized),            -- Thm. 7.6 (Bounded window schemes not image-sound)
  ("p2:grants-scope", .given),                 -- Inherited grants, Sec. 8.2 boundaries & open axes
  ("p2:window-trace", .mechanized),            -- Sec. 6.2 & Fig. 1 (Log.Window.Instance 13-entry trace)
  ("p2:mech-gates", .mechanized),              -- 22 primary modules & Checks.lean audit gates
  ("p2:unbounded-seam", .reasoned),            -- Sec. 2.2 seam, 5-bit tau corollary, 2*log2 proof
  ("p2:two-genera-sep", .reasoned),            -- Sec. 7.3 elementary width/overlap bounds & count=1
  ("p2:offimage-crypto", .reasoned),           -- Sec. 7.4 binding compression & compressing-root analysis
  ("p2:conclusion", .reasoned),                -- Sec. 8.3 compositional synthesis
  ("p2:lit-calc-ai", .vouched),                -- Cited Kleene, Rice, trust-types, coeffects, AI lit.
  ("p2:lit-ads-ct", .vouched),                 -- Cited Bird, Myhill/Tilson, Gray, ADS, CT/MMR lit.
  ("p2:lit-complexity-pcd", .vouched),         -- Cited Arora-Barak, 1-cert, Kilian/Micali, IP, PCD lit.

  -- ==========================================================================
  -- Paper 3: Grounding Trust (33 numbered envs + 12 unnumbered = 45)
  -- ==========================================================================
  ("p3:def:nodes-items", .given),              -- Def. 2.1 (Nodes, closures, and identity)
  ("p3:def:evidence-policy", .given),          -- Def. 2.2 (Evidence records, species, policies)
  ("p3:rem:terminology", .given),              -- Rem. 2.3 (Terminology dictionary)
  ("p3:prop:incl-normal-form", .mechanized),   -- Prop. 2.4 (Computable normal form under inclusion)
  ("p3:def:grades", .given),                   -- Def. 2.5 (3+1 grades, surface, landmarks, counts)
  ("p3:prop:surface-partition", .mechanized),  -- Prop. 2.6 (Surface partition & landmark equations)
  ("p3:prop:grades-coarsest", .mechanized),    -- Prop. 2.7 (Minimality of four grades)
  ("p3:thm:admitted-invariance", .mechanized), -- Thm. 2.8 (Admitted-set invariance)
  ("p3:rem:order-invariance", .reasoned),      -- Rem. 2.9 (Order-free agreement & Sybil immunity)
  ("p3:prop:two-species-interval", .mechanized), -- Prop. 2.10 (Dual-species & strict threshold)
  ("p3:prop:closure-claim-enduring", .mechanized), -- Prop. 2.11 (Closure & standing endure)
  ("p3:thm:threshold", .mechanized),           -- Thm. 2.12 (Threshold as reliance determination)
  ("p3:prop:weakest-link", .mechanized),       -- Prop. 3.1 (Weakest link & root-readability failure)
  ("p3:thm:grounding", .mechanized),           -- Thm. 3.2 (Grounding, attainability, 2^5 indep.)
  ("p3:def:record-realization", .given),       -- Def. 3.3 (Record realization)
  ("p3:prop:realization", .mechanized),        -- Prop. 3.4 (Open-surface realization separation)
  ("p3:thm:writeonce-endpoints", .mechanized), -- Thm. 4.1 (Leaf exhaustion & Write-once sorting)
  ("p3:def:bounded-defeasible", .given),       -- Def. 4.2 (Step mode & bounded/defeasible classes)
  ("p3:prop:bounded-defeasible-split", .mechanized), -- Prop. 4.3 (Exclusivity, gate, orthogonality)
  ("p3:def:refutation-sort", .given),          -- Def. 4.4 (Refutation, strikes, contradictions, seal)
  ("p3:thm:sort", .mechanized),                -- Thm. 4.5 (Refutation sorting, persistence, seal)
  ("p3:exa:worked-spine", .mechanized),        -- Exa. 4.6 (Worked 4-part spine & transposition)
  ("p3:thm:bounded-sound", .mechanized),       -- Thm. 4.7 (Sound bounded closures valid)
  ("p3:def:six-faults", .given),               -- Def. 5.1 (Six presentation faults & seal test)
  ("p3:thm:naming-faults", .mechanized),       -- Thm. 5.2 (Tag-identity immunity & non-locality)
  ("p3:prop:fault-dynamics", .mechanized),     -- Prop. 5.3 (Inflation curability & accommodation)
  ("p3:thm:core", .mechanized),                -- Thm. 5.4 (Greatest fault-free core)
  ("p3:prop:grade-link", .mechanized),         -- Prop. 6.1 (Grade link & per-part endurance)
  ("p3:prop:flattening", .mechanized),         -- Prop. 6.2 (Flattening closure to single claim)
  ("p3:thm:coupling", .mechanized),            -- Thm. 6.3 (Closure-endurance coupling & separation)
  ("p3:prop:surety-ceiling", .mechanized),     -- Prop. 7.1 (Surety ceiling & 4 witnesses)
  ("p3:prop:release", .mechanized),            -- Prop. 7.2 (Computable release & test poisoning)
  ("p3:exa:crypto-provenance", .reasoned),     -- Exa. 7.3 (Carter-Wegman vs computational primitives)
  ("p3:grants-method", .given),                -- Inherited grants, Sec. 4.1 mode & strata scope
  ("p3:scope-boundaries", .given),             -- Sec. 8.3 six institutional & technical boundaries
  ("p3:trace-table", .mechanized),             -- Sec. 7.1 Table 1 & Fig. 3 (Evidence.Trace 11 steps)
  ("p3:grades-encoding", .mechanized),         -- Sec. 7.4 Evidence.Grades encoding & vouched witness
  ("p3:mech-gates", .mechanized),              -- 20 object-level modules, 72 pins & Checks gates
  ("p3:prose-obs", .reasoned),                 -- Elementary prose observations across Secs. 2-7
  ("p3:arch-consensus-gossip", .reasoned),     -- Sec. 8.1 consensus-free G-Set & localized gossip
  ("p3:arch-sybil-triage", .reasoned),         -- Sec. 8.1 Douceur Sybil inversion & triage knife-edge
  ("p3:capstone-thesis", .reasoned),           -- Sec. 8.4 trilogy capstone falsifiable thesis
  ("p3:lit-supply-repro", .vouched),           -- Cited supply-chain, repro, Karger-Schell/Thompson
  ("p3:lit-provenance-tms", .vouched),         -- Cited semirings, just. logic, TMS/AGM/ABA/ASPIC+
  ("p3:lit-crypto-dist", .vouched)             -- Cited Carter-Wegman, BLAKE3, FIPS 203, Douceur, Ostrom
]

/-- **The grades are the classifier's verdicts, admitting only the
    build.** Given claims are given, anonymous ones unestablished, and
    vouched, reasoned and mechanized ones vouched. -/
theorem grades_machineOnly :
    verdicts machineOnly claims = claims.map (fun c => c.2.bucket false) := by
  decide +kernel

/-- **The grades are the classifier's verdicts, admitting the reader's
    check.** As `grades_machineOnly`, except that reasoned and
    mechanized claims are closed. -/
theorem grades_readerAdmitting :
    verdicts readerAdmitting claims = claims.map (fun c => c.2.bucket true) := by
  decide +kernel

/-- The three companion manuscripts' 136 audited claims by bucket
    (given, anonymous, vouched, closed), admitting only the build.
    The kernel checks these tallies in `verdict`. -/
def machineTally : Nat × Nat × Nat × Nat := (29, 0, 107, 0)

/-- The same, admitting the reader's check of prose-to-Lean
    correspondence and explicit text arguments as well. -/
def readerTally : Nat × Nat × Nat × Nat := (29, 0, 9, 98)

/-- **The verdict on the three companion manuscripts' claims**, over their
    136 audited entries: the claims by bucket (given, anonymous, vouched,
    closed) under the machine-only and reader-admitting policies; whether
    the corpus meets the provenance threshold, and whether it stands on
    its seeds, under each policy. The tallies are stated by name so that
    the pinned statement does not move with the counts. -/
theorem verdict :
    tally (verdicts machineOnly claims) = machineTally ∧
    tally (verdicts readerAdmitting claims) = readerTally ∧
    ProvenanceThreshold (fun _ => true) id
      machineOnly (evidence claims) (claimNodes claims) ∧
    ProvenanceThreshold (fun _ => true) id
      readerAdmitting (evidence claims) (claimNodes claims) ∧
    ¬ StandsOnSeeds (fun _ => true) id (fun _ => true)
      machineOnly (evidence claims) (claimNodes claims) ∧
    ¬ StandsOnSeeds (fun _ => true) id (fun _ => true)
      readerAdmitting (evidence claims) (claimNodes claims) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_, ?_, ?_⟩
  · rw [provenanceThreshold_iff_no_anonymous (closureOk := fun _ => true)]
    decide +kernel
  · rw [provenanceThreshold_iff_no_anonymous (closureOk := fun _ => true)]
    decide +kernel
  · rw [standsOnSeeds_iff_no_vouched_no_anonymous]
    decide +kernel
  · rw [standsOnSeeds_iff_no_vouched_no_anonymous]
    decide +kernel

end Evidence.SelfInstance
