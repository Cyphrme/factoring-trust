-- GENERATED — DO NOT EDIT.
--   Regenerate with: python3 docs/paper/tools/make_appendices.py
--   Source: the claim markers in every section file index.qmd includes.
import Evidence.Grades

/-!
# Evidence.SelfInstance — the paper, graded by its own model

Generated from the paper's claim markers: one entry per claim of the
reviewer's guide, in its order, with the claim's obligation id and
grade. The first two theorems check by kernel evaluation that every claim's
grade is `Evidence.classify`'s verdict on it, under the
instantiation of `Evidence.Grades`: once admitting only the build as
corroborator, once admitting the reader's re-run of an argument too.
The third, `verdict`, states what the paper's claims sum to and whether
they meet the provenance threshold and stand on their seeds.
-/

namespace Evidence.SelfInstance

open Evidence Evidence.Grades

/-- The paper's claims in the guide's order: obligation id and grade. -/
def claims : List (String × Grade) := [
  ("abstract-engage", .given),  -- a
  ("abs-line", .anonymous),  -- b
  ("abs-grants", .given),  -- c
  ("abs-jointly-necessary", .mechanized),  -- d
  ("abs-arity", .reasoned),  -- e
  ("abs-grammar", .anonymous),  -- f
  ("gram-composition", .mechanized),  -- g
  ("gram-interval", .mechanized),  -- h
  ("gram-two-calculi", .mechanized),  -- i
  ("abs-demonstration", .mechanized),  -- j
  ("abs-liveness-retro", .anonymous),  -- k
  ("abs-break", .mechanized),  -- l
  ("abs-axioms", .mechanized),  -- m
  ("abs-guard", .given),  -- n
  ("intro-engage", .vouched),  -- o
  ("intro-anchor", .mechanized),  -- p
  ("intro-contributions", .mechanized),  -- q
  ("intro-lineage", .vouched),  -- r
  ("intro-builds", .mechanized),  -- s
  ("intro-artifact", .mechanized),  -- t
  ("intro-handoff", .given),  -- u
  ("asm-grants", .given),  -- v
  ("asm-grant-one", .mechanized),  -- w
  ("asm-deployed", .vouched),  -- x
  ("asm-grant-two", .reasoned),  -- y
  ("asm-count", .mechanized),  -- z
  ("asm-adversary", .given),  -- aa
  ("asm-bounds", .given),  -- ab
  ("model-engage", .given),  -- ac
  ("model-det-lineage", .vouched),  -- ad
  ("model-cert-lineage", .vouched),  -- ae
  ("model-mono-lineage", .vouched),  -- af
  ("model-thread", .mechanized),  -- ag
  ("model-forced", .mechanized),  -- ah
  ("model-free", .reasoned),  -- ai
  ("model-departures", .reasoned),  -- aj
  ("char-engage", .given),  -- ak
  ("char-legs", .mechanized),  -- al
  ("char-cap", .reasoned),  -- am
  ("char-write-once", .mechanized),  -- an
  ("char-main", .mechanized),  -- ao
  ("asm-pullback", .mechanized),  -- ap
  ("asm-pullback-reading", .reasoned),  -- aq
  ("char-limits", .mechanized),  -- ar
  ("asm-priced", .reasoned),  -- as
  ("char-noncrossing", .mechanized),  -- at
  ("char-representation", .mechanized),  -- au
  ("char-owners", .mechanized),  -- av
  ("char-uniqueness", .mechanized),  -- aw
  ("char-rank", .mechanized),  -- ax
  ("char-cube", .mechanized),  -- ay
  ("char-complete", .mechanized),  -- az
  ("char-three", .reasoned),  -- ba
  ("char-error", .reasoned),  -- bb
  ("char-prior", .vouched),  -- bc
  ("rep-engage", .mechanized),  -- bd
  ("rep-faces", .mechanized),  -- be
  ("rep-rice", .vouched),  -- bf
  ("rep-eon", .vouched),  -- bg
  ("rep-repair", .mechanized),  -- bh
  ("rep-exit-rule", .reasoned),  -- bi
  ("rep-exits", .vouched),  -- bj
  ("rep-representation", .mechanized),  -- bk
  ("rep-asymmetry", .mechanized),  -- bl
  ("rep-open", .mechanized),  -- bm
  ("log-engage", .given),  -- bn
  ("log-normal-form", .mechanized),  -- bo
  ("log-structure", .mechanized),  -- bp
  ("log-erasure", .mechanized),  -- bq
  ("log-key-expiry", .mechanized),  -- br
  ("log-independent", .reasoned),  -- bs
  ("log-width-credit", .vouched),  -- bt
  ("log-width", .mechanized),  -- bu
  ("log-recombining", .vouched),  -- bv
  ("log-boundary", .mechanized),  -- bw
  ("log-eusynoptic", .mechanized),  -- bx
  ("log-members", .reasoned),  -- by
  ("log-key-price", .mechanized),  -- bz
  ("log-separation", .vouched),  -- ca
  ("log-engine", .anonymous),  -- cb
  ("log-handoff", .given),  -- cc
  ("calc-engage", .given),  -- cd
  ("calc-atoms", .mechanized),  -- ce
  ("calc-class", .vouched),  -- cf
  ("calc-sound", .mechanized),  -- cg
  ("calc-class-equation", .mechanized),  -- ch
  ("calc-best", .mechanized),  -- ci
  ("calc-exact-choice", .reasoned),  -- cj
  ("calc-exact", .mechanized),  -- ck
  ("calc-method", .given),  -- cl
  ("calc-formers", .mechanized),  -- cm
  ("calc-handoff", .given),  -- cn
  ("ev-engage", .given),  -- co
  ("ev-defs", .mechanized),  -- cp
  ("ev-running", .mechanized),  -- cq
  ("ev-threshold", .mechanized),  -- cr
  ("ev-grounding", .mechanized),  -- cs
  ("ev-admission", .mechanized),  -- ct
  ("ev-faults", .mechanized),  -- cu
  ("ev-flattening", .mechanized),  -- cv
  ("ev-closure", .mechanized),  -- cw
  ("ev-handoff", .given),  -- cx
  ("laws-engage", .given),  -- cy
  ("laws-incompressibility", .mechanized),  -- cz
  ("laws-erasure", .vouched),  -- da
  ("laws-refutation", .mechanized),  -- db
  ("laws-least-owed", .mechanized),  -- dc
  ("laws-conservation", .mechanized),  -- dd
  ("laws-image", .mechanized),  -- de
  ("laws-equivocation", .mechanized),  -- df
  ("laws-table", .mechanized),  -- dg
  ("laws-handoff", .given),  -- dh
  ("prac-engage", .given),  -- di
  ("prac-table", .vouched),  -- dj
  ("prac-placed", .reasoned),  -- dk
  ("prac-self", .mechanized),  -- dl
  ("prac-verdict", .mechanized),  -- dm
  ("prac-trace", .mechanized),  -- dn
  ("prac-pinned", .reasoned),  -- do
  ("prac-godel", .vouched),  -- dp
  ("prac-handoff", .given),  -- dq
  ("concl-instruction", .mechanized),  -- dr
  ("concl-bounds", .reasoned),  -- ds
  ("concl-path", .mechanized),  -- dt
  ("concl-thesis", .vouched),  -- du
  ("concl-open", .given),  -- dv
  ("concl-factoring", .mechanized),  -- dw
  ("ack-write", .given),  -- dx
  ("ack-write", .anonymous),  -- dy
  ("a-grant-one", .mechanized),  -- dz
  ("a-binding", .mechanized),  -- ea
  ("asm-transfer", .anonymous),  -- eb
  ("a-grant-two", .reasoned),  -- ec
  ("asm-count-kinds", .mechanized),  -- ed
  ("asm-openers", .reasoned),  -- ee
  ("asm-structural", .mechanized),  -- ef
  ("asm-polynomial", .reasoned),  -- eg
  ("a-table", .reasoned),  -- eh
  ("a-forced", .mechanized)  -- ei
]

/-- **The grades are the classifier's verdicts, admitting only the
    build.** Given claims are given, anonymous ones
    unestablished, and vouched, reasoned and mechanized ones vouched. -/
theorem grades_machineOnly :
    verdicts machineOnly claims = claims.map (fun c => c.2.bucket false) := by
  decide +kernel

/-- **The grades are the classifier's verdicts, admitting the reader's
    re-run.** As `grades_machineOnly`, except that reasoned and
    mechanized claims are closed. -/
theorem grades_readerAdmitting :
    verdicts readerAdmitting claims = claims.map (fun c => c.2.bucket true) := by
  decide +kernel

/-- The paper's 139 claims by bucket (given, anonymous, vouched, closed),
    admitting only the build. The generator writes the literals; the
    kernel checks them in `verdict`. -/
def machineTally : Nat × Nat × Nat × Nat := (22, 6, 111, 0)

/-- The same, admitting the reader's re-run as well. -/
def readerTally : Nat × Nat × Nat × Nat := (22, 6, 18, 93)

/-- **The verdict on the paper at its commit**, over its 139 claims:
    the claims by bucket (given, anonymous, vouched, closed) under the
    machine-only and the reader-admitting policy; whether its claims
    meet the provenance threshold, and whether they stand on their
    seeds, under each policy. The literals and the negations are
    computed by the generator from the grades; the kernel checks
    them. The tallies are stated by name, so that the statement does
    not move with the counts. -/
theorem verdict :
    tally (verdicts machineOnly claims) = machineTally ∧
    tally (verdicts readerAdmitting claims) = readerTally ∧
    ¬ ProvenanceThreshold (fun _ => true) id
      machineOnly (evidence claims) (claimNodes claims) ∧
    ¬ ProvenanceThreshold (fun _ => true) id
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
