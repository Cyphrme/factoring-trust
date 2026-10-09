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
  ("char-noncrossing", .mechanized),  -- ap
  ("char-representation", .mechanized),  -- aq
  ("char-owners", .mechanized),  -- ar
  ("char-uniqueness", .mechanized),  -- as
  ("char-rank", .mechanized),  -- at
  ("char-cube", .mechanized),  -- au
  ("char-complete", .mechanized),  -- av
  ("char-three", .reasoned),  -- aw
  ("char-error", .reasoned),  -- ax
  ("asm-pullback", .mechanized),  -- ay
  ("asm-pullback-reading", .reasoned),  -- az
  ("char-limits", .mechanized),  -- ba
  ("asm-priced", .reasoned),  -- bb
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
  ("log-independent", .reasoned),  -- br
  ("log-width-credit", .vouched),  -- bs
  ("log-width", .mechanized),  -- bt
  ("log-recombining", .vouched),  -- bu
  ("log-boundary", .mechanized),  -- bv
  ("log-eusynoptic", .mechanized),  -- bw
  ("log-members", .reasoned),  -- bx
  ("log-key-expiry", .mechanized),  -- by
  ("log-separation", .vouched),  -- bz
  ("log-engine", .anonymous),  -- ca
  ("log-handoff", .given),  -- cb
  ("calc-engage", .given),  -- cc
  ("calc-atoms", .mechanized),  -- cd
  ("calc-class", .vouched),  -- ce
  ("calc-sound", .mechanized),  -- cf
  ("calc-class-equation", .mechanized),  -- cg
  ("calc-best", .mechanized),  -- ch
  ("calc-exact-choice", .reasoned),  -- ci
  ("calc-exact", .mechanized),  -- cj
  ("calc-method", .given),  -- ck
  ("calc-formers", .mechanized),  -- cl
  ("calc-handoff", .given),  -- cm
  ("ev-engage", .given),  -- cn
  ("ev-defs", .mechanized),  -- co
  ("ev-running", .mechanized),  -- cp
  ("ev-threshold", .mechanized),  -- cq
  ("ev-grounding", .mechanized),  -- cr
  ("ev-admission", .mechanized),  -- cs
  ("ev-faults", .mechanized),  -- ct
  ("ev-flattening", .mechanized),  -- cu
  ("ev-closure", .mechanized),  -- cv
  ("ev-handoff", .given),  -- cw
  ("laws-engage", .given),  -- cx
  ("laws-incompressibility", .mechanized),  -- cy
  ("laws-erasure", .vouched),  -- cz
  ("laws-refutation", .mechanized),  -- da
  ("laws-least-owed", .mechanized),  -- db
  ("laws-conservation", .mechanized),  -- dc
  ("laws-image", .mechanized),  -- dd
  ("laws-equivocation", .mechanized),  -- de
  ("laws-table", .mechanized),  -- df
  ("laws-handoff", .given),  -- dg
  ("prac-engage", .given),  -- dh
  ("prac-table", .vouched),  -- di
  ("prac-placed", .reasoned),  -- dj
  ("prac-self", .mechanized),  -- dk
  ("prac-trace", .mechanized),  -- dl
  ("prac-pinned", .reasoned),  -- dm
  ("prac-godel", .vouched),  -- dn
  ("prac-handoff", .given),  -- do
  ("concl-instruction", .mechanized),  -- dp
  ("concl-strength", .mechanized),  -- dq
  ("concl-thesis", .vouched),  -- dr
  ("concl-open", .given),  -- ds
  ("ack-write", .given),  -- dt
  ("ack-write", .anonymous)  -- du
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

/-- The paper's 125 claims by bucket (given, anonymous, vouched, closed),
    admitting only the build. The generator writes the literals; the
    kernel checks them in `verdict`. -/
def machineTally : Nat × Nat × Nat × Nat := (22, 5, 98, 0)

/-- The same, admitting the reader's re-run as well. -/
def readerTally : Nat × Nat × Nat × Nat := (22, 5, 18, 80)

/-- **The verdict on the paper at its commit**, over its 125 claims:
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
