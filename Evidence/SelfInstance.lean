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
  ("q-question", .given),  -- ac
  ("q-collapse", .mechanized),  -- ad
  ("q-admissible", .mechanized),  -- ae
  ("q-record-certifiable", .mechanized),  -- af
  ("q-standard", .vouched),  -- ag
  ("char-legs", .mechanized),  -- ah
  ("char-error", .reasoned),  -- ai
  ("model-thread", .mechanized),  -- aj
  ("q-parties", .mechanized),  -- ak
  ("q-trusted-base", .vouched),  -- al
  ("char-engage", .given),  -- am
  ("char-write-once", .mechanized),  -- an
  ("char-construction", .mechanized),  -- ao
  ("char-shortfall", .reasoned),  -- ap
  ("char-witnessed", .mechanized),  -- aq
  ("char-main", .mechanized),  -- ar
  ("char-deployed", .mechanized),  -- as
  ("char-local-vectors", .mechanized),  -- at
  ("char-representation", .mechanized),  -- au
  ("char-owners", .mechanized),  -- av
  ("char-faces", .mechanized),  -- aw
  ("char-uniqueness", .mechanized),  -- ax
  ("char-cube", .mechanized),  -- ay
  ("char-armstrong", .mechanized),  -- az
  ("char-three", .reasoned),  -- ba
  ("char-rank", .mechanized),  -- bb
  ("char-scope", .mechanized),  -- bc
  ("char-prior", .vouched),  -- bd
  ("rep-engage", .mechanized),  -- be
  ("rep-faces", .mechanized),  -- bf
  ("rep-rice", .vouched),  -- bg
  ("rep-eon", .vouched),  -- bh
  ("rep-repair", .mechanized),  -- bi
  ("rep-exit-rule", .reasoned),  -- bj
  ("rep-exits", .vouched),  -- bk
  ("rep-representation", .mechanized),  -- bl
  ("rep-asymmetry", .mechanized),  -- bm
  ("q-least-owed", .mechanized),  -- bn
  ("rep-open", .mechanized),  -- bo
  ("log-engage", .given),  -- bp
  ("log-normal-form", .mechanized),  -- bq
  ("log-structure", .mechanized),  -- br
  ("log-erasure", .mechanized),  -- bs
  ("log-key-expiry", .mechanized),  -- bt
  ("log-independent", .reasoned),  -- bu
  ("log-width-credit", .vouched),  -- bv
  ("log-width", .mechanized),  -- bw
  ("log-recombining", .vouched),  -- bx
  ("log-boundary", .mechanized),  -- by
  ("log-eusynoptic", .mechanized),  -- bz
  ("log-members", .reasoned),  -- ca
  ("log-key-price", .mechanized),  -- cb
  ("log-separation", .vouched),  -- cc
  ("log-engine", .anonymous),  -- cd
  ("log-handoff", .given),  -- ce
  ("calc-engage", .given),  -- cf
  ("calc-atoms", .mechanized),  -- cg
  ("calc-class", .vouched),  -- ch
  ("calc-sound", .mechanized),  -- ci
  ("calc-class-equation", .mechanized),  -- cj
  ("calc-best", .mechanized),  -- ck
  ("calc-exact-choice", .reasoned),  -- cl
  ("calc-exact", .mechanized),  -- cm
  ("calc-method", .given),  -- cn
  ("calc-formers", .mechanized),  -- co
  ("calc-handoff", .given),  -- cp
  ("ev-engage", .given),  -- cq
  ("ev-defs", .mechanized),  -- cr
  ("ev-running", .mechanized),  -- cs
  ("ev-threshold", .mechanized),  -- ct
  ("ev-grounding", .mechanized),  -- cu
  ("ev-admission", .mechanized),  -- cv
  ("ev-faults", .mechanized),  -- cw
  ("ev-flattening", .mechanized),  -- cx
  ("ev-closure", .mechanized),  -- cy
  ("ev-handoff", .given),  -- cz
  ("laws-engage", .given),  -- da
  ("laws-erasure", .vouched),  -- db
  ("laws-refutation", .mechanized),  -- dc
  ("laws-least-owed", .mechanized),  -- dd
  ("laws-conservation", .mechanized),  -- de
  ("laws-image", .mechanized),  -- df
  ("laws-equivocation", .mechanized),  -- dg
  ("laws-table", .mechanized),  -- dh
  ("laws-handoff", .given),  -- di
  ("prac-engage", .given),  -- dj
  ("prac-table", .vouched),  -- dk
  ("prac-placed", .reasoned),  -- dl
  ("prac-self", .mechanized),  -- dm
  ("prac-verdict", .mechanized),  -- dn
  ("prac-trace", .mechanized),  -- do
  ("prac-pinned", .reasoned),  -- dp
  ("prac-godel", .vouched),  -- dq
  ("prac-handoff", .given),  -- dr
  ("concl-instruction", .mechanized),  -- ds
  ("concl-bounds", .reasoned),  -- dt
  ("concl-path", .mechanized),  -- du
  ("concl-thesis", .vouched),  -- dv
  ("concl-open", .given),  -- dw
  ("concl-factoring", .mechanized),  -- dx
  ("ack-write", .given),  -- dy
  ("ack-write", .anonymous),  -- dz
  ("a-grant-one", .mechanized),  -- ea
  ("a-binding", .mechanized),  -- eb
  ("asm-transfer", .anonymous),  -- ec
  ("a-grant-two", .reasoned),  -- ed
  ("asm-count-kinds", .mechanized),  -- ee
  ("asm-openers", .reasoned),  -- ef
  ("asm-structural", .mechanized),  -- eg
  ("asm-polynomial", .reasoned),  -- eh
  ("a-table", .reasoned),  -- ei
  ("a-levers", .mechanized),  -- ej
  ("a-moved3", .mechanized)  -- ek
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

/-- The paper's 141 claims by bucket (given, anonymous, vouched, closed),
    admitting only the build. The generator writes the literals; the
    kernel checks them in `verdict`. -/
def machineTally : Nat × Nat × Nat × Nat := (22, 6, 113, 0)

/-- The same, admitting the reader's re-run as well. -/
def readerTally : Nat × Nat × Nat × Nat := (22, 6, 17, 96)

/-- **The verdict on the paper at its commit**, over its 141 claims:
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
