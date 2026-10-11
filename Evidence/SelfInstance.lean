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
  ("model-thread", .mechanized),  -- ai
  ("q-parties", .mechanized),  -- aj
  ("q-trusted-base", .vouched),  -- ak
  ("char-engage", .given),  -- al
  ("char-write-once", .mechanized),  -- am
  ("char-construction", .mechanized),  -- an
  ("char-shortfall", .reasoned),  -- ao
  ("char-witnessed", .mechanized),  -- ap
  ("char-main", .mechanized),  -- aq
  ("char-deployed", .mechanized),  -- ar
  ("char-local-vectors", .mechanized),  -- as
  ("char-representation", .mechanized),  -- at
  ("char-owners", .mechanized),  -- au
  ("char-faces", .mechanized),  -- av
  ("char-uniqueness", .mechanized),  -- aw
  ("char-cube", .mechanized),  -- ax
  ("char-armstrong", .mechanized),  -- ay
  ("char-three", .reasoned),  -- az
  ("char-rank", .mechanized),  -- ba
  ("char-scope", .mechanized),  -- bb
  ("char-prior", .vouched),  -- bc
  ("rep-engage", .mechanized),  -- bd
  ("rep-faces", .mechanized),  -- be
  ("rep-repair", .mechanized),  -- bf
  ("rep-exits", .vouched),  -- bg
  ("rep-rice", .vouched),  -- bh
  ("rep-eon", .vouched),  -- bi
  ("rep-open", .mechanized),  -- bj
  ("rep-asymmetry", .mechanized),  -- bk
  ("q-least-owed", .mechanized),  -- bl
  ("rep-close", .mechanized),  -- bm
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
  ("prac-verdict", .mechanized),  -- dl
  ("prac-trace", .mechanized),  -- dm
  ("prac-pinned", .reasoned),  -- dn
  ("prac-godel", .vouched),  -- do
  ("prac-handoff", .given),  -- dp
  ("concl-instruction", .mechanized),  -- dq
  ("concl-bounds", .reasoned),  -- dr
  ("concl-path", .mechanized),  -- ds
  ("concl-thesis", .vouched),  -- dt
  ("concl-open", .given),  -- du
  ("concl-factoring", .mechanized),  -- dv
  ("ack-write", .given),  -- dw
  ("ack-write", .anonymous),  -- dx
  ("a-grant-one", .mechanized),  -- dy
  ("a-binding", .mechanized),  -- dz
  ("asm-transfer", .anonymous),  -- ea
  ("a-grant-two", .reasoned),  -- eb
  ("asm-count-kinds", .mechanized),  -- ec
  ("asm-openers", .reasoned),  -- ed
  ("asm-structural", .mechanized),  -- ee
  ("char-error", .reasoned),  -- ef
  ("asm-polynomial", .reasoned),  -- eg
  ("a-table", .reasoned),  -- eh
  ("a-levers", .mechanized),  -- ei
  ("a-moved3", .mechanized),  -- ej
  ("rep-pins", .mechanized)  -- ek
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
