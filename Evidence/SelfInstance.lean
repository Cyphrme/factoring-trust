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
  ("rep-delta2", .reasoned),  -- bg
  ("rep-exits", .vouched),  -- bh
  ("rep-rice", .vouched),  -- bi
  ("rep-eon", .vouched),  -- bj
  ("rep-open", .mechanized),  -- bk
  ("rep-asymmetry", .mechanized),  -- bl
  ("q-least-owed", .mechanized),  -- bm
  ("rep-close", .given),  -- bn
  ("log-engage", .given),  -- bo
  ("log-normal-form", .mechanized),  -- bp
  ("log-structure", .mechanized),  -- bq
  ("log-erasure", .mechanized),  -- br
  ("log-key-expiry", .mechanized),  -- bs
  ("log-independent", .reasoned),  -- bt
  ("log-width-credit", .vouched),  -- bu
  ("log-width", .mechanized),  -- bv
  ("log-recombining", .vouched),  -- bw
  ("log-boundary", .mechanized),  -- bx
  ("log-eusynoptic", .mechanized),  -- by
  ("log-members", .reasoned),  -- bz
  ("log-key-price", .mechanized),  -- ca
  ("log-separation", .vouched),  -- cb
  ("log-engine", .anonymous),  -- cc
  ("log-handoff", .given),  -- cd
  ("calc-engage", .given),  -- ce
  ("calc-atoms", .mechanized),  -- cf
  ("calc-class", .vouched),  -- cg
  ("calc-sound", .mechanized),  -- ch
  ("calc-class-equation", .mechanized),  -- ci
  ("calc-best", .mechanized),  -- cj
  ("calc-exact-choice", .reasoned),  -- ck
  ("calc-exact", .mechanized),  -- cl
  ("calc-method", .given),  -- cm
  ("calc-formers", .mechanized),  -- cn
  ("calc-handoff", .given),  -- co
  ("ev-engage", .given),  -- cp
  ("ev-defs", .mechanized),  -- cq
  ("ev-running", .mechanized),  -- cr
  ("ev-threshold", .mechanized),  -- cs
  ("ev-grounding", .mechanized),  -- ct
  ("ev-admission", .mechanized),  -- cu
  ("ev-faults", .mechanized),  -- cv
  ("ev-flattening", .mechanized),  -- cw
  ("ev-closure", .mechanized),  -- cx
  ("ev-handoff", .given),  -- cy
  ("laws-engage", .given),  -- cz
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
  ("char-error", .reasoned),  -- eg
  ("asm-polynomial", .reasoned),  -- eh
  ("a-table", .reasoned),  -- ei
  ("a-levers", .mechanized),  -- ej
  ("a-moved3", .mechanized),  -- ek
  ("rep-pins", .mechanized)  -- el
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

/-- The paper's 142 claims by bucket (given, anonymous, vouched, closed),
    admitting only the build. The generator writes the literals; the
    kernel checks them in `verdict`. -/
def machineTally : Nat × Nat × Nat × Nat := (23, 6, 113, 0)

/-- The same, admitting the reader's re-run as well. -/
def readerTally : Nat × Nat × Nat × Nat := (23, 6, 17, 96)

/-- **The verdict on the paper at its commit**, over its 142 claims:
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
