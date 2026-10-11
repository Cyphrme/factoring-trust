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
  ("char-legs", .mechanized),  -- ag
  ("model-thread", .mechanized),  -- ah
  ("q-monitors", .vouched),  -- ai
  ("q-parties", .mechanized),  -- aj
  ("q-least-owed", .mechanized),  -- ak
  ("char-engage", .given),  -- al
  ("char-write-once", .mechanized),  -- am
  ("char-main", .mechanized),  -- an
  ("char-count", .mechanized),  -- ao
  ("char-three", .reasoned),  -- ap
  ("asm-pullback", .mechanized),  -- aq
  ("asm-pullback-reading", .reasoned),  -- ar
  ("char-limits", .mechanized),  -- as
  ("asm-priced", .reasoned),  -- at
  ("q-binding", .mechanized),  -- au
  ("char-representation", .mechanized),  -- av
  ("char-owners", .mechanized),  -- aw
  ("char-uniqueness", .mechanized),  -- ax
  ("char-local-vectors", .mechanized),  -- ay
  ("char-cube", .mechanized),  -- az
  ("char-complete", .mechanized),  -- ba
  ("char-armstrong", .mechanized),  -- bb
  ("char-exactly", .mechanized),  -- bc
  ("char-rank", .mechanized),  -- bd
  ("char-scope", .mechanized),  -- be
  ("char-error", .reasoned),  -- bf
  ("char-prior", .vouched),  -- bg
  ("rep-engage", .mechanized),  -- bh
  ("rep-faces", .mechanized),  -- bi
  ("rep-rice", .vouched),  -- bj
  ("rep-eon", .vouched),  -- bk
  ("rep-repair", .mechanized),  -- bl
  ("rep-exit-rule", .reasoned),  -- bm
  ("rep-exits", .vouched),  -- bn
  ("rep-representation", .mechanized),  -- bo
  ("rep-asymmetry", .mechanized),  -- bp
  ("rep-open", .mechanized),  -- bq
  ("log-engage", .given),  -- br
  ("log-normal-form", .mechanized),  -- bs
  ("log-structure", .mechanized),  -- bt
  ("log-erasure", .mechanized),  -- bu
  ("log-key-expiry", .mechanized),  -- bv
  ("log-independent", .reasoned),  -- bw
  ("log-width-credit", .vouched),  -- bx
  ("log-width", .mechanized),  -- by
  ("log-recombining", .vouched),  -- bz
  ("log-boundary", .mechanized),  -- ca
  ("log-eusynoptic", .mechanized),  -- cb
  ("log-members", .reasoned),  -- cc
  ("log-key-price", .mechanized),  -- cd
  ("log-separation", .vouched),  -- ce
  ("log-engine", .anonymous),  -- cf
  ("log-handoff", .given),  -- cg
  ("calc-engage", .given),  -- ch
  ("calc-atoms", .mechanized),  -- ci
  ("calc-class", .vouched),  -- cj
  ("calc-sound", .mechanized),  -- ck
  ("calc-class-equation", .mechanized),  -- cl
  ("calc-best", .mechanized),  -- cm
  ("calc-exact-choice", .reasoned),  -- cn
  ("calc-exact", .mechanized),  -- co
  ("calc-method", .given),  -- cp
  ("calc-formers", .mechanized),  -- cq
  ("calc-handoff", .given),  -- cr
  ("ev-engage", .given),  -- cs
  ("ev-defs", .mechanized),  -- ct
  ("ev-running", .mechanized),  -- cu
  ("ev-threshold", .mechanized),  -- cv
  ("ev-grounding", .mechanized),  -- cw
  ("ev-admission", .mechanized),  -- cx
  ("ev-faults", .mechanized),  -- cy
  ("ev-flattening", .mechanized),  -- cz
  ("ev-closure", .mechanized),  -- da
  ("ev-handoff", .given),  -- db
  ("laws-engage", .given),  -- dc
  ("laws-erasure", .vouched),  -- dd
  ("laws-refutation", .mechanized),  -- de
  ("laws-least-owed", .mechanized),  -- df
  ("laws-conservation", .mechanized),  -- dg
  ("laws-image", .mechanized),  -- dh
  ("laws-equivocation", .mechanized),  -- di
  ("laws-table", .mechanized),  -- dj
  ("laws-handoff", .given),  -- dk
  ("prac-engage", .given),  -- dl
  ("prac-table", .vouched),  -- dm
  ("prac-placed", .reasoned),  -- dn
  ("prac-self", .mechanized),  -- do
  ("prac-verdict", .mechanized),  -- dp
  ("prac-trace", .mechanized),  -- dq
  ("prac-pinned", .reasoned),  -- dr
  ("prac-godel", .vouched),  -- ds
  ("prac-handoff", .given),  -- dt
  ("concl-instruction", .mechanized),  -- du
  ("concl-bounds", .reasoned),  -- dv
  ("concl-path", .mechanized),  -- dw
  ("concl-thesis", .vouched),  -- dx
  ("concl-open", .given),  -- dy
  ("concl-factoring", .mechanized),  -- dz
  ("ack-write", .given),  -- ea
  ("ack-write", .anonymous),  -- eb
  ("a-grant-one", .mechanized),  -- ec
  ("a-binding", .mechanized),  -- ed
  ("asm-transfer", .anonymous),  -- ee
  ("a-grant-two", .reasoned),  -- ef
  ("asm-count-kinds", .mechanized),  -- eg
  ("asm-openers", .reasoned),  -- eh
  ("asm-structural", .mechanized),  -- ei
  ("asm-polynomial", .reasoned),  -- ej
  ("a-table", .reasoned),  -- ek
  ("a-levers", .mechanized),  -- el
  ("a-moved3", .mechanized)  -- em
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

/-- The paper's 143 claims by bucket (given, anonymous, vouched, closed),
    admitting only the build. The generator writes the literals; the
    kernel checks them in `verdict`. -/
def machineTally : Nat × Nat × Nat × Nat := (22, 6, 115, 0)

/-- The same, admitting the reader's re-run as well. -/
def readerTally : Nat × Nat × Nat × Nat := (22, 6, 16, 99)

/-- **The verdict on the paper at its commit**, over its 143 claims:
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
