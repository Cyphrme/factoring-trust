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
  ("char-given", .mechanized),  -- ap
  ("char-erasure", .mechanized),  -- aq
  ("char-witnessed", .mechanized),  -- ar
  ("char-main", .mechanized),  -- as
  ("char-deployed", .mechanized),  -- at
  ("char-local-vectors", .mechanized),  -- au
  ("char-representation", .mechanized),  -- av
  ("char-owners", .mechanized),  -- aw
  ("char-faces", .mechanized),  -- ax
  ("char-uniqueness", .mechanized),  -- ay
  ("char-cube", .mechanized),  -- az
  ("char-armstrong", .mechanized),  -- ba
  ("char-three", .reasoned),  -- bb
  ("char-rank", .mechanized),  -- bc
  ("char-scope", .mechanized),  -- bd
  ("char-prior", .vouched),  -- be
  ("rep-engage", .mechanized),  -- bf
  ("rep-faces", .mechanized),  -- bg
  ("rep-one-form", .reasoned),  -- bh
  ("rep-three", .mechanized),  -- bi
  ("rep-repair", .mechanized),  -- bj
  ("rep-delta2", .reasoned),  -- bk
  ("rep-exits", .vouched),  -- bl
  ("rep-rice", .vouched),  -- bm
  ("rep-eon", .vouched),  -- bn
  ("rep-open", .mechanized),  -- bo
  ("rep-asymmetry", .mechanized),  -- bp
  ("q-least-owed", .mechanized),  -- bq
  ("rep-close", .given),  -- br
  ("log-engage", .given),  -- bs
  ("log-normal-form", .mechanized),  -- bt
  ("log-erasure", .mechanized),  -- bu
  ("log-key-expiry", .mechanized),  -- bv
  ("log-recombining", .vouched),  -- bw
  ("log-boundary", .mechanized),  -- bx
  ("log-eusynoptic-def", .reasoned),  -- by
  ("log-eusynoptic", .mechanized),  -- bz
  ("log-key-price", .mechanized),  -- ca
  ("calc-atoms", .mechanized),  -- cb
  ("calc-sound", .mechanized),  -- cc
  ("calc-best", .mechanized),  -- cd
  ("calc-class", .vouched),  -- ce
  ("calc-exact-choice", .reasoned),  -- cf
  ("calc-class-equation", .mechanized),  -- cg
  ("calc-exact", .mechanized),  -- ch
  ("calc-images", .mechanized),  -- ci
  ("calc-binds", .mechanized),  -- cj
  ("ev-engage", .given),  -- ck
  ("ev-defs", .mechanized),  -- cl
  ("ev-strip", .mechanized),  -- cm
  ("ev-threshold", .mechanized),  -- cn
  ("ev-grounding", .mechanized),  -- co
  ("ev-standing", .mechanized),  -- cp
  ("ev-admission", .mechanized),  -- cq
  ("ev-flattening", .mechanized),  -- cr
  ("ev-closure", .mechanized),  -- cs
  ("prac-engage", .given),  -- ct
  ("prac-table", .vouched),  -- cu
  ("prac-placed", .reasoned),  -- cv
  ("laws-equivocation", .mechanized),  -- cw
  ("laws-five", .mechanized),  -- cx
  ("laws-cover", .mechanized),  -- cy
  ("prac-self", .mechanized),  -- cz
  ("prac-verdict", .mechanized),  -- da
  ("prac-pinned", .reasoned),  -- db
  ("prac-fixed", .reasoned),  -- dc
  ("prac-godel", .vouched),  -- dd
  ("concl-instruction", .mechanized),  -- de
  ("concl-bounds", .reasoned),  -- df
  ("concl-path", .mechanized),  -- dg
  ("concl-thesis", .vouched),  -- dh
  ("concl-open", .given),  -- di
  ("concl-factoring", .mechanized),  -- dj
  ("ack-write", .given),  -- dk
  ("ack-write", .anonymous),  -- dl
  ("a-grant-one", .mechanized),  -- dm
  ("a-binding", .mechanized),  -- dn
  ("asm-transfer", .anonymous),  -- do
  ("a-grant-two", .reasoned),  -- dp
  ("asm-count-kinds", .mechanized),  -- dq
  ("asm-openers", .reasoned),  -- dr
  ("asm-structural", .mechanized),  -- ds
  ("char-error", .reasoned),  -- dt
  ("asm-polynomial", .reasoned),  -- du
  ("a-table", .reasoned),  -- dv
  ("a-levers", .mechanized),  -- dw
  ("a-moved3", .mechanized),  -- dx
  ("rep-pins", .mechanized),  -- dy
  ("calc-formers", .mechanized),  -- dz
  ("laws-ranks", .mechanized),  -- ea
  ("laws-erasure", .vouched),  -- eb
  ("laws-refutation", .mechanized),  -- ec
  ("laws-least-owed", .mechanized),  -- ed
  ("laws-conservation", .mechanized),  -- ee
  ("laws-image", .mechanized),  -- ef
  ("laws-table", .mechanized),  -- eg
  ("laws-readings", .vouched),  -- eh
  ("log-width-credit", .vouched),  -- ei
  ("log-width", .mechanized),  -- ej
  ("log-summaries", .mechanized),  -- ek
  ("log-members", .reasoned),  -- el
  ("log-separation", .vouched),  -- em
  ("log-boundary-readings", .mechanized),  -- en
  ("log-generators", .mechanized),  -- eo
  ("log-engine", .anonymous),  -- ep
  ("ev-running", .mechanized),  -- eq
  ("ev-neither", .mechanized),  -- er
  ("ev-faults", .mechanized),  -- es
  ("prac-trace", .mechanized)  -- et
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

/-- The paper's 150 claims by bucket (given, anonymous, vouched, closed),
    admitting only the build. The generator writes the literals; the
    kernel checks them in `verdict`. -/
def machineTally : Nat × Nat × Nat × Nat := (15, 6, 129, 0)

/-- The same, admitting the reader's re-run as well. -/
def readerTally : Nat × Nat × Nat × Nat := (15, 6, 18, 111)

/-- **The verdict on the paper at its commit**, over its 150 claims:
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
