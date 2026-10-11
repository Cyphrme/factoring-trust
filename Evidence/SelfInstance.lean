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
  ("char-pullback", .mechanized),  -- as
  ("char-limits", .mechanized),  -- at
  ("asm-priced", .reasoned),  -- au
  ("q-binding", .reasoned),  -- av
  ("char-representation", .mechanized),  -- aw
  ("char-owners", .mechanized),  -- ax
  ("char-uniqueness", .mechanized),  -- ay
  ("char-local-vectors", .mechanized),  -- az
  ("char-cube", .mechanized),  -- ba
  ("char-complete", .mechanized),  -- bb
  ("char-armstrong", .mechanized),  -- bc
  ("char-exactly", .mechanized),  -- bd
  ("char-rank", .mechanized),  -- be
  ("char-scope", .mechanized),  -- bf
  ("char-error", .reasoned),  -- bg
  ("char-prior", .vouched),  -- bh
  ("rep-engage", .mechanized),  -- bi
  ("rep-faces", .mechanized),  -- bj
  ("rep-rice", .vouched),  -- bk
  ("rep-eon", .vouched),  -- bl
  ("rep-repair", .mechanized),  -- bm
  ("rep-exit-rule", .reasoned),  -- bn
  ("rep-exits", .vouched),  -- bo
  ("rep-representation", .mechanized),  -- bp
  ("rep-asymmetry", .mechanized),  -- bq
  ("rep-open", .mechanized),  -- br
  ("log-engage", .given),  -- bs
  ("log-normal-form", .mechanized),  -- bt
  ("log-structure", .mechanized),  -- bu
  ("log-erasure", .mechanized),  -- bv
  ("log-key-expiry", .mechanized),  -- bw
  ("log-independent", .reasoned),  -- bx
  ("log-width-credit", .vouched),  -- by
  ("log-width", .mechanized),  -- bz
  ("log-recombining", .vouched),  -- ca
  ("log-boundary", .mechanized),  -- cb
  ("log-eusynoptic", .mechanized),  -- cc
  ("log-members", .reasoned),  -- cd
  ("log-key-price", .mechanized),  -- ce
  ("log-separation", .vouched),  -- cf
  ("log-engine", .anonymous),  -- cg
  ("log-handoff", .given),  -- ch
  ("calc-engage", .given),  -- ci
  ("calc-atoms", .mechanized),  -- cj
  ("calc-class", .vouched),  -- ck
  ("calc-sound", .mechanized),  -- cl
  ("calc-class-equation", .mechanized),  -- cm
  ("calc-best", .mechanized),  -- cn
  ("calc-exact-choice", .reasoned),  -- co
  ("calc-exact", .mechanized),  -- cp
  ("calc-method", .given),  -- cq
  ("calc-formers", .mechanized),  -- cr
  ("calc-handoff", .given),  -- cs
  ("ev-engage", .given),  -- ct
  ("ev-defs", .mechanized),  -- cu
  ("ev-running", .mechanized),  -- cv
  ("ev-threshold", .mechanized),  -- cw
  ("ev-grounding", .mechanized),  -- cx
  ("ev-admission", .mechanized),  -- cy
  ("ev-faults", .mechanized),  -- cz
  ("ev-flattening", .mechanized),  -- da
  ("ev-closure", .mechanized),  -- db
  ("ev-handoff", .given),  -- dc
  ("laws-engage", .given),  -- dd
  ("laws-erasure", .vouched),  -- de
  ("laws-refutation", .mechanized),  -- df
  ("laws-least-owed", .mechanized),  -- dg
  ("laws-conservation", .mechanized),  -- dh
  ("laws-image", .mechanized),  -- di
  ("laws-equivocation", .mechanized),  -- dj
  ("laws-table", .mechanized),  -- dk
  ("laws-handoff", .given),  -- dl
  ("prac-engage", .given),  -- dm
  ("prac-table", .vouched),  -- dn
  ("prac-placed", .reasoned),  -- do
  ("prac-self", .mechanized),  -- dp
  ("prac-verdict", .mechanized),  -- dq
  ("prac-trace", .mechanized),  -- dr
  ("prac-pinned", .reasoned),  -- ds
  ("prac-godel", .vouched),  -- dt
  ("prac-handoff", .given),  -- du
  ("concl-instruction", .mechanized),  -- dv
  ("concl-bounds", .reasoned),  -- dw
  ("concl-path", .mechanized),  -- dx
  ("concl-thesis", .vouched),  -- dy
  ("concl-open", .given),  -- dz
  ("concl-factoring", .mechanized),  -- ea
  ("ack-write", .given),  -- eb
  ("ack-write", .anonymous),  -- ec
  ("a-grant-one", .mechanized),  -- ed
  ("a-binding", .mechanized),  -- ee
  ("asm-transfer", .anonymous),  -- ef
  ("a-grant-two", .reasoned),  -- eg
  ("asm-count-kinds", .mechanized),  -- eh
  ("asm-openers", .reasoned),  -- ei
  ("asm-structural", .mechanized),  -- ej
  ("asm-polynomial", .reasoned),  -- ek
  ("a-table", .reasoned),  -- el
  ("a-levers", .mechanized),  -- em
  ("a-moved3", .mechanized)  -- en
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

/-- The paper's 144 claims by bucket (given, anonymous, vouched, closed),
    admitting only the build. The generator writes the literals; the
    kernel checks them in `verdict`. -/
def machineTally : Nat × Nat × Nat × Nat := (22, 6, 116, 0)

/-- The same, admitting the reader's re-run as well. -/
def readerTally : Nat × Nat × Nat × Nat := (22, 6, 16, 100)

/-- **The verdict on the paper at its commit**, over its 144 claims:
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
