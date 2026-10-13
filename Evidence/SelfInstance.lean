-- GENERATED — DO NOT EDIT.
--   Regenerate with: python3 docs/paper/tools/make_appendices.py
--   Source: the claim markers in every section file index.qmd includes.
import Evidence.Grades

/-!
# Evidence.SelfInstance — the paper, graded by its own model

**Rank: structures (3), the evidence record; a domain reading.** It reads
the instantiation of `Evidence.Grades` and contributes its two kernel
checks, the claim table being generated.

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
  ("rep-one-form", .reasoned),  -- bf
  ("rep-three", .mechanized),  -- bg
  ("rep-repair", .mechanized),  -- bh
  ("rep-delta2", .reasoned),  -- bi
  ("rep-exits", .vouched),  -- bj
  ("rep-rice", .vouched),  -- bk
  ("rep-eon", .vouched),  -- bl
  ("rep-open", .mechanized),  -- bm
  ("rep-asymmetry", .mechanized),  -- bn
  ("q-least-owed", .mechanized),  -- bo
  ("rep-close", .given),  -- bp
  ("log-engage", .given),  -- bq
  ("log-normal-form", .mechanized),  -- br
  ("log-erasure", .mechanized),  -- bs
  ("log-key-expiry", .mechanized),  -- bt
  ("log-recombining", .vouched),  -- bu
  ("log-boundary", .mechanized),  -- bv
  ("log-eusynoptic-def", .reasoned),  -- bw
  ("log-eusynoptic", .mechanized),  -- bx
  ("log-key-price", .mechanized),  -- by
  ("calc-atoms", .mechanized),  -- bz
  ("calc-class", .vouched),  -- ca
  ("calc-sound", .mechanized),  -- cb
  ("calc-class-equation", .mechanized),  -- cc
  ("calc-best", .mechanized),  -- cd
  ("calc-exact-choice", .reasoned),  -- ce
  ("calc-exact", .mechanized),  -- cf
  ("calc-binds", .mechanized),  -- cg
  ("ev-engage", .given),  -- ch
  ("ev-defs", .mechanized),  -- ci
  ("ev-strip", .mechanized),  -- cj
  ("ev-threshold", .mechanized),  -- ck
  ("ev-grounding", .mechanized),  -- cl
  ("ev-admission", .mechanized),  -- cm
  ("ev-flattening", .mechanized),  -- cn
  ("ev-closure", .mechanized),  -- co
  ("prac-engage", .given),  -- cp
  ("prac-table", .vouched),  -- cq
  ("prac-placed", .reasoned),  -- cr
  ("laws-equivocation", .mechanized),  -- cs
  ("laws-five", .mechanized),  -- ct
  ("prac-self", .mechanized),  -- cu
  ("prac-verdict", .mechanized),  -- cv
  ("prac-pinned", .reasoned),  -- cw
  ("prac-fixed", .reasoned),  -- cx
  ("prac-godel", .vouched),  -- cy
  ("concl-instruction", .mechanized),  -- cz
  ("concl-bounds", .reasoned),  -- da
  ("concl-path", .mechanized),  -- db
  ("concl-thesis", .vouched),  -- dc
  ("concl-open", .given),  -- dd
  ("concl-factoring", .mechanized),  -- de
  ("ack-write", .given),  -- df
  ("ack-write", .anonymous),  -- dg
  ("a-grant-one", .mechanized),  -- dh
  ("a-binding", .mechanized),  -- di
  ("asm-transfer", .anonymous),  -- dj
  ("a-grant-two", .reasoned),  -- dk
  ("asm-count-kinds", .mechanized),  -- dl
  ("asm-openers", .reasoned),  -- dm
  ("asm-structural", .mechanized),  -- dn
  ("char-error", .reasoned),  -- do
  ("asm-polynomial", .reasoned),  -- dp
  ("a-table", .reasoned),  -- dq
  ("a-levers", .mechanized),  -- dr
  ("a-moved3", .mechanized),  -- ds
  ("rep-pins", .mechanized),  -- dt
  ("calc-formers", .mechanized),  -- du
  ("calc-negation", .mechanized),  -- dv
  ("laws-erasure", .vouched),  -- dw
  ("laws-refutation", .mechanized),  -- dx
  ("laws-least-owed", .mechanized),  -- dy
  ("laws-conservation", .mechanized),  -- dz
  ("laws-image", .mechanized),  -- ea
  ("laws-table", .mechanized),  -- eb
  ("laws-readings", .vouched),  -- ec
  ("log-width-credit", .vouched),  -- ed
  ("log-width", .mechanized),  -- ee
  ("log-summaries", .mechanized),  -- ef
  ("log-members", .reasoned),  -- eg
  ("log-separation", .vouched),  -- eh
  ("log-boundary-readings", .mechanized),  -- ei
  ("log-generators", .mechanized),  -- ej
  ("log-engine", .anonymous),  -- ek
  ("ev-running", .mechanized),  -- el
  ("ev-neither", .mechanized),  -- em
  ("ev-faults", .mechanized),  -- en
  ("prac-trace", .mechanized)  -- eo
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

/-- The paper's 145 claims by bucket (given, anonymous, vouched, closed),
    admitting only the build. The generator writes the literals; the
    kernel checks them in `verdict`. -/
def machineTally : Nat × Nat × Nat × Nat := (15, 6, 124, 0)

/-- The same, admitting the reader's re-run as well. -/
def readerTally : Nat × Nat × Nat × Nat := (15, 6, 18, 106)

/-- **The verdict on the paper at its commit**, over its 145 claims:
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
