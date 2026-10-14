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
  ("abs-question", .vouched),  -- a
  ("abs-shape", .reasoned),  -- b
  ("abs-characterization", .mechanized),  -- c
  ("abs-faces", .reasoned),  -- d
  ("abs-representation", .mechanized),  -- e
  ("abs-calculus", .mechanized),  -- f
  ("abs-admission", .mechanized),  -- g
  ("abs-thesis", .reasoned),  -- h
  ("intro-engage", .vouched),  -- i
  ("intro-anchor", .mechanized),  -- j
  ("intro-built", .mechanized),  -- k
  ("intro-handoff", .given),  -- l
  ("intro-gossip", .mechanized),  -- m
  ("intro-contributions", .mechanized),  -- n
  ("intro-artifact", .mechanized),  -- o
  ("q-trusted-base", .vouched),  -- p
  ("asm-grants", .given),  -- q
  ("asm-grant-one", .mechanized),  -- r
  ("asm-deployed", .vouched),  -- s
  ("asm-grant-two", .reasoned),  -- t
  ("asm-power", .mechanized),  -- u
  ("asm-count", .mechanized),  -- v
  ("asm-adversary", .given),  -- w
  ("asm-bounds", .given),  -- x
  ("q-question", .given),  -- y
  ("q-collapse", .mechanized),  -- z
  ("q-admissible", .mechanized),  -- aa
  ("q-record-certifiable", .mechanized),  -- ab
  ("q-standard", .vouched),  -- ac
  ("char-legs", .mechanized),  -- ad
  ("model-thread", .mechanized),  -- ae
  ("q-parties", .mechanized),  -- af
  ("char-engage", .given),  -- ag
  ("char-write-once", .mechanized),  -- ah
  ("char-construction", .mechanized),  -- ai
  ("char-shortfall", .reasoned),  -- aj
  ("char-witnessed", .mechanized),  -- ak
  ("char-main", .mechanized),  -- al
  ("rep-open", .mechanized),  -- am
  ("char-given", .mechanized),  -- an
  ("char-erasure", .mechanized),  -- ao
  ("char-deployed", .mechanized),  -- ap
  ("char-local-vectors", .mechanized),  -- aq
  ("char-representation", .mechanized),  -- ar
  ("char-owners", .mechanized),  -- as
  ("char-uniqueness", .mechanized),  -- at
  ("char-cube", .mechanized),  -- au
  ("char-armstrong", .mechanized),  -- av
  ("char-rank", .mechanized),  -- aw
  ("char-scope", .mechanized),  -- ax
  ("char-prior", .vouched),  -- ay
  ("rep-engage", .mechanized),  -- az
  ("rep-asof", .mechanized),  -- ba
  ("rep-one-form", .reasoned),  -- bb
  ("rep-repair", .mechanized),  -- bc
  ("rep-delta2", .reasoned),  -- bd
  ("rep-exits", .vouched),  -- be
  ("rep-rice", .vouched),  -- bf
  ("rep-eon", .vouched),  -- bg
  ("rep-calm", .mechanized),  -- bh
  ("rep-asymmetry", .mechanized),  -- bi
  ("q-least-owed", .mechanized),  -- bj
  ("rep-close", .given),  -- bk
  ("log-engage", .given),  -- bl
  ("log-normal-form", .mechanized),  -- bm
  ("log-erasure", .mechanized),  -- bn
  ("log-key-expiry", .mechanized),  -- bo
  ("log-recombining", .vouched),  -- bp
  ("log-boundary", .mechanized),  -- bq
  ("log-eusynoptic-def", .reasoned),  -- br
  ("log-eusynoptic", .mechanized),  -- bs
  ("log-key-price", .mechanized),  -- bt
  ("calc-atoms", .mechanized),  -- bu
  ("calc-sound", .mechanized),  -- bv
  ("calc-best", .mechanized),  -- bw
  ("calc-class", .vouched),  -- bx
  ("calc-exact-choice", .reasoned),  -- by
  ("calc-class-equation", .mechanized),  -- bz
  ("calc-exact", .mechanized),  -- ca
  ("calc-images", .mechanized),  -- cb
  ("calc-binds", .mechanized),  -- cc
  ("ev-engage", .given),  -- cd
  ("ev-defs", .mechanized),  -- ce
  ("ev-strip", .mechanized),  -- cf
  ("ev-threshold", .mechanized),  -- cg
  ("ev-grounding", .mechanized),  -- ch
  ("ev-standing", .mechanized),  -- ci
  ("ev-admission", .mechanized),  -- cj
  ("ev-flattening", .mechanized),  -- ck
  ("ev-closure", .mechanized),  -- cl
  ("prac-engage", .given),  -- cm
  ("prac-table", .vouched),  -- cn
  ("prac-placed", .reasoned),  -- co
  ("laws-equivocation", .mechanized),  -- cp
  ("laws-five", .mechanized),  -- cq
  ("prac-self", .mechanized),  -- cr
  ("prac-verdict", .mechanized),  -- cs
  ("prac-pinned", .reasoned),  -- ct
  ("prac-fixed", .reasoned),  -- cu
  ("prac-godel", .vouched),  -- cv
  ("concl-instruction", .mechanized),  -- cw
  ("concl-bounds", .reasoned),  -- cx
  ("concl-thesis", .vouched),  -- cy
  ("concl-open", .given),  -- cz
  ("concl-bits", .reasoned),  -- da
  ("ack-write", .given),  -- db
  ("ack-write", .anonymous),  -- dc
  ("a-grant-one", .mechanized),  -- dd
  ("a-binding", .mechanized),  -- de
  ("asm-transfer", .anonymous),  -- df
  ("a-grant-two", .reasoned),  -- dg
  ("asm-count-kinds", .mechanized),  -- dh
  ("asm-openers", .reasoned),  -- di
  ("asm-structural", .mechanized),  -- dj
  ("char-error", .reasoned),  -- dk
  ("asm-polynomial", .reasoned),  -- dl
  ("char-three", .reasoned),  -- dm
  ("a-table", .reasoned),  -- dn
  ("a-levers", .mechanized),  -- do
  ("a-moved3", .mechanized),  -- dp
  ("rep-pins", .mechanized),  -- dq
  ("calc-formers", .mechanized),  -- dr
  ("laws-ranks", .mechanized),  -- ds
  ("laws-erasure", .vouched),  -- dt
  ("laws-refutation", .mechanized),  -- du
  ("laws-least-owed", .mechanized),  -- dv
  ("laws-conservation", .mechanized),  -- dw
  ("laws-image", .mechanized),  -- dx
  ("laws-cover", .mechanized),  -- dy
  ("laws-table", .mechanized),  -- dz
  ("laws-readings", .vouched),  -- ea
  ("log-width-credit", .vouched),  -- eb
  ("log-width", .mechanized),  -- ec
  ("log-summaries", .mechanized),  -- ed
  ("log-members", .reasoned),  -- ee
  ("log-separation", .vouched),  -- ef
  ("log-boundary-credit", .mechanized),  -- eg
  ("log-boundary-readings", .mechanized),  -- eh
  ("log-generators", .mechanized),  -- ei
  ("log-engine", .anonymous),  -- ej
  ("ev-running", .mechanized),  -- ek
  ("ev-details", .mechanized),  -- el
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
def machineTally : Nat × Nat × Nat × Nat := (12, 3, 130, 0)

/-- The same, admitting the reader's re-run as well. -/
def readerTally : Nat × Nat × Nat × Nat := (12, 3, 18, 112)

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
