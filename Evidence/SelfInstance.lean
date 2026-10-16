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
  ("abs-thesis", .reasoned),  -- g
  ("intro-engage", .vouched),  -- h
  ("model-thread", .mechanized),  -- i
  ("intro-impossibility", .mechanized),  -- j
  ("intro-identified", .reasoned),  -- k
  ("intro-anchor", .reasoned),  -- l
  ("concl-bits", .reasoned),  -- m
  ("intro-contributions", .mechanized),  -- n
  ("intro-built", .mechanized),  -- o
  ("intro-handoff", .given),  -- p
  ("intro-gossip", .reasoned),  -- q
  ("intro-artifact", .mechanized),  -- r
  ("asm-count", .mechanized),  -- s
  ("q-trusted-base", .vouched),  -- t
  ("asm-grants", .given),  -- u
  ("asm-grant-one", .mechanized),  -- v
  ("asm-deployed", .reasoned),  -- w
  ("asm-grant-two", .reasoned),  -- x
  ("asm-power", .mechanized),  -- y
  ("asm-adversary", .given),  -- z
  ("asm-bounds", .given),  -- aa
  ("q-question", .given),  -- ab
  ("q-example", .given),  -- ac
  ("q-strata", .reasoned),  -- ad
  ("q-collapse", .given),  -- ae
  ("q-params-example", .reasoned),  -- af
  ("q-admissible", .mechanized),  -- ag
  ("q-record-certifiable", .mechanized),  -- ah
  ("q-standard", .reasoned),  -- ai
  ("char-legs", .mechanized),  -- aj
  ("q-parties", .mechanized),  -- ak
  ("q-example-owed", .reasoned),  -- al
  ("char-engage", .given),  -- am
  ("char-write-once", .mechanized),  -- an
  ("char-construction", .mechanized),  -- ao
  ("char-shortfall", .reasoned),  -- ap
  ("char-witnessed", .mechanized),  -- aq
  ("char-deployed", .mechanized),  -- ar
  ("char-main", .mechanized),  -- as
  ("rep-open", .reasoned),  -- at
  ("char-given", .mechanized),  -- au
  ("char-erasure", .reasoned),  -- av
  ("char-local-vectors", .mechanized),  -- aw
  ("char-representation", .mechanized),  -- ax
  ("char-owners", .mechanized),  -- ay
  ("rep-example", .reasoned),  -- az
  ("char-uniqueness", .mechanized),  -- ba
  ("char-cube", .mechanized),  -- bb
  ("char-armstrong", .mechanized),  -- bc
  ("intro-short", .mechanized),  -- bd
  ("char-scope", .mechanized),  -- be
  ("char-related", .vouched),  -- bf
  ("char-derived", .reasoned),  -- bg
  ("char-prior", .reasoned),  -- bh
  ("rep-engage", .mechanized),  -- bi
  ("rep-one-form", .reasoned),  -- bj
  ("rep-eon-thm", .mechanized),  -- bk
  ("rep-repair", .mechanized),  -- bl
  ("rep-delta2", .reasoned),  -- bm
  ("rep-exits", .vouched),  -- bn
  ("rep-rice", .vouched),  -- bo
  ("rep-eon", .vouched),  -- bp
  ("rep-calm", .reasoned),  -- bq
  ("rep-asof", .mechanized),  -- br
  ("rep-asymmetry", .mechanized),  -- bs
  ("rep-close", .given),  -- bt
  ("q-least-owed", .mechanized),  -- bu
  ("log-engage", .given),  -- bv
  ("log-erasure", .mechanized),  -- bw
  ("log-key-expiry", .reasoned),  -- bx
  ("log-recombining", .vouched),  -- by
  ("log-boundary", .mechanized),  -- bz
  ("log-eusynoptic-def", .reasoned),  -- ca
  ("log-key-price", .reasoned),  -- cb
  ("calc-atoms", .mechanized),  -- cc
  ("calc-sound", .mechanized),  -- cd
  ("calc-best", .mechanized),  -- ce
  ("calc-class", .vouched),  -- cf
  ("calc-exact", .mechanized),  -- cg
  ("calc-images", .mechanized),  -- ch
  ("calc-binds", .mechanized),  -- ci
  ("calc-close", .reasoned),  -- cj
  ("ev-engage", .given),  -- ck
  ("ev-defs", .mechanized),  -- cl
  ("ev-strip", .mechanized),  -- cm
  ("ev-threshold", .mechanized),  -- cn
  ("ev-grounding", .mechanized),  -- co
  ("ev-admission", .mechanized),  -- cp
  ("ev-closure", .mechanized),  -- cq
  ("prac-engage", .given),  -- cr
  ("prac-table", .reasoned),  -- cs
  ("prac-placed", .reasoned),  -- ct
  ("laws-equivocation", .reasoned),  -- cu
  ("laws-five", .mechanized),  -- cv
  ("prac-self", .mechanized),  -- cw
  ("prac-verdict", .mechanized),  -- cx
  ("prac-pinned", .reasoned),  -- cy
  ("prac-fixed", .reasoned),  -- cz
  ("prac-godel", .vouched),  -- da
  ("concl-instruction", .mechanized),  -- db
  ("concl-retro", .reasoned),  -- dc
  ("concl-thesis", .reasoned),  -- dd
  ("concl-open", .given),  -- de
  ("concl-parties", .mechanized),  -- df
  ("ack-ai", .given),  -- dg
  ("a-grant-one", .mechanized),  -- dh
  ("a-binding", .mechanized),  -- di
  ("asm-transfer", .reasoned),  -- dj
  ("a-grant-two", .reasoned),  -- dk
  ("asm-count-kinds", .mechanized),  -- dl
  ("asm-openers", .reasoned),  -- dm
  ("asm-structural", .mechanized),  -- dn
  ("char-error", .reasoned),  -- do
  ("asm-polynomial", .reasoned),  -- dp
  ("char-three", .reasoned),  -- dq
  ("a-table", .reasoned),  -- dr
  ("a-levers", .mechanized),  -- ds
  ("a-monitors", .vouched),  -- dt
  ("a-moved3", .mechanized),  -- du
  ("char-rank", .mechanized),  -- dv
  ("rep-pins", .mechanized),  -- dw
  ("calc-formers", .mechanized),  -- dx
  ("b-images", .mechanized),  -- dy
  ("b-forced-instance", .mechanized),  -- dz
  ("calc-exact-choice", .reasoned),  -- ea
  ("calc-class-equation", .mechanized),  -- eb
  ("laws-ranks", .mechanized),  -- ec
  ("laws-erasure", .vouched),  -- ed
  ("laws-refutation", .mechanized),  -- ee
  ("laws-least-owed", .mechanized),  -- ef
  ("laws-conservation", .mechanized),  -- eg
  ("laws-image", .mechanized),  -- eh
  ("laws-cover", .mechanized),  -- ei
  ("laws-table", .mechanized),  -- ej
  ("laws-readings", .reasoned),  -- ek
  ("laws-mixed", .reasoned),  -- el
  ("log-width-credit", .vouched),  -- em
  ("log-width", .mechanized),  -- en
  ("log-summaries", .mechanized),  -- eo
  ("log-members", .reasoned),  -- ep
  ("log-eusynoptic", .reasoned),  -- eq
  ("log-separation", .vouched),  -- er
  ("log-boundary-credit", .mechanized),  -- es
  ("log-boundary-readings", .mechanized),  -- et
  ("log-normal-form", .mechanized),  -- eu
  ("log-generators", .mechanized),  -- ev
  ("ev-running", .mechanized),  -- ew
  ("ev-details", .mechanized),  -- ex
  ("ev-neither", .mechanized),  -- ey
  ("ev-faults", .mechanized),  -- ez
  ("prac-trace", .mechanized),  -- fa
  ("ev-flattening", .mechanized),  -- fb
  ("ev-standing", .mechanized)  -- fc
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

/-- The paper's 159 claims by bucket (given, anonymous, vouched, closed),
    admitting only the build. The generator writes the literals; the
    kernel checks them in `verdict`. -/
def machineTally : Nat × Nat × Nat × Nat := (14, 0, 145, 0)

/-- The same, admitting the reader's re-run as well. -/
def readerTally : Nat × Nat × Nat × Nat := (14, 0, 14, 131)

/-- **The verdict on the paper at its commit**, over its 159 claims:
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
    ProvenanceThreshold (fun _ => true) id
      machineOnly (evidence claims) (claimNodes claims) ∧
    ProvenanceThreshold (fun _ => true) id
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
