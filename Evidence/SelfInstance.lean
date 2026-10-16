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
  ("laws-identity", .reasoned),  -- cw
  ("prac-self", .mechanized),  -- cx
  ("prac-verdict", .mechanized),  -- cy
  ("prac-pinned", .reasoned),  -- cz
  ("prac-ends", .reasoned),  -- da
  ("prac-fixed", .reasoned),  -- db
  ("prac-godel", .vouched),  -- dc
  ("concl-instruction", .mechanized),  -- dd
  ("concl-retro", .reasoned),  -- de
  ("concl-thesis", .reasoned),  -- df
  ("concl-open", .given),  -- dg
  ("concl-parties", .mechanized),  -- dh
  ("ack-ai", .given),  -- di
  ("a-grant-one", .mechanized),  -- dj
  ("a-binding", .mechanized),  -- dk
  ("asm-transfer", .reasoned),  -- dl
  ("a-grant-two", .reasoned),  -- dm
  ("asm-count-kinds", .mechanized),  -- dn
  ("asm-openers", .reasoned),  -- do
  ("asm-structural", .mechanized),  -- dp
  ("char-error", .reasoned),  -- dq
  ("asm-polynomial", .reasoned),  -- dr
  ("char-three", .reasoned),  -- ds
  ("a-table", .reasoned),  -- dt
  ("a-levers", .mechanized),  -- du
  ("a-monitors", .vouched),  -- dv
  ("a-moved3", .mechanized),  -- dw
  ("char-rank", .mechanized),  -- dx
  ("rep-pins", .mechanized),  -- dy
  ("calc-formers", .mechanized),  -- dz
  ("b-images", .mechanized),  -- ea
  ("b-forced-instance", .mechanized),  -- eb
  ("calc-exact-choice", .reasoned),  -- ec
  ("calc-class-equation", .mechanized),  -- ed
  ("laws-ranks", .mechanized),  -- ee
  ("laws-erasure", .vouched),  -- ef
  ("laws-refutation", .mechanized),  -- eg
  ("laws-least-owed", .mechanized),  -- eh
  ("laws-conservation", .mechanized),  -- ei
  ("laws-image", .mechanized),  -- ej
  ("laws-cover", .mechanized),  -- ek
  ("laws-table", .mechanized),  -- el
  ("laws-readings", .reasoned),  -- em
  ("laws-mixed", .reasoned),  -- en
  ("log-width-credit", .vouched),  -- eo
  ("log-width", .mechanized),  -- ep
  ("log-summaries", .mechanized),  -- eq
  ("log-members", .reasoned),  -- er
  ("log-eusynoptic", .reasoned),  -- es
  ("log-separation", .vouched),  -- et
  ("log-boundary-credit", .mechanized),  -- eu
  ("log-boundary-readings", .mechanized),  -- ev
  ("log-normal-form", .mechanized),  -- ew
  ("log-generators", .mechanized),  -- ex
  ("ev-running", .mechanized),  -- ey
  ("ev-details", .mechanized),  -- ez
  ("ev-neither", .mechanized),  -- fa
  ("ev-faults", .mechanized),  -- fb
  ("prac-trace", .mechanized),  -- fc
  ("ev-flattening", .mechanized),  -- fd
  ("ev-standing", .mechanized)  -- fe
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

/-- The paper's 161 claims by bucket (given, anonymous, vouched, closed),
    admitting only the build. The generator writes the literals; the
    kernel checks them in `verdict`. -/
def machineTally : Nat × Nat × Nat × Nat := (14, 0, 147, 0)

/-- The same, admitting the reader's re-run as well. -/
def readerTally : Nat × Nat × Nat × Nat := (14, 0, 14, 133)

/-- **The verdict on the paper at its commit**, over its 161 claims:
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
