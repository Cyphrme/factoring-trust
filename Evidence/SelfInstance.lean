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
  ("model-thread", .mechanized),  -- j
  ("intro-impossibility", .mechanized),  -- k
  ("intro-identified", .reasoned),  -- l
  ("intro-anchor", .reasoned),  -- m
  ("concl-bits", .reasoned),  -- n
  ("intro-contributions", .mechanized),  -- o
  ("intro-built", .mechanized),  -- p
  ("intro-handoff", .given),  -- q
  ("intro-gossip", .reasoned),  -- r
  ("intro-artifact", .mechanized),  -- s
  ("asm-count", .mechanized),  -- t
  ("q-trusted-base", .vouched),  -- u
  ("asm-grants", .given),  -- v
  ("asm-grant-one", .mechanized),  -- w
  ("asm-deployed", .reasoned),  -- x
  ("asm-grant-two", .reasoned),  -- y
  ("asm-power", .mechanized),  -- z
  ("asm-adversary", .given),  -- aa
  ("asm-bounds", .given),  -- ab
  ("q-question", .given),  -- ac
  ("q-example", .given),  -- ad
  ("q-strata", .reasoned),  -- ae
  ("q-collapse", .mechanized),  -- af
  ("q-params-example", .reasoned),  -- ag
  ("q-admissible", .mechanized),  -- ah
  ("q-record-certifiable", .mechanized),  -- ai
  ("q-standard", .reasoned),  -- aj
  ("char-legs", .mechanized),  -- ak
  ("q-parties", .mechanized),  -- al
  ("q-example-owed", .reasoned),  -- am
  ("char-engage", .given),  -- an
  ("char-write-once", .mechanized),  -- ao
  ("char-construction", .mechanized),  -- ap
  ("char-shortfall", .reasoned),  -- aq
  ("char-witnessed", .mechanized),  -- ar
  ("char-main", .mechanized),  -- as
  ("rep-open", .reasoned),  -- at
  ("char-given", .mechanized),  -- au
  ("char-erasure", .reasoned),  -- av
  ("char-deployed", .mechanized),  -- aw
  ("char-local-vectors", .mechanized),  -- ax
  ("char-representation", .mechanized),  -- ay
  ("char-owners", .mechanized),  -- az
  ("rep-example", .reasoned),  -- ba
  ("char-uniqueness", .mechanized),  -- bb
  ("char-cube", .mechanized),  -- bc
  ("char-armstrong", .mechanized),  -- bd
  ("char-size", .reasoned),  -- be
  ("intro-short", .mechanized),  -- bf
  ("char-scope", .mechanized),  -- bg
  ("char-related", .vouched),  -- bh
  ("char-derived", .reasoned),  -- bi
  ("char-prior", .reasoned),  -- bj
  ("rep-engage", .mechanized),  -- bk
  ("rep-one-form", .reasoned),  -- bl
  ("rep-eon-thm", .mechanized),  -- bm
  ("rep-repair", .mechanized),  -- bn
  ("rep-delta2", .reasoned),  -- bo
  ("rep-exits", .vouched),  -- bp
  ("rep-rice", .vouched),  -- bq
  ("rep-eon", .vouched),  -- br
  ("rep-calm", .reasoned),  -- bs
  ("rep-asof", .mechanized),  -- bt
  ("rep-asymmetry", .mechanized),  -- bu
  ("rep-close", .given),  -- bv
  ("q-least-owed", .mechanized),  -- bw
  ("log-engage", .given),  -- bx
  ("log-normal-form", .mechanized),  -- by
  ("log-erasure", .mechanized),  -- bz
  ("log-key-expiry", .reasoned),  -- ca
  ("log-recombining", .vouched),  -- cb
  ("log-boundary", .mechanized),  -- cc
  ("log-eusynoptic-def", .reasoned),  -- cd
  ("log-eusynoptic", .reasoned),  -- ce
  ("log-key-price", .reasoned),  -- cf
  ("calc-atoms", .mechanized),  -- cg
  ("calc-sound", .mechanized),  -- ch
  ("calc-best", .mechanized),  -- ci
  ("calc-class", .vouched),  -- cj
  ("calc-exact-choice", .reasoned),  -- ck
  ("calc-class-equation", .mechanized),  -- cl
  ("calc-exact", .mechanized),  -- cm
  ("calc-images", .mechanized),  -- cn
  ("calc-binds", .mechanized),  -- co
  ("ev-engage", .given),  -- cp
  ("ev-defs", .mechanized),  -- cq
  ("ev-strip", .mechanized),  -- cr
  ("ev-threshold", .mechanized),  -- cs
  ("ev-grounding", .mechanized),  -- ct
  ("ev-standing", .mechanized),  -- cu
  ("ev-admission", .mechanized),  -- cv
  ("ev-flattening", .mechanized),  -- cw
  ("ev-closure", .mechanized),  -- cx
  ("prac-engage", .given),  -- cy
  ("prac-table", .reasoned),  -- cz
  ("prac-placed", .reasoned),  -- da
  ("laws-equivocation", .reasoned),  -- db
  ("laws-five", .mechanized),  -- dc
  ("prac-self", .mechanized),  -- dd
  ("prac-verdict", .mechanized),  -- de
  ("prac-pinned", .reasoned),  -- df
  ("prac-fixed", .reasoned),  -- dg
  ("prac-godel", .vouched),  -- dh
  ("concl-instruction", .mechanized),  -- di
  ("concl-retro", .reasoned),  -- dj
  ("concl-thesis", .reasoned),  -- dk
  ("concl-open", .given),  -- dl
  ("concl-parties", .mechanized),  -- dm
  ("ack-ai", .given),  -- dn
  ("a-grant-one", .mechanized),  -- do
  ("a-binding", .mechanized),  -- dp
  ("asm-transfer", .reasoned),  -- dq
  ("a-grant-two", .reasoned),  -- dr
  ("asm-count-kinds", .mechanized),  -- ds
  ("asm-openers", .reasoned),  -- dt
  ("asm-structural", .mechanized),  -- du
  ("char-error", .reasoned),  -- dv
  ("asm-polynomial", .reasoned),  -- dw
  ("char-three", .reasoned),  -- dx
  ("a-table", .reasoned),  -- dy
  ("a-levers", .mechanized),  -- dz
  ("a-monitors", .vouched),  -- ea
  ("a-moved3", .mechanized),  -- eb
  ("char-rank", .mechanized),  -- ec
  ("rep-pins", .mechanized),  -- ed
  ("calc-formers", .mechanized),  -- ee
  ("b-images", .mechanized),  -- ef
  ("laws-ranks", .mechanized),  -- eg
  ("laws-erasure", .vouched),  -- eh
  ("laws-refutation", .mechanized),  -- ei
  ("laws-least-owed", .mechanized),  -- ej
  ("laws-conservation", .mechanized),  -- ek
  ("laws-image", .mechanized),  -- el
  ("laws-cover", .mechanized),  -- em
  ("laws-table", .mechanized),  -- en
  ("laws-readings", .reasoned),  -- eo
  ("log-width-credit", .vouched),  -- ep
  ("log-width", .mechanized),  -- eq
  ("log-summaries", .mechanized),  -- er
  ("log-members", .reasoned),  -- es
  ("log-separation", .vouched),  -- et
  ("log-boundary-credit", .mechanized),  -- eu
  ("log-boundary-readings", .mechanized),  -- ev
  ("log-generators", .mechanized),  -- ew
  ("ev-running", .mechanized),  -- ex
  ("ev-details", .mechanized),  -- ey
  ("ev-neither", .mechanized),  -- ez
  ("ev-faults", .mechanized),  -- fa
  ("prac-trace", .mechanized)  -- fb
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

/-- The paper's 158 claims by bucket (given, anonymous, vouched, closed),
    admitting only the build. The generator writes the literals; the
    kernel checks them in `verdict`. -/
def machineTally : Nat × Nat × Nat × Nat := (13, 0, 145, 0)

/-- The same, admitting the reader's re-run as well. -/
def readerTally : Nat × Nat × Nat × Nat := (13, 0, 14, 131)

/-- **The verdict on the paper at its commit**, over its 158 claims:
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
