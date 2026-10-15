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
  ("intro-short", .mechanized),  -- be
  ("char-scope", .mechanized),  -- bf
  ("char-related", .vouched),  -- bg
  ("char-derived", .reasoned),  -- bh
  ("char-prior", .reasoned),  -- bi
  ("rep-engage", .mechanized),  -- bj
  ("rep-one-form", .reasoned),  -- bk
  ("rep-eon-thm", .mechanized),  -- bl
  ("rep-repair", .mechanized),  -- bm
  ("rep-delta2", .reasoned),  -- bn
  ("rep-exits", .vouched),  -- bo
  ("rep-rice", .vouched),  -- bp
  ("rep-eon", .vouched),  -- bq
  ("rep-calm", .reasoned),  -- br
  ("rep-asof", .mechanized),  -- bs
  ("rep-asymmetry", .mechanized),  -- bt
  ("rep-close", .given),  -- bu
  ("q-least-owed", .mechanized),  -- bv
  ("log-engage", .given),  -- bw
  ("log-normal-form", .mechanized),  -- bx
  ("log-erasure", .mechanized),  -- by
  ("log-key-expiry", .reasoned),  -- bz
  ("log-recombining", .vouched),  -- ca
  ("log-boundary", .mechanized),  -- cb
  ("log-eusynoptic-def", .reasoned),  -- cc
  ("log-eusynoptic", .reasoned),  -- cd
  ("log-key-price", .reasoned),  -- ce
  ("calc-atoms", .mechanized),  -- cf
  ("calc-sound", .mechanized),  -- cg
  ("calc-best", .mechanized),  -- ch
  ("calc-class", .vouched),  -- ci
  ("calc-exact-choice", .reasoned),  -- cj
  ("calc-class-equation", .mechanized),  -- ck
  ("calc-exact", .mechanized),  -- cl
  ("calc-images", .mechanized),  -- cm
  ("calc-binds", .mechanized),  -- cn
  ("ev-engage", .given),  -- co
  ("ev-defs", .mechanized),  -- cp
  ("ev-strip", .mechanized),  -- cq
  ("ev-threshold", .mechanized),  -- cr
  ("ev-grounding", .mechanized),  -- cs
  ("ev-standing", .mechanized),  -- ct
  ("ev-admission", .mechanized),  -- cu
  ("ev-flattening", .mechanized),  -- cv
  ("ev-closure", .mechanized),  -- cw
  ("prac-engage", .given),  -- cx
  ("prac-table", .reasoned),  -- cy
  ("prac-placed", .reasoned),  -- cz
  ("laws-equivocation", .reasoned),  -- da
  ("laws-five", .mechanized),  -- db
  ("prac-self", .mechanized),  -- dc
  ("prac-verdict", .mechanized),  -- dd
  ("prac-pinned", .reasoned),  -- de
  ("prac-fixed", .reasoned),  -- df
  ("prac-godel", .vouched),  -- dg
  ("concl-instruction", .mechanized),  -- dh
  ("concl-retro", .reasoned),  -- di
  ("concl-thesis", .reasoned),  -- dj
  ("concl-open", .given),  -- dk
  ("concl-parties", .mechanized),  -- dl
  ("ack-ai", .given),  -- dm
  ("a-grant-one", .mechanized),  -- dn
  ("a-binding", .mechanized),  -- do
  ("asm-transfer", .reasoned),  -- dp
  ("a-grant-two", .reasoned),  -- dq
  ("asm-count-kinds", .mechanized),  -- dr
  ("asm-openers", .reasoned),  -- ds
  ("asm-structural", .mechanized),  -- dt
  ("char-error", .reasoned),  -- du
  ("asm-polynomial", .reasoned),  -- dv
  ("char-three", .reasoned),  -- dw
  ("a-table", .reasoned),  -- dx
  ("a-levers", .mechanized),  -- dy
  ("a-monitors", .vouched),  -- dz
  ("a-moved3", .mechanized),  -- ea
  ("char-rank", .mechanized),  -- eb
  ("rep-pins", .mechanized),  -- ec
  ("calc-formers", .mechanized),  -- ed
  ("b-images", .mechanized),  -- ee
  ("laws-ranks", .mechanized),  -- ef
  ("laws-erasure", .vouched),  -- eg
  ("laws-refutation", .mechanized),  -- eh
  ("laws-least-owed", .mechanized),  -- ei
  ("laws-conservation", .mechanized),  -- ej
  ("laws-image", .mechanized),  -- ek
  ("laws-cover", .mechanized),  -- el
  ("laws-table", .mechanized),  -- em
  ("laws-readings", .reasoned),  -- en
  ("log-width-credit", .vouched),  -- eo
  ("log-width", .mechanized),  -- ep
  ("log-summaries", .mechanized),  -- eq
  ("log-members", .reasoned),  -- er
  ("log-separation", .vouched),  -- es
  ("log-boundary-credit", .mechanized),  -- et
  ("log-boundary-readings", .mechanized),  -- eu
  ("log-generators", .mechanized),  -- ev
  ("ev-running", .mechanized),  -- ew
  ("ev-details", .mechanized),  -- ex
  ("ev-neither", .mechanized),  -- ey
  ("ev-faults", .mechanized),  -- ez
  ("prac-trace", .mechanized)  -- fa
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

/-- The paper's 157 claims by bucket (given, anonymous, vouched, closed),
    admitting only the build. The generator writes the literals; the
    kernel checks them in `verdict`. -/
def machineTally : Nat × Nat × Nat × Nat := (13, 0, 144, 0)

/-- The same, admitting the reader's re-run as well. -/
def readerTally : Nat × Nat × Nat × Nat := (13, 0, 14, 130)

/-- **The verdict on the paper at its commit**, over its 157 claims:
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
