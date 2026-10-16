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
  ("char-related", .vouched),  -- o
  ("char-derived", .reasoned),  -- p
  ("intro-built", .mechanized),  -- q
  ("intro-handoff", .given),  -- r
  ("intro-gossip", .reasoned),  -- s
  ("intro-artifact", .mechanized),  -- t
  ("asm-count", .mechanized),  -- u
  ("q-trusted-base", .vouched),  -- v
  ("asm-grants", .given),  -- w
  ("asm-grant-one", .mechanized),  -- x
  ("asm-deployed", .reasoned),  -- y
  ("asm-grant-two", .reasoned),  -- z
  ("asm-power", .mechanized),  -- aa
  ("asm-adversary", .given),  -- ab
  ("asm-bounds", .given),  -- ac
  ("q-question", .given),  -- ad
  ("q-example", .given),  -- ae
  ("q-strata", .reasoned),  -- af
  ("q-collapse", .given),  -- ag
  ("q-params-example", .reasoned),  -- ah
  ("q-admissible", .mechanized),  -- ai
  ("q-record-certifiable", .mechanized),  -- aj
  ("q-standard", .reasoned),  -- ak
  ("char-legs", .mechanized),  -- al
  ("q-parties", .mechanized),  -- am
  ("q-example-owed", .reasoned),  -- an
  ("char-engage", .given),  -- ao
  ("char-write-once", .mechanized),  -- ap
  ("char-construction", .mechanized),  -- aq
  ("char-shortfall", .reasoned),  -- ar
  ("char-witnessed", .mechanized),  -- as
  ("char-deployed", .mechanized),  -- at
  ("char-main", .mechanized),  -- au
  ("rep-open", .reasoned),  -- av
  ("char-given", .mechanized),  -- aw
  ("char-erasure", .reasoned),  -- ax
  ("char-local-vectors", .mechanized),  -- ay
  ("char-representation", .mechanized),  -- az
  ("char-owners", .mechanized),  -- ba
  ("rep-example", .reasoned),  -- bb
  ("char-uniqueness", .mechanized),  -- bc
  ("char-cube", .mechanized),  -- bd
  ("char-armstrong", .mechanized),  -- be
  ("intro-short", .mechanized),  -- bf
  ("char-scope", .mechanized),  -- bg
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
  ("log-engage", .reasoned),  -- bv
  ("log-erasure", .mechanized),  -- bw
  ("log-key-expiry", .reasoned),  -- bx
  ("calc-atoms", .mechanized),  -- by
  ("calc-sound", .mechanized),  -- bz
  ("calc-best", .mechanized),  -- ca
  ("calc-class", .vouched),  -- cb
  ("calc-exact", .mechanized),  -- cc
  ("calc-images", .mechanized),  -- cd
  ("log-recombining", .vouched),  -- ce
  ("log-boundary", .mechanized),  -- cf
  ("log-why", .reasoned),  -- cg
  ("log-eusynoptic-def", .reasoned),  -- ch
  ("log-key-price", .reasoned),  -- ci
  ("ev-engage", .given),  -- cj
  ("calc-binds", .mechanized),  -- ck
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
  ("prac-remedies", .reasoned),  -- cv
  ("laws-five", .mechanized),  -- cw
  ("laws-identity", .reasoned),  -- cx
  ("prac-self", .mechanized),  -- cy
  ("prac-verdict", .mechanized),  -- cz
  ("prac-pinned", .reasoned),  -- da
  ("prac-ends", .reasoned),  -- db
  ("prac-fixed", .reasoned),  -- dc
  ("prac-godel", .vouched),  -- dd
  ("concl-instruction", .mechanized),  -- de
  ("concl-retro", .reasoned),  -- df
  ("concl-fine", .mechanized),  -- dg
  ("concl-fields", .reasoned),  -- dh
  ("concl-payoffs", .given),  -- di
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
  ("b-forced-instance", .mechanized),  -- ef
  ("calc-exact-choice", .reasoned),  -- eg
  ("calc-class-equation", .mechanized),  -- eh
  ("laws-ranks", .mechanized),  -- ei
  ("laws-erasure", .vouched),  -- ej
  ("laws-refutation", .mechanized),  -- ek
  ("laws-least-owed", .mechanized),  -- el
  ("laws-conservation", .mechanized),  -- em
  ("laws-image", .mechanized),  -- en
  ("laws-cover", .mechanized),  -- eo
  ("laws-table", .mechanized),  -- ep
  ("laws-readings", .reasoned),  -- eq
  ("laws-mixed", .reasoned),  -- er
  ("log-width-credit", .vouched),  -- es
  ("log-width", .mechanized),  -- et
  ("log-summaries", .mechanized),  -- eu
  ("log-members", .reasoned),  -- ev
  ("log-eusynoptic", .reasoned),  -- ew
  ("log-separation", .vouched),  -- ex
  ("log-boundary-credit", .mechanized),  -- ey
  ("log-boundary-readings", .mechanized),  -- ez
  ("log-normal-form", .mechanized),  -- fa
  ("log-generators", .mechanized),  -- fb
  ("ev-running", .mechanized),  -- fc
  ("ev-details", .mechanized),  -- fd
  ("ev-bounded-valid", .mechanized),  -- fe
  ("ev-neither", .mechanized),  -- ff
  ("ev-faults", .mechanized),  -- fg
  ("prac-trace", .mechanized),  -- fh
  ("ev-flattening", .mechanized),  -- fi
  ("ev-standing", .mechanized)  -- fj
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

/-- The paper's 166 claims by bucket (given, anonymous, vouched, closed),
    admitting only the build. The generator writes the literals; the
    kernel checks them in `verdict`. -/
def machineTally : Nat × Nat × Nat × Nat := (14, 0, 152, 0)

/-- The same, admitting the reader's re-run as well. -/
def readerTally : Nat × Nat × Nat × Nat := (14, 0, 14, 138)

/-- **The verdict on the paper at its commit**, over its 166 claims:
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
