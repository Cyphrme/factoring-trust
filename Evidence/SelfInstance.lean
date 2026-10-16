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
  ("abs-provenance", .mechanized),  -- g
  ("abs-thesis", .reasoned),  -- h
  ("intro-engage", .vouched),  -- i
  ("model-thread", .mechanized),  -- j
  ("intro-impossibility", .mechanized),  -- k
  ("intro-identified", .reasoned),  -- l
  ("intro-anchor", .reasoned),  -- m
  ("concl-bits", .reasoned),  -- n
  ("intro-contributions", .mechanized),  -- o
  ("char-related", .vouched),  -- p
  ("char-derived", .reasoned),  -- q
  ("intro-built", .mechanized),  -- r
  ("intro-handoff", .given),  -- s
  ("intro-gossip", .reasoned),  -- t
  ("intro-artifact", .mechanized),  -- u
  ("asm-count", .mechanized),  -- v
  ("q-trusted-base", .vouched),  -- w
  ("asm-grants", .given),  -- x
  ("asm-grant-one", .mechanized),  -- y
  ("asm-deployed", .reasoned),  -- z
  ("asm-grant-two", .reasoned),  -- aa
  ("asm-power", .mechanized),  -- ab
  ("asm-adversary", .given),  -- ac
  ("asm-bounds", .given),  -- ad
  ("q-question", .given),  -- ae
  ("q-example", .given),  -- af
  ("q-strata", .reasoned),  -- ag
  ("q-collapse", .given),  -- ah
  ("q-params-example", .reasoned),  -- ai
  ("q-admissible", .mechanized),  -- aj
  ("q-record-certifiable", .mechanized),  -- ak
  ("q-standard", .reasoned),  -- al
  ("char-legs", .mechanized),  -- am
  ("q-parties", .mechanized),  -- an
  ("q-example-owed", .reasoned),  -- ao
  ("char-engage", .given),  -- ap
  ("char-write-once", .mechanized),  -- aq
  ("char-construction", .mechanized),  -- ar
  ("char-shortfall", .reasoned),  -- as
  ("char-witnessed", .mechanized),  -- at
  ("char-deployed", .mechanized),  -- au
  ("char-main", .mechanized),  -- av
  ("rep-open", .reasoned),  -- aw
  ("char-given", .mechanized),  -- ax
  ("char-erasure", .reasoned),  -- ay
  ("char-local-vectors", .mechanized),  -- az
  ("char-representation", .mechanized),  -- ba
  ("char-owners", .mechanized),  -- bb
  ("rep-example", .reasoned),  -- bc
  ("char-uniqueness", .mechanized),  -- bd
  ("char-cube", .mechanized),  -- be
  ("char-armstrong", .mechanized),  -- bf
  ("intro-short", .mechanized),  -- bg
  ("char-scope", .mechanized),  -- bh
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
  ("log-engage", .reasoned),  -- bw
  ("log-erasure", .mechanized),  -- bx
  ("log-key-expiry", .reasoned),  -- by
  ("calc-atoms", .mechanized),  -- bz
  ("calc-sound", .mechanized),  -- ca
  ("calc-best", .mechanized),  -- cb
  ("calc-class", .vouched),  -- cc
  ("calc-exact", .mechanized),  -- cd
  ("calc-images", .mechanized),  -- ce
  ("log-recombining", .vouched),  -- cf
  ("log-boundary", .mechanized),  -- cg
  ("log-why", .reasoned),  -- ch
  ("log-eusynoptic-def", .reasoned),  -- ci
  ("log-key-price", .reasoned),  -- cj
  ("ev-engage", .given),  -- ck
  ("calc-binds", .mechanized),  -- cl
  ("ev-defs", .mechanized),  -- cm
  ("ev-strip", .mechanized),  -- cn
  ("ev-threshold", .mechanized),  -- co
  ("ev-grounding", .mechanized),  -- cp
  ("ev-admission", .mechanized),  -- cq
  ("ev-closure", .mechanized),  -- cr
  ("prac-engage", .given),  -- cs
  ("prac-table", .reasoned),  -- ct
  ("prac-placed", .reasoned),  -- cu
  ("laws-equivocation", .reasoned),  -- cv
  ("prac-remedies", .reasoned),  -- cw
  ("laws-five", .mechanized),  -- cx
  ("laws-identity", .reasoned),  -- cy
  ("prac-self", .mechanized),  -- cz
  ("prac-verdict", .mechanized),  -- da
  ("prac-pinned", .reasoned),  -- db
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
