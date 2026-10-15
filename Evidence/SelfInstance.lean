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
  ("intro-built", .mechanized),  -- o
  ("intro-handoff", .given),  -- p
  ("intro-gossip", .reasoned),  -- q
  ("intro-contributions", .mechanized),  -- r
  ("intro-artifact", .mechanized),  -- s
  ("q-trusted-base", .vouched),  -- t
  ("asm-grants", .given),  -- u
  ("asm-grant-one", .mechanized),  -- v
  ("asm-deployed", .reasoned),  -- w
  ("asm-grant-two", .reasoned),  -- x
  ("asm-power", .mechanized),  -- y
  ("asm-count", .mechanized),  -- z
  ("asm-adversary", .given),  -- aa
  ("asm-bounds", .given),  -- ab
  ("q-question", .given),  -- ac
  ("q-collapse", .mechanized),  -- ad
  ("q-admissible", .mechanized),  -- ae
  ("q-record-certifiable", .mechanized),  -- af
  ("q-standard", .reasoned),  -- ag
  ("char-legs", .mechanized),  -- ah
  ("q-parties", .mechanized),  -- ai
  ("char-engage", .given),  -- aj
  ("char-write-once", .mechanized),  -- ak
  ("char-construction", .mechanized),  -- al
  ("char-shortfall", .reasoned),  -- am
  ("char-witnessed", .mechanized),  -- an
  ("char-main", .mechanized),  -- ao
  ("rep-open", .reasoned),  -- ap
  ("char-given", .mechanized),  -- aq
  ("char-erasure", .reasoned),  -- ar
  ("char-deployed", .mechanized),  -- as
  ("char-local-vectors", .mechanized),  -- at
  ("char-representation", .mechanized),  -- au
  ("char-owners", .mechanized),  -- av
  ("char-uniqueness", .mechanized),  -- aw
  ("char-cube", .mechanized),  -- ax
  ("char-armstrong", .mechanized),  -- ay
  ("char-size", .reasoned),  -- az
  ("intro-short", .mechanized),  -- ba
  ("char-scope", .mechanized),  -- bb
  ("char-related", .vouched),  -- bc
  ("char-derived", .reasoned),  -- bd
  ("char-prior", .reasoned),  -- be
  ("rep-engage", .mechanized),  -- bf
  ("rep-asof", .mechanized),  -- bg
  ("rep-one-form", .reasoned),  -- bh
  ("rep-repair", .mechanized),  -- bi
  ("rep-delta2", .reasoned),  -- bj
  ("rep-exits", .vouched),  -- bk
  ("rep-rice", .vouched),  -- bl
  ("rep-eon", .vouched),  -- bm
  ("rep-calm", .reasoned),  -- bn
  ("rep-asymmetry", .mechanized),  -- bo
  ("q-least-owed", .mechanized),  -- bp
  ("rep-close", .given),  -- bq
  ("log-engage", .given),  -- br
  ("log-normal-form", .mechanized),  -- bs
  ("log-erasure", .mechanized),  -- bt
  ("log-key-expiry", .reasoned),  -- bu
  ("log-recombining", .vouched),  -- bv
  ("log-boundary", .mechanized),  -- bw
  ("log-eusynoptic-def", .reasoned),  -- bx
  ("log-eusynoptic", .reasoned),  -- by
  ("log-key-price", .reasoned),  -- bz
  ("calc-atoms", .mechanized),  -- ca
  ("calc-sound", .mechanized),  -- cb
  ("calc-best", .mechanized),  -- cc
  ("calc-class", .vouched),  -- cd
  ("calc-exact-choice", .reasoned),  -- ce
  ("calc-class-equation", .mechanized),  -- cf
  ("calc-exact", .mechanized),  -- cg
  ("calc-images", .mechanized),  -- ch
  ("calc-binds", .mechanized),  -- ci
  ("ev-engage", .given),  -- cj
  ("ev-defs", .mechanized),  -- ck
  ("ev-strip", .mechanized),  -- cl
  ("ev-threshold", .mechanized),  -- cm
  ("ev-grounding", .mechanized),  -- cn
  ("ev-standing", .mechanized),  -- co
  ("ev-admission", .mechanized),  -- cp
  ("ev-flattening", .mechanized),  -- cq
  ("ev-closure", .mechanized),  -- cr
  ("prac-engage", .given),  -- cs
  ("prac-table", .reasoned),  -- ct
  ("prac-placed", .reasoned),  -- cu
  ("laws-equivocation", .reasoned),  -- cv
  ("laws-five", .mechanized),  -- cw
  ("prac-self", .mechanized),  -- cx
  ("prac-verdict", .mechanized),  -- cy
  ("prac-pinned", .reasoned),  -- cz
  ("prac-fixed", .reasoned),  -- da
  ("prac-godel", .vouched),  -- db
  ("concl-instruction", .mechanized),  -- dc
  ("concl-thesis", .reasoned),  -- dd
  ("concl-open", .given),  -- de
  ("ack-ai", .given),  -- df
  ("a-grant-one", .mechanized),  -- dg
  ("a-binding", .mechanized),  -- dh
  ("asm-transfer", .reasoned),  -- di
  ("a-grant-two", .reasoned),  -- dj
  ("asm-count-kinds", .mechanized),  -- dk
  ("asm-openers", .reasoned),  -- dl
  ("asm-structural", .mechanized),  -- dm
  ("char-error", .reasoned),  -- dn
  ("asm-polynomial", .reasoned),  -- do
  ("char-three", .reasoned),  -- dp
  ("a-table", .reasoned),  -- dq
  ("a-levers", .mechanized),  -- dr
  ("a-monitors", .vouched),  -- ds
  ("a-moved3", .mechanized),  -- dt
  ("char-rank", .mechanized),  -- du
  ("rep-pins", .mechanized),  -- dv
  ("calc-formers", .mechanized),  -- dw
  ("laws-ranks", .mechanized),  -- dx
  ("laws-erasure", .vouched),  -- dy
  ("laws-refutation", .mechanized),  -- dz
  ("laws-least-owed", .mechanized),  -- ea
  ("laws-conservation", .mechanized),  -- eb
  ("laws-image", .mechanized),  -- ec
  ("laws-cover", .mechanized),  -- ed
  ("laws-table", .mechanized),  -- ee
  ("laws-readings", .reasoned),  -- ef
  ("log-width-credit", .vouched),  -- eg
  ("log-width", .mechanized),  -- eh
  ("log-summaries", .mechanized),  -- ei
  ("log-members", .reasoned),  -- ej
  ("log-separation", .vouched),  -- ek
  ("log-boundary-credit", .mechanized),  -- el
  ("log-boundary-readings", .mechanized),  -- em
  ("log-generators", .mechanized),  -- en
  ("ev-running", .mechanized),  -- eo
  ("ev-details", .mechanized),  -- ep
  ("ev-neither", .mechanized),  -- eq
  ("ev-faults", .mechanized),  -- er
  ("prac-trace", .mechanized)  -- es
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

/-- The paper's 149 claims by bucket (given, anonymous, vouched, closed),
    admitting only the build. The generator writes the literals; the
    kernel checks them in `verdict`. -/
def machineTally : Nat × Nat × Nat × Nat := (12, 0, 137, 0)

/-- The same, admitting the reader's re-run as well. -/
def readerTally : Nat × Nat × Nat × Nat := (12, 0, 14, 123)

/-- **The verdict on the paper at its commit**, over its 149 claims:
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
