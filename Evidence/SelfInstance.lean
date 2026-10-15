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
  ("intro-impossibility", .mechanized),  -- j
  ("intro-identified", .reasoned),  -- k
  ("intro-anchor", .reasoned),  -- l
  ("intro-short", .mechanized),  -- m
  ("intro-built", .mechanized),  -- n
  ("intro-handoff", .given),  -- o
  ("intro-gossip", .reasoned),  -- p
  ("intro-contributions", .mechanized),  -- q
  ("intro-artifact", .mechanized),  -- r
  ("q-trusted-base", .vouched),  -- s
  ("asm-grants", .given),  -- t
  ("asm-grant-one", .mechanized),  -- u
  ("asm-deployed", .reasoned),  -- v
  ("asm-grant-two", .reasoned),  -- w
  ("asm-power", .mechanized),  -- x
  ("asm-count", .mechanized),  -- y
  ("asm-adversary", .given),  -- z
  ("asm-bounds", .given),  -- aa
  ("q-question", .given),  -- ab
  ("q-collapse", .mechanized),  -- ac
  ("q-admissible", .mechanized),  -- ad
  ("q-record-certifiable", .mechanized),  -- ae
  ("q-standard", .reasoned),  -- af
  ("char-legs", .mechanized),  -- ag
  ("model-thread", .mechanized),  -- ah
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
  ("char-scope", .mechanized),  -- ba
  ("char-related", .vouched),  -- bb
  ("char-derived", .reasoned),  -- bc
  ("char-prior", .reasoned),  -- bd
  ("rep-engage", .mechanized),  -- be
  ("rep-asof", .mechanized),  -- bf
  ("rep-one-form", .reasoned),  -- bg
  ("rep-repair", .mechanized),  -- bh
  ("rep-delta2", .reasoned),  -- bi
  ("rep-exits", .vouched),  -- bj
  ("rep-rice", .vouched),  -- bk
  ("rep-eon", .vouched),  -- bl
  ("rep-calm", .reasoned),  -- bm
  ("rep-asymmetry", .mechanized),  -- bn
  ("q-least-owed", .mechanized),  -- bo
  ("rep-close", .given),  -- bp
  ("log-engage", .given),  -- bq
  ("log-normal-form", .mechanized),  -- br
  ("log-erasure", .mechanized),  -- bs
  ("log-key-expiry", .reasoned),  -- bt
  ("log-recombining", .vouched),  -- bu
  ("log-boundary", .mechanized),  -- bv
  ("log-eusynoptic-def", .reasoned),  -- bw
  ("log-eusynoptic", .reasoned),  -- bx
  ("log-key-price", .reasoned),  -- by
  ("calc-atoms", .mechanized),  -- bz
  ("calc-sound", .mechanized),  -- ca
  ("calc-best", .mechanized),  -- cb
  ("calc-class", .vouched),  -- cc
  ("calc-exact-choice", .reasoned),  -- cd
  ("calc-class-equation", .mechanized),  -- ce
  ("calc-exact", .mechanized),  -- cf
  ("calc-images", .mechanized),  -- cg
  ("calc-binds", .mechanized),  -- ch
  ("ev-engage", .given),  -- ci
  ("ev-defs", .mechanized),  -- cj
  ("ev-strip", .mechanized),  -- ck
  ("ev-threshold", .mechanized),  -- cl
  ("ev-grounding", .mechanized),  -- cm
  ("ev-standing", .mechanized),  -- cn
  ("ev-admission", .mechanized),  -- co
  ("ev-flattening", .mechanized),  -- cp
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
  ("concl-thesis", .reasoned),  -- dc
  ("concl-open", .given),  -- dd
  ("concl-bits", .reasoned),  -- de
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
