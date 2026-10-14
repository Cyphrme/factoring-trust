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
  ("rep-faces", .mechanized),  -- bb
  ("rep-one-form", .reasoned),  -- bc
  ("rep-repair", .mechanized),  -- bd
  ("rep-delta2", .reasoned),  -- be
  ("rep-exits", .vouched),  -- bf
  ("rep-rice", .vouched),  -- bg
  ("rep-eon", .vouched),  -- bh
  ("rep-calm", .mechanized),  -- bi
  ("rep-asymmetry", .mechanized),  -- bj
  ("q-least-owed", .mechanized),  -- bk
  ("rep-close", .given),  -- bl
  ("log-engage", .given),  -- bm
  ("log-normal-form", .mechanized),  -- bn
  ("log-erasure", .mechanized),  -- bo
  ("log-key-expiry", .mechanized),  -- bp
  ("log-recombining", .vouched),  -- bq
  ("log-boundary", .mechanized),  -- br
  ("log-eusynoptic-def", .reasoned),  -- bs
  ("log-eusynoptic", .mechanized),  -- bt
  ("log-key-price", .mechanized),  -- bu
  ("calc-atoms", .mechanized),  -- bv
  ("calc-sound", .mechanized),  -- bw
  ("calc-best", .mechanized),  -- bx
  ("calc-class", .vouched),  -- by
  ("calc-exact-choice", .reasoned),  -- bz
  ("calc-class-equation", .mechanized),  -- ca
  ("calc-exact", .mechanized),  -- cb
  ("calc-images", .mechanized),  -- cc
  ("calc-binds", .mechanized),  -- cd
  ("ev-engage", .given),  -- ce
  ("ev-defs", .mechanized),  -- cf
  ("ev-strip", .mechanized),  -- cg
  ("ev-threshold", .mechanized),  -- ch
  ("ev-grounding", .mechanized),  -- ci
  ("ev-standing", .mechanized),  -- cj
  ("ev-admission", .mechanized),  -- ck
  ("ev-flattening", .mechanized),  -- cl
  ("ev-closure", .mechanized),  -- cm
  ("prac-engage", .given),  -- cn
  ("prac-table", .vouched),  -- co
  ("prac-placed", .reasoned),  -- cp
  ("laws-equivocation", .mechanized),  -- cq
  ("laws-five", .mechanized),  -- cr
  ("prac-self", .mechanized),  -- cs
  ("prac-verdict", .mechanized),  -- ct
  ("prac-pinned", .reasoned),  -- cu
  ("prac-fixed", .reasoned),  -- cv
  ("prac-godel", .vouched),  -- cw
  ("concl-instruction", .mechanized),  -- cx
  ("concl-bounds", .reasoned),  -- cy
  ("concl-thesis", .vouched),  -- cz
  ("concl-open", .given),  -- da
  ("concl-bits", .reasoned),  -- db
  ("ack-write", .given),  -- dc
  ("ack-write", .anonymous),  -- dd
  ("a-grant-one", .mechanized),  -- de
  ("a-binding", .mechanized),  -- df
  ("asm-transfer", .anonymous),  -- dg
  ("a-grant-two", .reasoned),  -- dh
  ("asm-count-kinds", .mechanized),  -- di
  ("asm-openers", .reasoned),  -- dj
  ("asm-structural", .mechanized),  -- dk
  ("char-error", .reasoned),  -- dl
  ("asm-polynomial", .reasoned),  -- dm
  ("char-three", .reasoned),  -- dn
  ("a-table", .reasoned),  -- do
  ("a-levers", .mechanized),  -- dp
  ("a-moved3", .mechanized),  -- dq
  ("rep-pins", .mechanized),  -- dr
  ("calc-formers", .mechanized),  -- ds
  ("laws-ranks", .mechanized),  -- dt
  ("laws-erasure", .vouched),  -- du
  ("laws-refutation", .mechanized),  -- dv
  ("laws-least-owed", .mechanized),  -- dw
  ("laws-conservation", .mechanized),  -- dx
  ("laws-image", .mechanized),  -- dy
  ("laws-cover", .mechanized),  -- dz
  ("laws-table", .mechanized),  -- ea
  ("laws-readings", .vouched),  -- eb
  ("log-width-credit", .vouched),  -- ec
  ("log-width", .mechanized),  -- ed
  ("log-summaries", .mechanized),  -- ee
  ("log-members", .reasoned),  -- ef
  ("log-separation", .vouched),  -- eg
  ("log-boundary-credit", .mechanized),  -- eh
  ("log-boundary-readings", .mechanized),  -- ei
  ("log-generators", .mechanized),  -- ej
  ("log-engine", .anonymous),  -- ek
  ("ev-running", .mechanized),  -- el
  ("ev-details", .mechanized),  -- em
  ("ev-neither", .mechanized),  -- en
  ("ev-faults", .mechanized),  -- eo
  ("prac-trace", .mechanized)  -- ep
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

/-- The paper's 146 claims by bucket (given, anonymous, vouched, closed),
    admitting only the build. The generator writes the literals; the
    kernel checks them in `verdict`. -/
def machineTally : Nat × Nat × Nat × Nat := (12, 3, 131, 0)

/-- The same, admitting the reader's re-run as well. -/
def readerTally : Nat × Nat × Nat × Nat := (12, 3, 18, 113)

/-- **The verdict on the paper at its commit**, over its 146 claims:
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
