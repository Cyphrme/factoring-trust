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
  ("abstract-engage", .given),  -- a
  ("abs-line", .anonymous),  -- b
  ("abs-grants", .given),  -- c
  ("abs-jointly-necessary", .mechanized),  -- d
  ("abs-arity", .reasoned),  -- e
  ("abs-grammar", .anonymous),  -- f
  ("gram-composition", .mechanized),  -- g
  ("gram-interval", .mechanized),  -- h
  ("gram-two-calculi", .mechanized),  -- i
  ("abs-demonstration", .mechanized),  -- j
  ("abs-liveness-retro", .anonymous),  -- k
  ("abs-break", .mechanized),  -- l
  ("abs-axioms", .mechanized),  -- m
  ("abs-guard", .given),  -- n
  ("intro-engage", .vouched),  -- o
  ("intro-anchor", .mechanized),  -- p
  ("intro-built", .mechanized),  -- q
  ("intro-handoff", .given),  -- r
  ("intro-gossip", .mechanized),  -- s
  ("intro-contributions", .mechanized),  -- t
  ("intro-artifact", .mechanized),  -- u
  ("q-trusted-base", .vouched),  -- v
  ("asm-grants", .given),  -- w
  ("asm-grant-one", .mechanized),  -- x
  ("asm-deployed", .vouched),  -- y
  ("asm-grant-two", .reasoned),  -- z
  ("asm-power", .mechanized),  -- aa
  ("asm-count", .mechanized),  -- ab
  ("asm-adversary", .given),  -- ac
  ("asm-bounds", .given),  -- ad
  ("q-question", .given),  -- ae
  ("q-collapse", .mechanized),  -- af
  ("q-admissible", .mechanized),  -- ag
  ("q-record-certifiable", .mechanized),  -- ah
  ("q-standard", .vouched),  -- ai
  ("char-legs", .mechanized),  -- aj
  ("model-thread", .mechanized),  -- ak
  ("q-parties", .mechanized),  -- al
  ("char-engage", .given),  -- am
  ("char-write-once", .mechanized),  -- an
  ("char-construction", .mechanized),  -- ao
  ("char-shortfall", .reasoned),  -- ap
  ("char-witnessed", .mechanized),  -- aq
  ("char-main", .mechanized),  -- ar
  ("rep-open", .mechanized),  -- as
  ("char-given", .mechanized),  -- at
  ("char-erasure", .mechanized),  -- au
  ("char-deployed", .mechanized),  -- av
  ("char-local-vectors", .mechanized),  -- aw
  ("char-representation", .mechanized),  -- ax
  ("char-owners", .mechanized),  -- ay
  ("char-uniqueness", .mechanized),  -- az
  ("char-cube", .mechanized),  -- ba
  ("char-armstrong", .mechanized),  -- bb
  ("char-rank", .mechanized),  -- bc
  ("char-scope", .mechanized),  -- bd
  ("char-prior", .vouched),  -- be
  ("rep-engage", .mechanized),  -- bf
  ("rep-asof", .mechanized),  -- bg
  ("rep-faces", .mechanized),  -- bh
  ("rep-one-form", .reasoned),  -- bi
  ("rep-repair", .mechanized),  -- bj
  ("rep-delta2", .reasoned),  -- bk
  ("rep-exits", .vouched),  -- bl
  ("rep-rice", .vouched),  -- bm
  ("rep-eon", .vouched),  -- bn
  ("rep-calm", .mechanized),  -- bo
  ("rep-asymmetry", .mechanized),  -- bp
  ("q-least-owed", .mechanized),  -- bq
  ("rep-close", .given),  -- br
  ("log-engage", .given),  -- bs
  ("log-normal-form", .mechanized),  -- bt
  ("log-erasure", .mechanized),  -- bu
  ("log-key-expiry", .mechanized),  -- bv
  ("log-recombining", .vouched),  -- bw
  ("log-boundary", .mechanized),  -- bx
  ("log-eusynoptic-def", .reasoned),  -- by
  ("log-eusynoptic", .mechanized),  -- bz
  ("log-key-price", .mechanized),  -- ca
  ("calc-atoms", .mechanized),  -- cb
  ("calc-sound", .mechanized),  -- cc
  ("calc-best", .mechanized),  -- cd
  ("calc-class", .vouched),  -- ce
  ("calc-exact-choice", .reasoned),  -- cf
  ("calc-class-equation", .mechanized),  -- cg
  ("calc-exact", .mechanized),  -- ch
  ("calc-images", .mechanized),  -- ci
  ("calc-binds", .mechanized),  -- cj
  ("ev-engage", .given),  -- ck
  ("ev-defs", .mechanized),  -- cl
  ("ev-strip", .mechanized),  -- cm
  ("ev-threshold", .mechanized),  -- cn
  ("ev-grounding", .mechanized),  -- co
  ("ev-standing", .mechanized),  -- cp
  ("ev-admission", .mechanized),  -- cq
  ("ev-flattening", .mechanized),  -- cr
  ("ev-closure", .mechanized),  -- cs
  ("prac-engage", .given),  -- ct
  ("prac-table", .vouched),  -- cu
  ("prac-placed", .reasoned),  -- cv
  ("laws-equivocation", .mechanized),  -- cw
  ("laws-five", .mechanized),  -- cx
  ("prac-self", .mechanized),  -- cy
  ("prac-verdict", .mechanized),  -- cz
  ("prac-pinned", .reasoned),  -- da
  ("prac-fixed", .reasoned),  -- db
  ("prac-godel", .vouched),  -- dc
  ("concl-instruction", .mechanized),  -- dd
  ("concl-bounds", .reasoned),  -- de
  ("concl-thesis", .vouched),  -- df
  ("concl-open", .given),  -- dg
  ("concl-bits", .reasoned),  -- dh
  ("ack-write", .given),  -- di
  ("ack-write", .anonymous),  -- dj
  ("a-grant-one", .mechanized),  -- dk
  ("a-binding", .mechanized),  -- dl
  ("asm-transfer", .anonymous),  -- dm
  ("a-grant-two", .reasoned),  -- dn
  ("asm-count-kinds", .mechanized),  -- do
  ("asm-openers", .reasoned),  -- dp
  ("asm-structural", .mechanized),  -- dq
  ("char-error", .reasoned),  -- dr
  ("asm-polynomial", .reasoned),  -- ds
  ("char-three", .reasoned),  -- dt
  ("a-table", .reasoned),  -- du
  ("a-levers", .mechanized),  -- dv
  ("a-moved3", .mechanized),  -- dw
  ("rep-pins", .mechanized),  -- dx
  ("calc-formers", .mechanized),  -- dy
  ("laws-ranks", .mechanized),  -- dz
  ("laws-erasure", .vouched),  -- ea
  ("laws-refutation", .mechanized),  -- eb
  ("laws-least-owed", .mechanized),  -- ec
  ("laws-conservation", .mechanized),  -- ed
  ("laws-image", .mechanized),  -- ee
  ("laws-cover", .mechanized),  -- ef
  ("laws-table", .mechanized),  -- eg
  ("laws-readings", .vouched),  -- eh
  ("log-width-credit", .vouched),  -- ei
  ("log-width", .mechanized),  -- ej
  ("log-summaries", .mechanized),  -- ek
  ("log-members", .reasoned),  -- el
  ("log-separation", .vouched),  -- em
  ("log-boundary-credit", .mechanized),  -- en
  ("log-boundary-readings", .mechanized),  -- eo
  ("log-generators", .mechanized),  -- ep
  ("log-engine", .anonymous),  -- eq
  ("ev-running", .mechanized),  -- er
  ("ev-details", .mechanized),  -- es
  ("ev-neither", .mechanized),  -- et
  ("ev-faults", .mechanized),  -- eu
  ("prac-trace", .mechanized)  -- ev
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

/-- The paper's 152 claims by bucket (given, anonymous, vouched, closed),
    admitting only the build. The generator writes the literals; the
    kernel checks them in `verdict`. -/
def machineTally : Nat × Nat × Nat × Nat := (15, 6, 131, 0)

/-- The same, admitting the reader's re-run as well. -/
def readerTally : Nat × Nat × Nat × Nat := (15, 6, 17, 114)

/-- **The verdict on the paper at its commit**, over its 152 claims:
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
