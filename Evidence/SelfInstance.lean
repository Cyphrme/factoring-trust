-- GENERATED — DO NOT EDIT.
--   Regenerate with: python3 docs/paper/tools/make_appendices.py
--   Source: the claim markers in every section file index.qmd includes.
import Evidence.Grades

/-!
# Evidence.SelfInstance — the paper, graded by its own model

Generated from the paper's claim markers: one entry per claim of the
reviewer's guide, in its order, with the claim's obligation id and
grade. The two theorems check by kernel evaluation that every claim's
grade is `Evidence.classify`'s verdict on it, under the
instantiation of `Evidence.Grades`: once admitting only the build as
corroborator, once admitting the reader's re-run of an argument too.
-/

namespace Evidence.SelfInstance

open Evidence.Grades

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
  ("intro-engage", .given),  -- o
  ("intro-setting", .given),  -- p
  ("intro-grants", .given),  -- q
  ("intro-thesis", .mechanized),  -- r
  ("intro-axes", .given),  -- s
  ("intro-provenance-frame", .given),  -- t
  ("intro-cells", .mechanized),  -- u
  ("intro-purpose", .given),  -- v
  ("intro-theorem-named", .mechanized),  -- w
  ("intro-instances-named", .mechanized),  -- x
  ("intro-the-line", .anonymous),  -- y
  ("intro-industry", .anonymous),  -- z
  ("intro-discipline-stated", .given),  -- aa
  ("intro-lifting", .anonymous),  -- ab
  ("intro-contributions", .anonymous),  -- ac
  ("intro-lifting", .mechanized),  -- ad
  ("intro-engine-status", .anonymous),  -- ae
  ("intro-contributions", .anonymous),  -- af
  ("intro-contributions", .anonymous),  -- ag
  ("asm-grants", .given),  -- ah
  ("asm-grant-one", .mechanized),  -- ai
  ("asm-deployed", .vouched),  -- aj
  ("asm-grant-two", .reasoned),  -- ak
  ("asm-count", .mechanized),  -- al
  ("asm-adversary", .given),  -- am
  ("asm-bounds", .given),  -- an
  ("model-engage", .given),  -- ao
  ("model-det-lineage", .vouched),  -- ap
  ("model-cert-lineage", .vouched),  -- aq
  ("model-mono-lineage", .vouched),  -- ar
  ("model-thread", .mechanized),  -- as
  ("model-forced", .mechanized),  -- at
  ("model-free", .reasoned),  -- au
  ("model-departures", .reasoned),  -- av
  ("char-engage", .given),  -- aw
  ("char-legs", .mechanized),  -- ax
  ("char-cap", .reasoned),  -- ay
  ("char-write-once", .mechanized),  -- az
  ("char-main", .mechanized),  -- ba
  ("char-noncrossing", .mechanized),  -- bb
  ("char-representation", .mechanized),  -- bc
  ("char-owners", .mechanized),  -- bd
  ("char-uniqueness", .mechanized),  -- be
  ("char-rank", .mechanized),  -- bf
  ("char-cube", .mechanized),  -- bg
  ("char-complete", .mechanized),  -- bh
  ("char-three", .reasoned),  -- bi
  ("char-error", .reasoned),  -- bj
  ("asm-pullback", .mechanized),  -- bk
  ("asm-pullback-reading", .reasoned),  -- bl
  ("char-limits", .mechanized),  -- bm
  ("asm-priced", .reasoned),  -- bn
  ("char-prior", .vouched),  -- bo
  ("rep-engage", .mechanized),  -- bp
  ("rep-faces", .mechanized),  -- bq
  ("rep-rice", .vouched),  -- br
  ("rep-eon", .vouched),  -- bs
  ("rep-repair", .mechanized),  -- bt
  ("rep-exit-rule", .reasoned),  -- bu
  ("rep-exits", .vouched),  -- bv
  ("rep-representation", .mechanized),  -- bw
  ("rep-asymmetry", .mechanized),  -- bx
  ("rep-open", .mechanized),  -- by
  ("log-engage", .given),  -- bz
  ("log-normal-form", .mechanized),  -- ca
  ("log-structure", .mechanized),  -- cb
  ("log-erasure", .mechanized),  -- cc
  ("log-independent", .reasoned),  -- cd
  ("log-width-credit", .vouched),  -- ce
  ("log-width", .mechanized),  -- cf
  ("log-recombining", .vouched),  -- cg
  ("log-boundary", .mechanized),  -- ch
  ("log-eusynoptic", .mechanized),  -- ci
  ("log-members", .reasoned),  -- cj
  ("log-key-expiry", .mechanized),  -- ck
  ("log-separation", .vouched),  -- cl
  ("log-engine", .anonymous),  -- cm
  ("log-handoff", .given),  -- cn
  ("calc-engage", .given),  -- co
  ("calc-atoms", .mechanized),  -- cp
  ("calc-class", .vouched),  -- cq
  ("calc-sound", .mechanized),  -- cr
  ("calc-class-equation", .mechanized),  -- cs
  ("calc-best", .mechanized),  -- ct
  ("calc-exact-choice", .reasoned),  -- cu
  ("calc-exact", .mechanized),  -- cv
  ("calc-method", .given),  -- cw
  ("calc-formers", .mechanized),  -- cx
  ("calc-handoff", .given),  -- cy
  ("ev-engage", .given),  -- cz
  ("ev-defs", .mechanized),  -- da
  ("ev-running", .mechanized),  -- db
  ("ev-threshold", .mechanized),  -- dc
  ("ev-grounding", .mechanized),  -- dd
  ("ev-admission", .mechanized),  -- de
  ("ev-faults", .mechanized),  -- df
  ("ev-flattening", .mechanized),  -- dg
  ("ev-closure", .mechanized),  -- dh
  ("ev-handoff", .given),  -- di
  ("laws-engage", .given),  -- dj
  ("laws-incompressibility", .mechanized),  -- dk
  ("laws-erasure", .vouched),  -- dl
  ("laws-refutation", .mechanized),  -- dm
  ("laws-least-owed", .mechanized),  -- dn
  ("laws-conservation", .mechanized),  -- do
  ("laws-image", .mechanized),  -- dp
  ("laws-equivocation", .mechanized),  -- dq
  ("laws-table", .mechanized),  -- dr
  ("laws-handoff", .given),  -- ds
  ("prac-engage", .given),  -- dt
  ("prac-table", .vouched),  -- du
  ("prac-placed", .vouched),  -- dv
  ("prac-self", .mechanized),  -- dw
  ("prac-trace", .mechanized),  -- dx
  ("prac-pinned", .reasoned),  -- dy
  ("prac-godel", .vouched),  -- dz
  ("prac-handoff", .given),  -- ea
  ("concl-instruction", .mechanized),  -- eb
  ("concl-strength", .mechanized),  -- ec
  ("concl-thesis", .vouched),  -- ed
  ("concl-open", .given),  -- ee
  ("ack-write", .given),  -- ef
  ("ack-write", .anonymous)  -- eg
]

/-- **The grades are the classifier's verdicts, admitting only the
    build.** Given claims are given, anonymous ones
    unestablished, vouched and reasoned ones vouched, mechanized ones
    closed. -/
theorem grades_machineOnly :
    verdicts machineOnly claims = claims.map (fun c => c.2.bucket false) := by
  decide +kernel

/-- **The grades are the classifier's verdicts, admitting the reader's
    re-run.** As `grades_machineOnly`, except that reasoned claims
    are closed. -/
theorem grades_readerAdmitting :
    verdicts readerAdmitting claims = claims.map (fun c => c.2.bucket true) := by
  decide +kernel

end Evidence.SelfInstance
