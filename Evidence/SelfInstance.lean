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
  ("model-thread", .mechanized),  -- ap
  ("model-forced", .mechanized),  -- aq
  ("model-free", .reasoned),  -- ar
  ("char-engage", .given),  -- as
  ("char-legs", .mechanized),  -- at
  ("char-cap", .reasoned),  -- au
  ("char-write-once", .mechanized),  -- av
  ("char-main", .mechanized),  -- aw
  ("char-noncrossing", .mechanized),  -- ax
  ("char-representation", .mechanized),  -- ay
  ("char-owners", .mechanized),  -- az
  ("char-uniqueness", .mechanized),  -- ba
  ("char-rank", .mechanized),  -- bb
  ("char-cube", .mechanized),  -- bc
  ("char-complete", .mechanized),  -- bd
  ("char-three", .reasoned),  -- be
  ("char-error", .reasoned),  -- bf
  ("asm-pullback", .mechanized),  -- bg
  ("asm-pullback-reading", .reasoned),  -- bh
  ("char-limits", .mechanized),  -- bi
  ("asm-priced", .reasoned),  -- bj
  ("char-prior", .vouched),  -- bk
  ("rep-engage", .mechanized),  -- bl
  ("rep-faces", .mechanized),  -- bm
  ("rep-rice", .vouched),  -- bn
  ("rep-eon", .vouched),  -- bo
  ("rep-repair", .mechanized),  -- bp
  ("rep-exit-rule", .reasoned),  -- bq
  ("rep-exits", .vouched),  -- br
  ("rep-representation", .mechanized),  -- bs
  ("rep-asymmetry", .mechanized),  -- bt
  ("rep-open", .mechanized),  -- bu
  ("log-engage", .given),  -- bv
  ("log-normal-form", .mechanized),  -- bw
  ("log-structure", .mechanized),  -- bx
  ("log-erasure", .mechanized),  -- by
  ("log-independent", .reasoned),  -- bz
  ("log-width-credit", .vouched),  -- ca
  ("log-width", .mechanized),  -- cb
  ("log-recombining", .vouched),  -- cc
  ("log-boundary", .mechanized),  -- cd
  ("log-eusynoptic", .mechanized),  -- ce
  ("log-members", .reasoned),  -- cf
  ("log-separation", .vouched),  -- cg
  ("log-engine", .anonymous),  -- ch
  ("log-key-expiry", .mechanized),  -- ci
  ("log-handoff", .given),  -- cj
  ("calc-engage", .given),  -- ck
  ("calc-class", .vouched),  -- cl
  ("calc-atoms", .mechanized),  -- cm
  ("calc-sound", .mechanized),  -- cn
  ("calc-best", .mechanized),  -- co
  ("calc-exact-choice", .reasoned),  -- cp
  ("calc-exact", .mechanized),  -- cq
  ("calc-method", .given),  -- cr
  ("calc-formers", .mechanized),  -- cs
  ("calc-handoff", .given),  -- ct
  ("ev-engage", .given),  -- cu
  ("ev-defs", .mechanized),  -- cv
  ("ev-running", .mechanized),  -- cw
  ("ev-threshold", .mechanized),  -- cx
  ("ev-grounding", .mechanized),  -- cy
  ("ev-admission", .mechanized),  -- cz
  ("ev-faults", .mechanized),  -- da
  ("ev-split", .mechanized),  -- db
  ("ev-flattening", .mechanized),  -- dc
  ("ev-closure", .mechanized),  -- dd
  ("ev-handoff", .given),  -- de
  ("future-work-engage", .given),  -- df
  ("fw-tree-records", .reasoned),  -- dg
  ("fw-tree-records", .given),  -- dh
  ("fw-crypto", .mechanized),  -- di
  ("fw-crypto", .given),  -- dj
  ("fw-crypto", .anonymous),  -- dk
  ("fw-distsys", .reasoned),  -- dl
  ("fw-distsys", .given),  -- dm
  ("fw-distsys", .anonymous),  -- dn
  ("fw-db-kr", .anonymous),  -- do
  ("fw-epistemic", .anonymous),  -- dp
  ("fw-lifting", .mechanized),  -- dq
  ("fw-lifting", .given),  -- dr
  ("fw-growth-model", .anonymous),  -- ds
  ("fw-security", .given),  -- dt
  ("fw-engine", .anonymous),  -- du
  ("fw-law", .anonymous),  -- dv
  ("fw-companions", .given),  -- dw
  ("conclusion-engage", .mechanized),  -- dx
  ("conclusion-engage", .given),  -- dy
  ("concl-the-line-closed", .given),  -- dz
  ("ack-write", .given),  -- ea
  ("ack-write", .anonymous)  -- eb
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
